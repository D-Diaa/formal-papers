module

public import PaperLib.AlgebraicGeometry.Moduli.DeterminantLine
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Local freeness from flat stalks and short-exact determinant multiplicativity

This module establishes two foundational results for vector bundles on schemes in Lean with standard
axioms:

1. **Local freeness from flat stalks (`isFiniteLocallyFree_of_flat_stalks`)**: On a locally
   Noetherian scheme `X`, a quasi-coherent `𝒪_X`-module of finite type whose stalks are all flat
   is finite locally free; on an integral scheme its rank is constant (`fixedRankOfRankAt`).
2. **Short-exact multiplicativity of the determinant (`determinantShortExactIso`)**: On any scheme
   `X`, a short exact sequence `0 → E₁ → E₂ → E₃ → 0` of fixed-rank vector bundles of ranks
   `r₁`, `r₁ + r₃`, `r₃` induces a canonical isomorphism `det E₁ ⊗ det E₃ ≅ det E₂`, obtained by
   gluing `exteriorPower.projectiveShortExactDetEquiv` across the affine-open basis.

## Main declarations

In `TauCeti.AlgebraicGeometry`:

* `flat_sections_of_flat_stalks`, `isFiniteLocallyFree_of_flat_stalks`, `fixedRankOfRankAt`:
  local freeness from flat stalks on locally Noetherian schemes and constant rank on integral
  schemes.
* `extPowObj`, `wedgeSectionsMap`, `bijective_wedgeSectionsMap_of_isAffineOpen`,
  `bijective_sectionsFunctor_μ_of_isAffineOpen`, `affineOpen_fixedRank_data`:
  affine-open comparison isomorphisms for exterior powers and tensor products of quasi-coherent
  modules.
* `determinantShortExactIso`: canonical determinant isomorphism
  `det E₁ ⊗ det E₃ ≅ det E₂` for a short exact sequence `0 → E₁ → E₂ → E₃ → 0` of fixed-rank
  vector bundles on any scheme `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-! ### Section 1: Local freeness from flat stalks and constant rank on integral schemes -/

/-- On an affine open `U` of a scheme `X`, a quasi-coherent `𝒪_X`-module `M` whose stalks at
points of `U` are flat has flat sections over `U`. -/
theorem flat_sections_of_flat_stalks {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U)
    (hM : ∀ x : U, Module.Flat (X.presheaf.stalk x.1) (M.presheaf.stalk x.1)) :
    Module.Flat Γ(X, U) Γ(M, U) := by
  let x (P : Ideal Γ(X, U)) [P.IsMaximal] : U := hU.isoSpec.inv ⟨P, inferInstance⟩
  have hx (P : Ideal Γ(X, U)) [P.IsMaximal] : (hU.primeIdealOf (x P)).asIdeal = P :=
    congrArg PrimeSpectrum.asIdeal (Scheme.inv_hom_apply hU.isoSpec ⟨P, inferInstance⟩)
  have hloc (P : Ideal Γ(X, U)) [P.IsMaximal] :
      IsLocalizedModule.AtPrime P (M.germₗ (x P)) := by
    simpa only [hx P] using M.isLocalizedModule_germₗ (x P) hU
  have hflat (P : Ideal Γ(X, U)) [P.IsMaximal] :
      Module.Flat Γ(X, U) (M.presheaf.stalk (x P).1) := by
    have : IsLocalization (hU.primeIdealOf (x P)).asIdeal.primeCompl (X.presheaf.stalk (x P).1) :=
      hU.isLocalization_stalk (x P)
    have : Module.Flat Γ(X, U) (X.presheaf.stalk (x P).1) :=
      IsLocalization.flat (X.presheaf.stalk (x P).1) (hU.primeIdealOf (x P)).asIdeal.primeCompl
    have : Module.Flat (X.presheaf.stalk (x P).1) (M.presheaf.stalk (x P).1) := hM (x P)
    exact Module.Flat.trans Γ(X, U) (X.presheaf.stalk (x P).1) (M.presheaf.stalk (x P).1)
  exact @Module.flat_of_isLocalized_maximal Γ(X, U) Γ(X, U) _ _ _ Γ(M, U) _ _ _
    inferInstance (fun P _ ↦ M.presheaf.stalk (x P).1) _
    (fun P _ ↦ M.moduleSectionStalk (x P)) (fun P _ ↦ M.moduleSectionStalk (x P))
    (fun P _ ↦ IsScalarTower.left Γ(X, U)) (fun P _ ↦ M.germₗ (x P)) hloc hflat

/-- On a locally Noetherian scheme `X`, a quasi-coherent `𝒪_X`-module of finite type whose stalks
are all flat is finite locally free. -/
theorem isFiniteLocallyFree_of_flat_stalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : ∀ x : X, Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x)) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  let 𝒰 : X.OpenCover :=
    Scheme.Cover.mkOfCovers X.affineOpens
      (fun U : X.affineOpens ↦ Spec Γ(X, U))
      (fun U ↦ U.property.fromSpec)
      (fun x ↦ by
        obtain ⟨U, hx⟩ := Opens.mem_iSup.mp
          ((iSup_affineOpens_eq_top X).symm ▸ Opens.mem_top x)
        have h := U.property.opensRange_fromSpec
        rw [← h] at hx
        obtain ⟨p, hp⟩ := hx
        exact ⟨U, p, hp⟩)
      (fun U ↦ U.property.isOpenImmersion_fromSpec)
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 M).mpr
    fun (U : X.affineOpens) ↦ ?_
  have hU : IsAffineOpen U.1 := U.property
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  have hfin : Module.Finite Γ(X, U.1) Γ(M, U.1) :=
    (Scheme.Modules.isFiniteType_iff_finite_sections M).mp inferInstance U.1 U.2
  have hflat : Module.Flat Γ(X, U.1) Γ(M, U.1) :=
    flat_sections_of_flat_stalks M hU fun y ↦ hM y.1
  have hfp : Module.FinitePresentation Γ(X, U.1) Γ(M, U.1) :=
    Module.finitePresentation_of_finite Γ(X, U.1) Γ(M, U.1)
  have hproj : Module.Projective Γ(X, U.1) Γ(M, U.1) :=
    Module.Flat.projective_of_finitePresentation
  let N : (Spec Γ(X, U.1)).Modules := (restrictFunctor hU.fromSpec).obj M
  have hNqc : N.IsQuasicoherent := isQuasicoherent_restrictFunctor hU.fromSpec M
  have hfinN : Module.Finite Γ(X, U.1) (moduleSpecΓFunctor.obj N) :=
    Module.Finite.equiv (M.fromSpecSectionsEquiv hU)
  have hprojN : Module.Projective Γ(X, U.1) (moduleSpecΓFunctor.obj N) :=
    Module.Projective.of_equiv (M.fromSpecSectionsEquiv hU)
  have htilde : Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U.1))
      (tilde (moduleSpecΓFunctor.obj N)) :=
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff _).mpr ⟨hfinN, hprojN⟩
  let e : tilde (moduleSpecΓFunctor.obj N) ≅ (Scheme.Modules.pullback hU.fromSpec).obj M :=
    (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ N)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)) ≪≫
      (restrictFunctorIsoPullback hU.fromSpec).app M
  exact (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U.1))).prop_of_iso e htilde

/-- On an integral scheme, a finite locally free sheaf has constant rank equal to its rank at any
chosen point. -/
def fixedRankOfRankAt {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)
    {r : ℕ} (x₀ : X) (hr : E.rank x₀ = r) : FixedRank X r :=
  ⟨E, (isConstantRank_iff E r).mpr fun x ↦
    (congrFun (E.rank.isLocallyConstant.eq_const x₀) x).trans hr⟩

@[simp]
theorem fixedRankOfRankAt_obj {X : Scheme.{u}} [IsIntegral X] (E : FiniteLocallyFreeSheaf X)
    {r : ℕ} (x₀ : X) (hr : E.rank x₀ = r) :
    (fixedRankOfRankAt E x₀ hr).obj = E := by
  rfl

/-! ### Section 2: Affine comparison for sections of tensors and exterior powers -/

section SectionsComparison

variable {X : Scheme.{u}}

/-- The `n`-th exterior power of an `𝒪_X`-module, typed explicitly as an object of `X.Modules`. -/
abbrev extPowObj (X : Scheme.{u}) (n : ℕ) (M : X.Modules) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf n).obj M

/-- The canonical map `⋀[Γ(X, U)]^n Γ(M, U) ⟶ Γ(⋀^n M, U)` induced by the sheafification unit
of the sectionwise exterior power. -/
def wedgeSectionsMap (M : X.Modules) (n : ℕ) (U : X.Opens) :
    ModuleCat.of Γ(X, U) (⋀[Γ(X, U)]^n Γ(M, U)) ⟶
      (sectionsFunctor U).obj (extPowObj X n M) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app (.op U)) ≫
    ((SheafOfModules.exteriorPowerIso n M).inv.val.app (.op U))

/-- Evaluation of `wedgeSectionsMap` on pure wedges. -/
lemma wedgeSectionsMap_ιMulti (M : X.Modules) (n : ℕ) (U : X.Opens) (u : Fin n → Γ(M, U)) :
    wedgeSectionsMap M n U (exteriorPower.ιMulti Γ(X, U) n u) =
      (SheafOfModules.exteriorPowerIso n M).inv.val.app (.op U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val)).app (.op U)
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (.op U)) u)) := by
  rfl

/-- Naturality of `wedgeSectionsMap` under restriction along `V ⟶ U`. -/
lemma wedgeSectionsMap_res (M : X.Modules) (n : ℕ) {U V : X.Opens} (i : V ⟶ U)
    (u : Fin n → Γ(M, U)) :
    (extPowObj X n M).presheaf.map i.op
        (wedgeSectionsMap M n U (exteriorPower.ιMulti Γ(X, U) n u)) =
      wedgeSectionsMap M n V
        (exteriorPower.ιMulti Γ(X, V) n (fun k ↦ M.presheaf.map i.op (u k))) := by
  let ε := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M.val) ≫
    (_root_.SheafOfModules.forget _).map (SheafOfModules.exteriorPowerIso n M).inv
  have hnat := PresheafOfModules.naturality_apply ε i.op
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (.op U)) u)
  refine hnat.symm.trans ?_
  exact congrArg (ε.app (.op V))
    (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M.val i.op u)

/-- Naturality of `wedgeSectionsMap` in the sheaf `M`. -/
lemma wedgeSectionsMap_naturality {M N : X.Modules} (φ : M ⟶ N) (n : ℕ) (U : X.Opens)
    (u : Fin n → Γ(M, U)) :
    ((sectionsFunctor U).map
        (show extPowObj X n M ⟶ extPowObj X n N from
          (SheafOfModules.exteriorPower X.sheaf n).map φ))
        (wedgeSectionsMap M n U (exteriorPower.ιMulti Γ(X, U) n u)) =
      wedgeSectionsMap N n U
        (exteriorPower.ιMulti Γ(X, U) n (fun k ↦ ((sectionsFunctor U).map φ) (u k))) :=
  SheafOfModules.exteriorPower_map_val_app_mk n φ (.op U) u

/-- On `Spec R`, `wedgeSectionsMap (tilde P) n ⊤` is bijective. -/
private lemma bijective_wedgeSectionsMap_tilde {R : CommRingCat.{u}} (P : ModuleCat.{u} R) (n : ℕ) :
    Function.Bijective (wedgeSectionsMap (tilde P) n ⊤) := by
  let A := Γ(Spec R, ⊤)
  let eR : R ≃+* A := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have hP : Function.Bijective (fun x : P ↦ (show Γ(tilde P, ⊤) from tilde.toOpen P ⊤ x)) :=
    ConcreteCategory.bijective_of_isIso ((tilde.toTildeΓNatIso (R := R)).hom.app P)
  have hPn : Function.Bijective (tilde.toOpen (P.exteriorPower n) ⊤) :=
    ConcreteCategory.bijective_of_isIso
      ((tilde.toTildeΓNatIso (R := R)).hom.app (P.exteriorPower n))
  have hIso : Function.Bijective ((tildeExteriorPowerIso n P).hom.val.app (.op ⊤)) :=
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (Spec R).ringCatSheaf (.op ⊤)).mapIso
        (tildeExteriorPowerIso n P)).hom
  let eP : P ≃ Γ(tilde P, ⊤) := Equiv.ofBijective _ hP
  have heP_add (x y : P) : eP (x + y) = eP x + eP y := map_add (tilde.toOpen P ⊤).hom x y
  have heP_smul (r : R) (x : P) : eP (r • x) = eR r • eP x :=
    (tilde.toOpen P ⊤).hom.map_smul r x
  have hePs_add (x y : Γ(tilde P, ⊤)) : eP.symm (x + y) = eP.symm x + eP.symm y := by
    apply eP.injective
    rw [heP_add, eP.apply_symm_apply, eP.apply_symm_apply, eP.apply_symm_apply]
  have hePs_smul (a : A) (x : Γ(tilde P, ⊤)) : eP.symm (a • x) = eR.symm a • eP.symm x := by
    apply eP.injective
    rw [heP_smul, eR.apply_symm_apply, eP.apply_symm_apply, eP.apply_symm_apply]
  let φP : (P.exteriorPower n) →ₗ[R]
      ((ModuleCat.restrictScalars eR.toRingHom).obj
        (ModuleCat.of A (⋀[A]^n Γ(tilde P, ⊤)))) :=
    (ModuleCat.exteriorPower.desc (R := R) (M := P) (n := n)
      (N := (ModuleCat.restrictScalars eR.toRingHom).obj
        (ModuleCat.of A (⋀[A]^n Γ(tilde P, ⊤))))
      { toFun m := exteriorPower.ιMulti A n (fun i ↦ eP (m i))
        map_update_add' m i a b := by
          simp only [Function.apply_update (fun _ ↦ (eP : P → Γ(tilde P, ⊤))), heP_add]
          exact (exteriorPower.ιMulti A n).map_update_add _ _ _ _
        map_update_smul' m i r a := by
          simp only [Function.apply_update (fun _ ↦ (eP : P → Γ(tilde P, ⊤))), heP_smul]
          change exteriorPower.ιMulti A n
              (Function.update (fun j ↦ eP (m j)) i (eR r • eP a)) =
            eR r • exteriorPower.ιMulti A n (Function.update (fun j ↦ eP (m j)) i (eP a))
          exact (exteriorPower.ιMulti A n).map_update_smul _ _ _ _
        map_eq_zero_of_eq' m i j h hij :=
          (exteriorPower.ιMulti A n).map_eq_zero_of_eq _ (congrArg eP h) hij }).hom
  let ψP : (ModuleCat.of A (⋀[A]^n Γ(tilde P, ⊤))) →ₗ[A]
      ((ModuleCat.restrictScalars eR.symm.toRingHom).obj (P.exteriorPower n)) :=
    (ModuleCat.exteriorPower.desc (R := A) (M := ModuleCat.of A Γ(tilde P, ⊤)) (n := n)
      (N := (ModuleCat.restrictScalars eR.symm.toRingHom).obj (P.exteriorPower n))
      { toFun m := exteriorPower.ιMulti R n (fun i ↦ eP.symm (m i))
        map_update_add' m i a b := by
          simp only [Function.apply_update (fun _ ↦ (eP.symm : Γ(tilde P, ⊤) → P)), hePs_add]
          exact (exteriorPower.ιMulti R n).map_update_add _ _ _ _
        map_update_smul' m i a x := by
          simp only [Function.apply_update (fun _ ↦ (eP.symm : Γ(tilde P, ⊤) → P)), hePs_smul]
          exact (exteriorPower.ιMulti R n).map_update_smul _ _ _ _
        map_eq_zero_of_eq' m i j h hij :=
          (exteriorPower.ιMulti R n).map_eq_zero_of_eq _ (congrArg eP.symm h) hij }).hom
  have hφP_mk (m : Fin n → P) :
      φP (exteriorPower.ιMulti R n m) =
        exteriorPower.ιMulti A n (fun i ↦ eP (m i)) :=
    ModuleCat.exteriorPower.desc_mk _ _
  have hψP_mk (m : Fin n → Γ(tilde P, ⊤)) :
      ψP (exteriorPower.ιMulti A n m) = exteriorPower.ιMulti R n (fun i ↦ eP.symm (m i)) :=
    ModuleCat.exteriorPower.desc_mk _ _
  have hφψ : ∀ y : P.exteriorPower n, ψP (φP y) = y := by
    intro y
    have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := P))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      rw [hφP_mk, hψP_mk]
      exact congrArg (exteriorPower.ιMulti R n) (funext fun i ↦ eP.left_inv (m i))
    | zero => exact (congrArg ψP φP.map_zero).trans ψP.map_zero
    | add a b _ _ h₁ h₂ =>
      exact (congrArg ψP (φP.map_add a b)).trans
        ((ψP.map_add (φP a) (φP b)).trans (congrArg₂ (· + ·) h₁ h₂))
    | smul r a _ hz =>
      exact (congrArg ψP (φP.map_smul r a)).trans
        ((ψP.map_smul (eR r) (φP a)).trans
          (congrArg₂ (· • ·) (eR.symm_apply_apply r) hz))
  have hψφ : ∀ y : ⋀[A]^n Γ(tilde P, ⊤), φP (ψP y) = y := by
    intro y
    have hy : y ∈ Submodule.span A
        (Set.range (exteriorPower.ιMulti A n (M := Γ(tilde P, ⊤)))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      rw [hψP_mk, hφP_mk]
      exact congrArg (exteriorPower.ιMulti A n) (funext fun i ↦ eP.right_inv (m i))
    | zero => exact (congrArg φP ψP.map_zero).trans φP.map_zero
    | add a b _ _ h₁ h₂ =>
      exact (congrArg φP (ψP.map_add a b)).trans
        ((φP.map_add (ψP a) (ψP b)).trans (congrArg₂ (· + ·) h₁ h₂))
    | smul a x _ hz =>
      exact (congrArg φP (ψP.map_smul a x)).trans
        ((φP.map_smul (eR.symm a) (ψP x)).trans
          (congrArg₂ (· • ·) (eR.apply_symm_apply a) hz))
  have hφP_bij : Function.Bijective φP :=
    ⟨Function.LeftInverse.injective hφψ, Function.RightInverse.surjective hψφ⟩
  have hcomp : ∀ y : P.exteriorPower n,
      wedgeSectionsMap (tilde P) n ⊤ (φP y) =
        (tildeExteriorPowerIso n P).hom.val.app (.op ⊤) (tilde.toOpen (P.exteriorPower n) ⊤ y) := by
    intro y
    have hy : y ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := P))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      rw [hφP_mk, wedgeSectionsMap_ιMulti]
      exact (tildeExteriorPowerIso_hom_toOpen_mk n P ⊤ m).symm
    | zero =>
      exact (congrArg (wedgeSectionsMap (tilde P) n ⊤) φP.map_zero).trans
        (((wedgeSectionsMap (tilde P) n ⊤).hom.map_zero).trans
          ((congrArg ((tildeExteriorPowerIso n P).hom.val.app (.op ⊤))
            (tilde.toOpen (P.exteriorPower n) ⊤).hom.map_zero).trans
            ((tildeExteriorPowerIso n P).hom.val.app (.op ⊤)).hom.map_zero).symm)
    | add a b _ _ h₁ h₂ =>
      exact (congrArg (wedgeSectionsMap (tilde P) n ⊤) (φP.map_add a b)).trans
        (((wedgeSectionsMap (tilde P) n ⊤).hom.map_add (φP a) (φP b)).trans
          ((congrArg₂ (· + ·) h₁ h₂).trans
            ((((tildeExteriorPowerIso n P).hom.val.app (.op ⊤)).hom.map_add _ _).symm.trans
              (congrArg ((tildeExteriorPowerIso n P).hom.val.app (.op ⊤))
                ((tilde.toOpen (P.exteriorPower n) ⊤).hom.map_add a b).symm))))
    | smul r a _ hz =>
      exact (congrArg (wedgeSectionsMap (tilde P) n ⊤) (φP.map_smul r a)).trans
        (((wedgeSectionsMap (tilde P) n ⊤).hom.map_smul (eR r) (φP a)).trans
          ((congrArg (eR r • ·) hz).trans
            ((((tildeExteriorPowerIso n P).hom.val.app (.op ⊤)).hom.map_smul (eR r) _).symm.trans
              (congrArg ((tildeExteriorPowerIso n P).hom.val.app (.op ⊤))
                ((tilde.toOpen (P.exteriorPower n) ⊤).hom.map_smul r a).symm))))
  have hRHS : Function.Bijective (fun y : P.exteriorPower n ↦
      (tildeExteriorPowerIso n P).hom.val.app (.op ⊤) (tilde.toOpen (P.exteriorPower n) ⊤ y)) :=
    hIso.comp hPn
  have hLHS : Function.Bijective (wedgeSectionsMap (tilde P) n ⊤ ∘ φP) := by
    have hEq : (wedgeSectionsMap (tilde P) n ⊤ ∘ φP) =
        fun y : P.exteriorPower n ↦
          (tildeExteriorPowerIso n P).hom.val.app (.op ⊤)
            (tilde.toOpen (P.exteriorPower n) ⊤ y) :=
      funext hcomp
    rw [hEq]
    exact hRHS
  exact (Function.Bijective.of_comp_iff _ hφP_bij).mp hLHS

/-- On `Spec R`, `wedgeSectionsMap M n ⊤` is bijective for every quasi-coherent `M`. -/
private lemma bijective_wedgeSectionsMap_spec {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (n : ℕ) :
    Function.Bijective (wedgeSectionsMap M n ⊤) := by
  let e : tilde (moduleSpecΓFunctor.obj M) ≅ M :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ M)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  let eTop := (sectionsFunctor (X := Spec R) ⊤).mapIso e
  let eTopHom : Γ(tilde (moduleSpecΓFunctor.obj M), ⊤) →ₗ[Γ(Spec R, ⊤)] Γ(M, ⊤) := eTop.hom.hom
  let extMap : extPowObj (Spec R) n (tilde (moduleSpecΓFunctor.obj M)) ⟶ extPowObj (Spec R) n M :=
    (SheafOfModules.exteriorPower (Spec R).sheaf n).map e.hom
  have hcomm : ∀ y : ⋀[Γ(Spec R, ⊤)]^n Γ(tilde (moduleSpecΓFunctor.obj M), ⊤),
      ((sectionsFunctor ⊤).map extMap)
          (wedgeSectionsMap (tilde (moduleSpecΓFunctor.obj M)) n ⊤ y) =
        wedgeSectionsMap M n ⊤ (exteriorPower.map n eTopHom y) := by
    intro y
    have hy : y ∈ Submodule.span Γ(Spec R, ⊤)
        (Set.range (exteriorPower.ιMulti Γ(Spec R, ⊤) n
          (M := Γ(tilde (moduleSpecΓFunctor.obj M), ⊤)))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      rw [exteriorPower.map_apply_ιMulti]
      exact wedgeSectionsMap_naturality e.hom n ⊤ m
    | zero => simp only [map_zero]
    | add _ _ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul a x _ hz =>
      exact (congrArg ((sectionsFunctor ⊤).map extMap)
          ((wedgeSectionsMap _ n ⊤).hom.map_smul a x)).trans
        ((((sectionsFunctor ⊤).map extMap).hom.map_smul a _).trans
          ((congrArg (a • ·) hz).trans
            (((wedgeSectionsMap M n ⊤).hom.map_smul a _).symm.trans
              (congrArg (wedgeSectionsMap M n ⊤)
                ((exteriorPower.map n eTopHom).map_smul a x).symm))))
  have h1 : Function.Bijective ((sectionsFunctor ⊤).map extMap) :=
    ConcreteCategory.bijective_of_isIso
      ((sectionsFunctor ⊤).mapIso ((SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso e)).hom
  have h2 : Function.Bijective (wedgeSectionsMap (tilde (moduleSpecΓFunctor.obj M)) n ⊤) :=
    bijective_wedgeSectionsMap_tilde _ n
  have h3 : Function.Bijective (exteriorPower.map n eTopHom) :=
    (eTop.toLinearEquiv.exteriorPower n).bijective
  have hLHS : Function.Bijective (wedgeSectionsMap M n ⊤ ∘ exteriorPower.map n eTopHom) := by
    have hEq : (wedgeSectionsMap M n ⊤ ∘ exteriorPower.map n eTopHom) =
        ((sectionsFunctor ⊤).map extMap) ∘
          wedgeSectionsMap (tilde (moduleSpecΓFunctor.obj M)) n ⊤ :=
      funext fun y ↦ (hcomm y).symm
    rw [hEq]
    exact h1.comp h2
  exact (Function.Bijective.of_comp_iff _ h3).mp hLHS

private lemma fromSpec_opensFunctor_top {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec.opensFunctor.obj ⊤ = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]

/-- Change of rings for exterior powers along a ring isomorphism and a semilinear bijection. -/
private lemma exteriorPower_changeOfRings_bijective
    {S A : CommRingCat.{u}} (eRing : S ≃+* A)
    {M₁ : Type u} [AddCommGroup M₁] [Module S M₁]
    {M₂ : Type u} [AddCommGroup M₂] [Module A M₂]
    (eM : M₁ ≃ M₂)
    (heM_add : ∀ x y, eM (x + y) = eM x + eM y)
    (heM_smul : ∀ (r : S) (x : M₁), eM (r • x) = eRing r • eM x)
    (n : ℕ) :
    ∃ φ : (⋀[S]^n M₁) →ₗ[S]
        ((ModuleCat.restrictScalars eRing.toRingHom).obj (ModuleCat.of A (⋀[A]^n M₂))),
      Function.Bijective φ ∧
        ∀ m : Fin n → M₁,
          φ (exteriorPower.ιMulti S n m) = exteriorPower.ιMulti A n (fun i ↦ eM (m i)) := by
  have heMs_add : ∀ x y : M₂, eM.symm (x + y) = eM.symm x + eM.symm y := fun x y ↦
    eM.injective (by rw [heM_add, eM.apply_symm_apply, eM.apply_symm_apply, eM.apply_symm_apply])
  have heMs_smul : ∀ (a : A) (x : M₂), eM.symm (a • x) = eRing.symm a • eM.symm x := fun a x ↦
    eM.injective (by rw [heM_smul, eRing.apply_symm_apply, eM.apply_symm_apply,
      eM.apply_symm_apply])
  let φ : (⋀[S]^n M₁) →ₗ[S]
      ((ModuleCat.restrictScalars eRing.toRingHom).obj (ModuleCat.of A (⋀[A]^n M₂))) :=
    (ModuleCat.exteriorPower.desc (R := S) (M := ModuleCat.of S M₁) (n := n)
      (N := (ModuleCat.restrictScalars eRing.toRingHom).obj (ModuleCat.of A (⋀[A]^n M₂)))
      { toFun m := exteriorPower.ιMulti A n (fun i ↦ eM (m i))
        map_update_add' m i a b := by
          classical
          have h : (fun k ↦ eM (Function.update m i (a + b) k)) =
              Function.update (fun k ↦ eM (m k)) i (eM a + eM b) := by
            ext k; by_cases hk : k = i <;> simp [hk, heM_add]
          have h1 : (fun k ↦ eM (Function.update m i a k)) =
              Function.update (fun k ↦ eM (m k)) i (eM a) := by
            ext k; by_cases hk : k = i <;> simp [hk]
          have h2 : (fun k ↦ eM (Function.update m i b k)) =
              Function.update (fun k ↦ eM (m k)) i (eM b) := by
            ext k; by_cases hk : k = i <;> simp [hk]
          rw [h, h1, h2]
          exact (exteriorPower.ιMulti A n).map_update_add _ _ _ _
        map_update_smul' m i r a := by
          classical
          have h : (fun k ↦ eM (Function.update m i (r • a) k)) =
              Function.update (fun k ↦ eM (m k)) i (eRing r • eM a) := by
            ext k; by_cases hk : k = i <;> simp [hk, heM_smul]
          have h1 : (fun k ↦ eM (Function.update m i a k)) =
              Function.update (fun k ↦ eM (m k)) i (eM a) := by
            ext k; by_cases hk : k = i <;> simp [hk]
          change exteriorPower.ιMulti A n (fun k ↦ eM (Function.update m i (r • a) k)) =
            eRing r • exteriorPower.ιMulti A n (fun k ↦ eM (Function.update m i a k))
          rw [h, h1]
          exact (exteriorPower.ιMulti A n).map_update_smul _ _ _ _
        map_eq_zero_of_eq' m i k h hik :=
          (exteriorPower.ιMulti A n).map_eq_zero_of_eq _ (congrArg eM h) hik }).hom
  let ψ : (⋀[A]^n M₂) →ₗ[A]
      ((ModuleCat.restrictScalars eRing.symm.toRingHom).obj (ModuleCat.of S (⋀[S]^n M₁))) :=
    (ModuleCat.exteriorPower.desc (R := A) (M := ModuleCat.of A M₂) (n := n)
      (N := (ModuleCat.restrictScalars eRing.symm.toRingHom).obj (ModuleCat.of S (⋀[S]^n M₁)))
      { toFun m := exteriorPower.ιMulti S n (fun i ↦ eM.symm (m i))
        map_update_add' m i a b := by
          classical
          have h : (fun k ↦ eM.symm (Function.update m i (a + b) k)) =
              Function.update (fun k ↦ eM.symm (m k)) i (eM.symm a + eM.symm b) := by
            ext k; by_cases hk : k = i <;> simp [hk, heMs_add]
          have h1 : (fun k ↦ eM.symm (Function.update m i a k)) =
              Function.update (fun k ↦ eM.symm (m k)) i (eM.symm a) := by
            ext k; by_cases hk : k = i <;> simp [hk]
          have h2 : (fun k ↦ eM.symm (Function.update m i b k)) =
              Function.update (fun k ↦ eM.symm (m k)) i (eM.symm b) := by
            ext k; by_cases hk : k = i <;> simp [hk]
          rw [h, h1, h2]
          exact (exteriorPower.ιMulti S n).map_update_add _ _ _ _
        map_update_smul' m i r a := by
          classical
          have h : (fun k ↦ eM.symm (Function.update m i (r • a) k)) =
              Function.update (fun k ↦ eM.symm (m k)) i (eRing.symm r • eM.symm a) := by
            ext k; by_cases hk : k = i <;> simp [hk, heMs_smul]
          have h1 : (fun k ↦ eM.symm (Function.update m i a k)) =
              Function.update (fun k ↦ eM.symm (m k)) i (eM.symm a) := by
            ext k; by_cases hk : k = i <;> simp [hk]
          change exteriorPower.ιMulti S n (fun k ↦ eM.symm (Function.update m i (r • a) k)) =
            eRing.symm r • exteriorPower.ιMulti S n (fun k ↦ eM.symm (Function.update m i a k))
          rw [h, h1]
          exact (exteriorPower.ιMulti S n).map_update_smul _ _ _ _
        map_eq_zero_of_eq' m i k h hik :=
          (exteriorPower.ιMulti S n).map_eq_zero_of_eq _ (congrArg eM.symm h) hik }).hom
  have hφ_mk (m : Fin n → M₁) :
      φ (exteriorPower.ιMulti S n m) = exteriorPower.ιMulti A n (fun i ↦ eM (m i)) :=
    ModuleCat.exteriorPower.desc_mk _ _
  have hψ_mk (m : Fin n → M₂) :
      ψ (exteriorPower.ιMulti A n m) = exteriorPower.ιMulti S n (fun i ↦ eM.symm (m i)) :=
    ModuleCat.exteriorPower.desc_mk _ _
  have hφψ : ∀ y : ⋀[S]^n M₁, ψ (φ y) = y := by
    intro y
    have hy : y ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S n (M := M₁))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      exact (congrArg ψ (hφ_mk m)).trans
        ((hψ_mk _).trans (congrArg (exteriorPower.ιMulti S n) (funext fun i ↦ eM.left_inv (m i))))
    | zero => exact (congrArg ψ φ.map_zero).trans ψ.map_zero
    | add a b _ _ h₁ h₂ =>
      exact (congrArg ψ (φ.map_add a b)).trans
        ((ψ.map_add (φ a) (φ b)).trans (congrArg₂ (· + ·) h₁ h₂))
    | smul r a _ hz =>
      exact (congrArg ψ (φ.map_smul r a)).trans
        ((ψ.map_smul (eRing r) (φ a)).trans (congrArg₂ (· • ·) (eRing.symm_apply_apply r) hz))
  have hψφ : ∀ y : ⋀[A]^n M₂, φ (ψ y) = y := by
    intro y
    have hy : y ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n (M := M₂))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      exact (congrArg φ (hψ_mk m)).trans
        ((hφ_mk _).trans (congrArg (exteriorPower.ιMulti A n) (funext fun i ↦ eM.right_inv (m i))))
    | zero => exact (congrArg φ ψ.map_zero).trans φ.map_zero
    | add a b _ _ h₁ h₂ =>
      exact (congrArg φ (ψ.map_add a b)).trans
        ((φ.map_add (ψ a) (ψ b)).trans (congrArg₂ (· + ·) h₁ h₂))
    | smul r a _ hz =>
      exact (congrArg φ (ψ.map_smul r a)).trans
        ((φ.map_smul (eRing.symm r) (ψ a)).trans (congrArg₂ (· • ·) (eRing.apply_symm_apply r) hz))
  exact ⟨φ, ⟨Function.LeftInverse.injective hφψ, Function.RightInverse.surjective hψφ⟩, hφ_mk⟩

/-- Pure-algebra transfer of bijectivity on exterior powers under change of rings. -/
private lemma exteriorPower_changeOfRings_bijective_of_comm
    {S A : CommRingCat.{u}} (eRing : S ≃+* A)
    {M₁ : Type u} [AddCommGroup M₁] [Module S M₁]
    {M₂ : Type u} [AddCommGroup M₂] [Module A M₂]
    {N₁ : Type u} [AddCommGroup N₁] [Module S N₁]
    {N₂ : Type u} [AddCommGroup N₂] [Module A N₂]
    (n : ℕ)
    (φ : (⋀[S]^n M₁) →ₗ[S]
      ((ModuleCat.restrictScalars eRing.toRingHom).obj (ModuleCat.of A (⋀[A]^n M₂))))
    (hφ : Function.Bijective φ)
    (w₁ : (⋀[S]^n M₁) →ₗ[S] N₁) (hw₁ : Function.Bijective w₁)
    (w₂ : (⋀[A]^n M₂) →ₗ[A] N₂)
    (c : N₁ → N₂) (hc_bij : Function.Bijective c) (hc0 : c 0 = 0)
    (hc_add : ∀ x y, c (x + y) = c x + c y)
    (hc_smul : ∀ (r : S) (x : N₁), c (r • x) = eRing r • c x)
    (hmk : ∀ m : Fin n → M₁,
      c (w₁ (exteriorPower.ιMulti S n m)) = w₂ (φ (exteriorPower.ιMulti S n m))) :
    Function.Bijective w₂ := by
  have hcomm : ∀ y : ⋀[S]^n M₁, c (w₁ y) = w₂ (φ y) := by
    intro y
    have hy : y ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S n (M := M₁))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      exact hmk m
    | zero =>
      exact (congrArg c w₁.map_zero).trans
        (hc0.trans ((congrArg w₂ φ.map_zero).trans w₂.map_zero).symm)
    | add a b _ _ h₁ h₂ =>
      exact (congrArg c (w₁.map_add a b)).trans
        ((hc_add _ _).trans
          ((congrArg₂ (· + ·) h₁ h₂).trans
            ((w₂.map_add (φ a) (φ b)).symm.trans (congrArg w₂ (φ.map_add a b).symm))))
    | smul r a _ hz =>
      exact (congrArg c (w₁.map_smul r a)).trans
        ((hc_smul r _).trans
          ((congrArg (eRing r • ·) hz).trans
            ((w₂.map_smul (eRing r) (φ a)).symm.trans (congrArg w₂ (φ.map_smul r a).symm))))
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨y₁, hy₁⟩ := hφ.2 x₁
    obtain ⟨y₂, hy₂⟩ := hφ.2 x₂
    have hEq : c (w₁ y₁) = c (w₁ y₂) :=
      (hcomm y₁).trans ((congrArg w₂ hy₁).trans (hx.trans ((congrArg w₂ hy₂).symm.trans
        (hcomm y₂).symm)))
    exact hy₁.symm.trans ((congrArg φ (hw₁.1 (hc_bij.1 hEq))).trans hy₂)
  · obtain ⟨w, hw⟩ := hc_bij.2 z
    obtain ⟨y, hy⟩ := hw₁.2 w
    exact ⟨φ y, (hcomm y).symm.trans ((congrArg c hy).trans hw)⟩

/-- For a quasi-coherent `𝒪_X`-module `M` and an affine open `U` of `X`, the canonical map
`⋀[Γ(X, U)]^n Γ(M, U) ⟶ Γ(⋀^n M, U)` is bijective. -/
theorem bijective_wedgeSectionsMap_of_isAffineOpen (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (wedgeSectionsMap M n U) := by
  let j := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let M' : (Spec Γ(X, U)).Modules := (restrictFunctor j).obj M
  have : M'.IsQuasicoherent := isQuasicoherent_restrictFunctor j M
  have hspec : Function.Bijective (wedgeSectionsMap M' n ⊤) :=
    bijective_wedgeSectionsMap_spec M' n
  have hjU : j.opensFunctor.obj ⊤ = U := fromSpec_opensFunctor_top hU
  have hbi : Function.Bijective (wedgeSectionsMap M n (j.opensFunctor.obj ⊤)) := by
    let S := Γ(Spec Γ(X, U), ⊤)
    let A := Γ(X, j.opensFunctor.obj ⊤)
    let eRing : S ≃+* A := (j.appIso ⊤).symm.commRingCatIsoToRingEquiv
    let eM : Γ(M', ⊤) ≃ Γ(M, j.opensFunctor.obj ⊤) :=
      { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    obtain ⟨φ, hφ_bij, hφ_mk⟩ := exteriorPower_changeOfRings_bijective eRing eM
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) n
    let compHom : extPowObj (Spec Γ(X, U)) n M' ⟶
        (restrictFunctor j).obj (extPowObj X n M) :=
      (SheafOfModules.pushforwardExteriorPowerComparison
        (restrictRingCatSheafHom j) n).app M
    have hcomp_iso : IsIso compHom := by
      have h : compHom = (restrictExteriorPowerIso j n).hom.app M :=
        (restrictExteriorPowerIso_hom_app (f := j) n M).symm
      rw [h]
      exact ((restrictExteriorPowerIso j n).app M).isIso_hom
    let compApp : Γ(extPowObj (Spec Γ(X, U)) n M', ⊤) →
        Γ(extPowObj X n M, j.opensFunctor.obj ⊤) :=
      fun z ↦ compHom.val.app (.op ⊤) z
    have hcompIso_bij : Function.Bijective compApp :=
      ConcreteCategory.bijective_of_isIso
        ((SheafOfModules.evaluation (Spec Γ(X, U)).ringCatSheaf (.op ⊤)).mapIso
          (@asIso _ _ _ _ compHom hcomp_iso)).hom
    have hcomp_mk (m : Fin n → Γ(M', ⊤)) :
        compApp (wedgeSectionsMap M' n ⊤ (exteriorPower.ιMulti S n m)) =
          wedgeSectionsMap M n (j.opensFunctor.obj ⊤) (φ (exteriorPower.ιMulti S n m)) := by
      have h1 := congrArg compApp (wedgeSectionsMap_ιMulti M' n ⊤ m)
      have h2 := SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
        (restrictRingCatSheafHom j) n M (.op ⊤) m
      have h3 := wedgeSectionsMap_ιMulti M n (j.opensFunctor.obj ⊤) (fun i ↦ eM (m i))
      have h4 := congrArg (wedgeSectionsMap M n (j.opensFunctor.obj ⊤)) (hφ_mk m)
      exact h1.trans (h2.trans (h3.symm.trans h4.symm))
    exact exteriorPower_changeOfRings_bijective_of_comm eRing n φ hφ_bij
      (wedgeSectionsMap M' n ⊤).hom hspec (wedgeSectionsMap M n (j.opensFunctor.obj ⊤)).hom
      compApp hcompIso_bij (compHom.val.app (.op ⊤)).hom.map_zero
      (fun x y ↦ (compHom.val.app (.op ⊤)).hom.map_add x y)
      (fun r x ↦ (compHom.val.app (.op ⊤)).hom.map_smul r x) hcomp_mk
  rw [hjU] at hbi
  exact hbi

/-- On `Spec R`, `Functor.LaxMonoidal.μ (sectionsFunctor ⊤) (tilde A) (tilde B)` is bijective. -/
private lemma bijective_sectionsFunctor_μ_tilde {R : CommRingCat.{u}} (A B : ModuleCat.{u} R) :
    Function.Bijective (Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤)
      (tilde A) (tilde B)) := by
  let S := Γ(Spec R, ⊤)
  let eR : R ≃+* S := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let SA : ModuleCat.{u} S := (sectionsFunctor (X := Spec R) ⊤).obj (tilde A)
  let SB : ModuleCat.{u} S := (sectionsFunctor (X := Spec R) ⊤).obj (tilde B)
  have hA : Function.Bijective (fun x : A ↦ (show SA from tilde.toOpen A ⊤ x)) :=
    ConcreteCategory.bijective_of_isIso ((tilde.toTildeΓNatIso (R := R)).hom.app A)
  have hB : Function.Bijective (fun x : B ↦ (show SB from tilde.toOpen B ⊤ x)) :=
    ConcreteCategory.bijective_of_isIso ((tilde.toTildeΓNatIso (R := R)).hom.app B)
  have hAB : Function.Bijective
      (fun x : (A ⊗ B : ModuleCat.{u} R) ↦
        (show ((tilde.functor R).obj (A ⊗ B)).val.obj (.op ⊤) from tilde.toOpen (A ⊗ B) ⊤ x)) :=
    ConcreteCategory.bijective_of_isIso ((tilde.toTildeΓNatIso (R := R)).hom.app (A ⊗ B))
  have hμTilde : Function.Bijective
      ((Functor.LaxMonoidal.μ (tilde.functor R) A B).val.app (.op ⊤)) :=
    ConcreteCategory.bijective_of_isIso
      ((sectionsFunctor ⊤).map (Functor.LaxMonoidal.μ (tilde.functor R) A B))
  let eA : A ≃ SA := Equiv.ofBijective _ hA
  let eB : B ≃ SB := Equiv.ofBijective _ hB
  have heA_add (x y : A) : eA (x + y) = eA x + eA y := map_add (tilde.toOpen A ⊤).hom x y
  have heA_smul (r : R) (x : A) : eA (r • x) = eR r • eA x := (tilde.toOpen A ⊤).hom.map_smul r x
  have heB_add (x y : B) : eB (x + y) = eB x + eB y := map_add (tilde.toOpen B ⊤).hom x y
  have heB_smul (r : R) (x : B) : eB (r • x) = eR r • eB x := (tilde.toOpen B ⊤).hom.map_smul r x
  have heAs_add (x y : SA) : eA.symm (x + y) = eA.symm x + eA.symm y := by
    apply eA.injective; simp only [heA_add, Equiv.apply_symm_apply]
  have heAs_smul (s : S) (x : SA) : eA.symm (s • x) = eR.symm s • eA.symm x := by
    apply eA.injective; simp only [heA_smul, eR.apply_symm_apply, Equiv.apply_symm_apply]
  have heBs_add (x y : SB) : eB.symm (x + y) = eB.symm x + eB.symm y := by
    apply eB.injective; simp only [heB_add, Equiv.apply_symm_apply]
  have heBs_smul (s : S) (x : SB) : eB.symm (s • x) = eR.symm s • eB.symm x := by
    apply eB.injective; simp only [heB_smul, eR.apply_symm_apply, Equiv.apply_symm_apply]
  let P_S : ModuleCat.{u} S := SA ⊗ SB
  let T_S := (ModuleCat.restrictScalars eR.toRingHom).obj P_S
  let T_R := (ModuleCat.restrictScalars eR.symm.toRingHom).obj (A ⊗ B : ModuleCat.{u} R)
  let φ : (A ⊗ B : ModuleCat.{u} R) →ₗ[R] T_S :=
    TensorProduct.lift (LinearMap.mk₂ R (fun (a : A) (b : B) ↦
        (show T_S from (eA a) ⊗ₜ[S] (eB b)))
      (fun a₁ a₂ b ↦ by
        change (eA (a₁ + a₂)) ⊗ₜ[S] (eB b) = (eA a₁) ⊗ₜ[S] (eB b) + (eA a₂) ⊗ₜ[S] (eB b)
        rw [heA_add, TensorProduct.add_tmul])
      (fun r a b ↦ by
        change (eA (r • a)) ⊗ₜ[S] (eB b) = eR r • ((eA a) ⊗ₜ[S] (eB b))
        rw [heA_smul, TensorProduct.smul_tmul'])
      (fun a b₁ b₂ ↦ by
        change (eA a) ⊗ₜ[S] (eB (b₁ + b₂)) = (eA a) ⊗ₜ[S] (eB b₁) + (eA a) ⊗ₜ[S] (eB b₂)
        rw [heB_add, TensorProduct.tmul_add])
      (fun r a b ↦ by
        change (eA a) ⊗ₜ[S] (eB (r • b)) = eR r • ((eA a) ⊗ₜ[S] (eB b))
        rw [heB_smul, TensorProduct.tmul_smul]))
  let ψ : P_S →ₗ[S] T_R :=
    TensorProduct.lift (LinearMap.mk₂ S (fun (a : SA) (b : SB) ↦
        (show T_R from (eA.symm a) ⊗ₜ[R] (eB.symm b)))
      (fun a₁ a₂ b ↦ by
        change (eA.symm (a₁ + a₂)) ⊗ₜ[R] (eB.symm b) =
          (eA.symm a₁) ⊗ₜ[R] (eB.symm b) + (eA.symm a₂) ⊗ₜ[R] (eB.symm b)
        rw [heAs_add, TensorProduct.add_tmul])
      (fun s a b ↦ by
        change (eA.symm (s • a)) ⊗ₜ[R] (eB.symm b) =
          eR.symm s • ((eA.symm a) ⊗ₜ[R] (eB.symm b))
        rw [heAs_smul, TensorProduct.smul_tmul'])
      (fun a b₁ b₂ ↦ by
        change (eA.symm a) ⊗ₜ[R] (eB.symm (b₁ + b₂)) =
          (eA.symm a) ⊗ₜ[R] (eB.symm b₁) + (eA.symm a) ⊗ₜ[R] (eB.symm b₂)
        rw [heBs_add, TensorProduct.tmul_add])
      (fun s a b ↦ by
        change (eA.symm a) ⊗ₜ[R] (eB.symm (s • b)) =
          eR.symm s • ((eA.symm a) ⊗ₜ[R] (eB.symm b))
        rw [heBs_smul, TensorProduct.tmul_smul]))
  have hφψ : ∀ x : (A ⊗ B : ModuleCat.{u} R), ψ (φ x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change (eA.symm (eA a)) ⊗ₜ[R] (eB.symm (eB b)) = a ⊗ₜ[R] b
      rw [eA.symm_apply_apply, eB.symm_apply_apply]
    | add x y hx hy =>
      exact (congrArg ψ (φ.map_add x y)).trans
        ((ψ.map_add (φ x) (φ y)).trans (congrArg₂ (· + ·) hx hy))
  have hψφ : ∀ x : P_S, φ (ψ x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change (eA (eA.symm a)) ⊗ₜ[S] (eB (eB.symm b)) = a ⊗ₜ[S] b
      rw [eA.apply_symm_apply, eB.apply_symm_apply]
    | add x y hx hy =>
      exact (congrArg φ (ψ.map_add x y)).trans
        ((φ.map_add (ψ x) (ψ y)).trans (congrArg₂ (· + ·) hx hy))
  have hφ_bij : Function.Bijective φ :=
    ⟨Function.LeftInverse.injective hφψ, Function.RightInverse.surjective hψφ⟩
  have hcomm : ∀ x : (A ⊗ B : ModuleCat.{u} R),
      (Functor.LaxMonoidal.μ (tilde.functor R) A B).val.app (.op ⊤)
          (Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) (tilde A) (tilde B) (φ x)) =
        (show ((tilde.functor R).obj (A ⊗ B)).val.obj (.op ⊤) from tilde.toOpen (A ⊗ B) ⊤ x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      exact tilde_μ_app_top_toOpen A B a b
    | add x y hx hy =>
      exact (congrArg ((Functor.LaxMonoidal.μ (tilde.functor R) A B).val.app (.op ⊤))
          ((congrArg (Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) (tilde A) (tilde B))
            (φ.map_add x y)).trans
            ((Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤)
              (tilde A) (tilde B)).hom.map_add (φ x) (φ y)))).trans
        ((((Functor.LaxMonoidal.μ (tilde.functor R) A B).val.app (.op ⊤)).hom.map_add _ _).trans
          ((congrArg₂ (· + ·) hx hy).trans
            ((tilde.toOpen (A ⊗ B) ⊤).hom.map_add x y).symm))
  have hcomp : Function.Bijective
      (((Functor.LaxMonoidal.μ (tilde.functor R) A B).val.app (.op ⊤)) ∘
        ((Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) (tilde A) (tilde B)) ∘ φ)) := by
    have hEq :
        (((Functor.LaxMonoidal.μ (tilde.functor R) A B).val.app (.op ⊤)) ∘
          ((Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) (tilde A) (tilde B)) ∘ φ)) =
        (fun x : (A ⊗ B : ModuleCat.{u} R) ↦
          (show ((tilde.functor R).obj (A ⊗ B)).val.obj (.op ⊤) from
            tilde.toOpen (A ⊗ B) ⊤ x)) :=
      funext hcomm
    rw [hEq]
    exact hAB
  have h1 : Function.Bijective
      ((Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) (tilde A) (tilde B)) ∘ φ) :=
    (Function.Bijective.of_comp_iff' hμTilde _).mp hcomp
  exact (Function.Bijective.of_comp_iff _ hφ_bij).mp h1

/-- On `Spec R`, `Functor.LaxMonoidal.μ (sectionsFunctor ⊤) M N` is bijective for quasi-coherent
`M` and `N`. -/
private lemma bijective_sectionsFunctor_μ_spec {R : CommRingCat.{u}} (M N : (Spec R).Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Bijective (Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) M N) := by
  let eM : tilde (moduleSpecΓFunctor.obj M) ≅ M :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ M)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  let eN : tilde (moduleSpecΓFunctor.obj N) ≅ N :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ N)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)
  have hnat := Functor.LaxMonoidal.μ_natural (sectionsFunctor (X := Spec R) ⊤) eM.hom eN.hom
  have hIsoT : IsIso ((sectionsFunctor (X := Spec R) ⊤).map eM.hom ⊗ₘ
      (sectionsFunctor (X := Spec R) ⊤).map eN.hom) :=
    inferInstanceAs (IsIso (tensorIso ((sectionsFunctor ⊤).mapIso eM)
      ((sectionsFunctor ⊤).mapIso eN)).hom)
  have hIsoMN : IsIso ((sectionsFunctor (X := Spec R) ⊤).map (eM.hom ⊗ₘ eN.hom)) :=
    inferInstanceAs (IsIso ((sectionsFunctor ⊤).mapIso (tensorIso eM eN)).hom)
  have htilde : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤)
      (tilde (moduleSpecΓFunctor.obj M)) (tilde (moduleSpecΓFunctor.obj N))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_sectionsFunctor_μ_tilde _ _)
  have hcomp : IsIso (((sectionsFunctor (X := Spec R) ⊤).map eM.hom ⊗ₘ
      (sectionsFunctor (X := Spec R) ⊤).map eN.hom) ≫
      Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) M N) := by
    rw [hnat]; infer_instance
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor (X := Spec R) ⊤) M N) :=
    IsIso.of_isIso_comp_left ((sectionsFunctor (X := Spec R) ⊤).map eM.hom ⊗ₘ
      (sectionsFunctor (X := Spec R) ⊤).map eN.hom) _
  exact ConcreteCategory.bijective_of_isIso _

/-- For quasi-coherent `𝒪_X`-modules `M, N` and an affine open `U` of `X`, the tensor comparison
`Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) ⟶ Γ(M ⊗ N, U)` is bijective. -/
theorem bijective_sectionsFunctor_μ_of_isAffineOpen (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (Functor.LaxMonoidal.μ (sectionsFunctor U) M N) := by
  let j := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let M' : (Spec Γ(X, U)).Modules := (restrictFunctor j).obj M
  let N' : (Spec Γ(X, U)).Modules := (restrictFunctor j).obj N
  have : M'.IsQuasicoherent := isQuasicoherent_restrictFunctor j M
  have : N'.IsQuasicoherent := isQuasicoherent_restrictFunctor j N
  have hspec : Function.Bijective (Functor.LaxMonoidal.μ (sectionsFunctor ⊤) M' N') :=
    bijective_sectionsFunctor_μ_spec M' N'
  have hjU : j.opensFunctor.obj ⊤ = U := fromSpec_opensFunctor_top hU
  have hbi : Function.Bijective
      (Functor.LaxMonoidal.μ (sectionsFunctor (j.opensFunctor.obj ⊤)) M N) := by
    let S := Γ(Spec Γ(X, U), ⊤)
    let A := Γ(X, j.opensFunctor.obj ⊤)
    let eRing : S ≃+* A := (j.appIso ⊤).symm.commRingCatIsoToRingEquiv
    let P_S : ModuleCat.{u} S := (sectionsFunctor ⊤).obj M' ⊗ (sectionsFunctor ⊤).obj N'
    let P_A : ModuleCat.{u} A :=
      (sectionsFunctor (j.opensFunctor.obj ⊤)).obj M ⊗
        (sectionsFunctor (j.opensFunctor.obj ⊤)).obj N
    let T_A := (ModuleCat.restrictScalars eRing.toRingHom).obj P_A
    let T_S := (ModuleCat.restrictScalars eRing.symm.toRingHom).obj P_S
    let φ : P_S →ₗ[S] T_A :=
      TensorProduct.lift (LinearMap.mk₂ S
        (fun (m : (sectionsFunctor ⊤).obj M') (n : (sectionsFunctor ⊤).obj N') ↦
          (show T_A from (show (sectionsFunctor (j.opensFunctor.obj ⊤)).obj M from m) ⊗ₜ[A]
            (show (sectionsFunctor (j.opensFunctor.obj ⊤)).obj N from n)))
        (fun m₁ m₂ n ↦ TensorProduct.add_tmul _ _ _)
        (fun s m n ↦ TensorProduct.smul_tmul' (eRing s) _ _)
        (fun m n₁ n₂ ↦ TensorProduct.tmul_add _ _ _)
        (fun s m n ↦ TensorProduct.tmul_smul (eRing s) _ _))
    let ψ : P_A →ₗ[A] T_S :=
      TensorProduct.lift (LinearMap.mk₂ A
        (fun (m : (sectionsFunctor (j.opensFunctor.obj ⊤)).obj M)
             (n : (sectionsFunctor (j.opensFunctor.obj ⊤)).obj N) ↦
          (show T_S from (show (sectionsFunctor ⊤).obj M' from m) ⊗ₜ[S]
            (show (sectionsFunctor ⊤).obj N' from n)))
        (fun m₁ m₂ n ↦ TensorProduct.add_tmul _ _ _)
        (fun a m n ↦ by
          let am : (sectionsFunctor (j.opensFunctor.obj ⊤)).obj M := a • m
          have hsm : (show (sectionsFunctor ⊤).obj M' from am) =
              eRing.symm a • (show (sectionsFunctor ⊤).obj M' from m) := by
            change a • m = eRing (eRing.symm a) • m
            rw [eRing.apply_symm_apply]
          change ((show (sectionsFunctor ⊤).obj M' from am) ⊗ₜ[S]
              (show (sectionsFunctor ⊤).obj N' from n)) =
            eRing.symm a • ((show (sectionsFunctor ⊤).obj M' from m) ⊗ₜ[S]
              (show (sectionsFunctor ⊤).obj N' from n))
          rw [hsm, TensorProduct.smul_tmul'])
        (fun m n₁ n₂ ↦ TensorProduct.tmul_add _ _ _)
        (fun a m n ↦ by
          let an : (sectionsFunctor (j.opensFunctor.obj ⊤)).obj N := a • n
          have hsm : (show (sectionsFunctor ⊤).obj N' from an) =
              eRing.symm a • (show (sectionsFunctor ⊤).obj N' from n) := by
            change a • n = eRing (eRing.symm a) • n
            rw [eRing.apply_symm_apply]
          change ((show (sectionsFunctor ⊤).obj M' from m) ⊗ₜ[S]
              (show (sectionsFunctor ⊤).obj N' from an)) =
            eRing.symm a • ((show (sectionsFunctor ⊤).obj M' from m) ⊗ₜ[S]
              (show (sectionsFunctor ⊤).obj N' from n))
          rw [hsm, TensorProduct.tmul_smul]))
    have hφψ : ∀ x : P_S, ψ (φ x) = x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul m n => rfl
      | add x y hx hy =>
        exact (congrArg ψ (φ.map_add x y)).trans
          ((ψ.map_add (φ x) (φ y)).trans (congrArg₂ (· + ·) hx hy))
    have hψφ : ∀ x : P_A, φ (ψ x) = x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul m n => rfl
      | add x y hx hy =>
        exact (congrArg φ (ψ.map_add x y)).trans
          ((φ.map_add (ψ x) (ψ y)).trans (congrArg₂ (· + ·) hx hy))
    have hφ_bij : Function.Bijective φ :=
      ⟨Function.LeftInverse.injective hφψ, Function.RightInverse.surjective hψφ⟩
    have hμRest_bij : Function.Bijective
        ((Functor.LaxMonoidal.μ (restrictFunctor j) M N).val.app (.op ⊤)) :=
      ConcreteCategory.bijective_of_isIso
        ((sectionsFunctor ⊤).map (Functor.LaxMonoidal.μ (restrictFunctor j) M N))
    have hcomm : ∀ x : P_S,
        (Functor.LaxMonoidal.μ (restrictFunctor j) M N).val.app (.op ⊤)
            (Functor.LaxMonoidal.μ (sectionsFunctor ⊤) M' N' x) =
          Functor.LaxMonoidal.μ (sectionsFunctor (j.opensFunctor.obj ⊤)) M N (φ x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul m n =>
        exact SheafOfModules.pushforward_μ_app_tmul
          (restrictRingCatSheafHom j) M N (.op ⊤) m n
      | add x y hx hy =>
        exact (congrArg ((Functor.LaxMonoidal.μ (restrictFunctor j) M N).val.app (.op ⊤))
            ((Functor.LaxMonoidal.μ (sectionsFunctor ⊤) M' N').hom.map_add x y)).trans
          ((((Functor.LaxMonoidal.μ (restrictFunctor j) M N).val.app (.op ⊤)).hom.map_add _ _).trans
            ((congrArg₂ (· + ·) hx hy).trans
              (((Functor.LaxMonoidal.μ (sectionsFunctor (j.opensFunctor.obj ⊤)) M N).hom.map_add
                (φ x) (φ y)).symm.trans
                (congrArg (Functor.LaxMonoidal.μ (sectionsFunctor (j.opensFunctor.obj ⊤)) M N)
                  (φ.map_add x y).symm))))
    have hLHS : Function.Bijective
        (Functor.LaxMonoidal.μ (sectionsFunctor (j.opensFunctor.obj ⊤)) M N ∘ φ) := by
      have hEq : (Functor.LaxMonoidal.μ (sectionsFunctor (j.opensFunctor.obj ⊤)) M N ∘ φ) =
          (Functor.LaxMonoidal.μ (restrictFunctor j) M N).val.app (.op ⊤) ∘
            Functor.LaxMonoidal.μ (sectionsFunctor ⊤) M' N' :=
        funext fun x ↦ (hcomm x).symm
      rw [hEq]
      exact hμRest_bij.comp hspec
    exact (Function.Bijective.of_comp_iff _ hφ_bij).mp hLHS
  rw [hjU] at hbi
  exact hbi

/-- Naturality of `Functor.LaxMonoidal.μ (sectionsFunctor U)` under restriction `V ⟶ U`. -/
lemma sectionsFunctor_μ_res (M N : X.Modules) {U V : X.Opens} (i : V ⟶ U)
    (m : (sectionsFunctor U).obj M) (n : (sectionsFunctor U).obj N) :
    (M ⊗ N).presheaf.map i.op
        (Functor.LaxMonoidal.μ (sectionsFunctor U) M N (m ⊗ₜ[Γ(X, U)] n)) =
      Functor.LaxMonoidal.μ (sectionsFunctor V) M N
        ((show (sectionsFunctor V).obj M from M.presheaf.map i.op m) ⊗ₜ[Γ(X, V)]
          (show (sectionsFunctor V).obj N from N.presheaf.map i.op n)) := by
  let F : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf := _root_.SheafOfModules.forget _
  let : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf
  have hnat := PresheafOfModules.naturality_apply (Functor.LaxMonoidal.μ F M N) i.op
    (m ⊗ₜ[Γ(X, U)] n)
  exact hnat.symm

end SectionsComparison

/-! ### Section 3: Short-exact determinant multiplicativity on any scheme -/

section DeterminantShortExact

variable {X : Scheme.{u}} {r₁ r₃ : ℕ}
  {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
  {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}

private lemma isQuasicoherent_extPowObj {r : ℕ} (E : FixedRank X r) :
    (extPowObj X r E.obj.obj).IsQuasicoherent :=
  @Eq.subst X.Modules (fun M ↦ M.IsQuasicoherent) _ _ (determinant_obj_obj E)
    (inferInstance : ((determinant X r).obj E).obj.IsQuasicoherent)

/-- Sections of a fixed-rank vector bundle over an affine open `U` form a finitely generated
projective `Γ(X, U)`-module of constant rank `r`. -/
theorem affineOpen_fixedRank_data (U : X.Opens) (hU : IsAffineOpen U)
    {r : ℕ} (E : FixedRank X r) :
    Module.Finite Γ(X, U) Γ(E.obj.obj, U) ∧
      Module.Projective Γ(X, U) Γ(E.obj.obj, U) ∧
      ∀ p : PrimeSpectrum Γ(X, U), Module.rankAtStalk Γ(E.obj.obj, U) p = r := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let ePull : (restrictFunctor hU.fromSpec).obj E.obj.obj ≅
      ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E.obj).obj :=
    (restrictFunctorIsoPullback hU.fromSpec).app E.obj.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E.obj).symm
  let E' : FiniteLocallyFreeSheaf (Spec Γ(X, U)) :=
    ⟨(restrictFunctor hU.fromSpec).obj E.obj.obj,
      (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U))).prop_of_iso ePull.symm
        ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E.obj).property⟩
  have hfp := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E'
  have : Module.Finite Γ(X, U) (moduleSpecΓFunctor.obj E'.obj) := hfp.1
  have : Module.Projective Γ(X, U) (moduleSpecΓFunctor.obj E'.obj) := hfp.2
  let e : Γ(E.obj.obj, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj E'.obj :=
    E.obj.obj.fromSpecSectionsEquiv hU
  have : Module.Finite Γ(X, U) Γ(E.obj.obj, U) := Module.Finite.equiv e.symm
  have : Module.Projective Γ(X, U) Γ(E.obj.obj, U) := Module.Projective.of_equiv e.symm
  refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
  let eLoc : LocalizedModule p.asIdeal.primeCompl Γ(E.obj.obj, U) ≃ₗ[Localization.AtPrime p.asIdeal]
      LocalizedModule p.asIdeal.primeCompl (moduleSpecΓFunctor.obj E'.obj) :=
    LinearEquiv.ofLinearMap
      (LocalizedModule.map p.asIdeal.primeCompl e.toLinearMap)
      (LocalizedModule.map p.asIdeal.primeCompl e.symm.toLinearMap)
      (by
        ext m
        induction m using LocalizedModule.induction_on with
        | h x s => simp)
      (by
        ext m
        induction m using LocalizedModule.induction_on with
        | h x s => simp)
  have h1 : Module.rankAtStalk Γ(E.obj.obj, U) p =
      Module.rankAtStalk (moduleSpecΓFunctor.obj E'.obj) p := eLoc.finrank_eq
  let x : Spec Γ(X, U) := p
  have hrank : E'.rank x = ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E.obj).rank x :=
    congrArg (fun q : LocallyConstant _ ℕ ↦ q x)
      (FiniteLocallyFreeSheaf.rank_eq_of_iso
        (E := E') (F := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E.obj) ePull)
  rw [h1, ← FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk E' p]
  change E'.rank x = r
  rw [hrank, FiniteLocallyFreeSheaf.rank_pullback_apply, FixedRank.rank_apply]

/-- Linear map on sections over `U` induced by a morphism of `𝒪_X`-modules. -/
private def secMap {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  ((sectionsFunctor U).map φ).hom

private lemma affineOpen_shortExact_sections (hS : (ShortComplex.mk f g w).ShortExact)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Injective (secMap f U) ∧
      Function.Exact (secMap f U) (secMap g U) ∧
      Function.Surjective (secMap g U) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hS' : ((ShortComplex.mk f g w).map (restrictFunctor hU.fromSpec)).ShortExact :=
    ShortComplex.ShortExact.map_of_exact hS (restrictFunctor hU.fromSpec)
  have : ((ShortComplex.mk f g w).map (restrictFunctor hU.fromSpec)).X₂.IsQuasicoherent :=
    isQuasicoherent_restrictFunctor hU.fromSpec E₂.obj.obj
  have : ((ShortComplex.mk f g w).map (restrictFunctor hU.fromSpec)).X₃.IsQuasicoherent :=
    isQuasicoherent_restrictFunctor hU.fromSpec E₃.obj.obj
  have hSΓ : (((ShortComplex.mk f g w).map (restrictFunctor hU.fromSpec)).map
      moduleSpecΓFunctor).ShortExact :=
    TauCeti.AlgebraicGeometry.shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS'
  have hfΓ : Function.Injective
      (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map f)).hom :=
    (ModuleCat.mono_iff_injective _).mp hSΓ.mono_f
  have hgΓ : Function.Surjective
      (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map g)).hom :=
    (ModuleCat.epi_iff_surjective _).mp hSΓ.epi_g
  have hfgΓ : Function.Exact
      (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map f)).hom
      (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map g)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSΓ.exact
  let e₁ : Γ(E₁.obj.obj, U) ≃ₗ[Γ(X, U)]
      moduleSpecΓFunctor.obj ((restrictFunctor hU.fromSpec).obj E₁.obj.obj) :=
    E₁.obj.obj.fromSpecSectionsEquiv hU
  let e₂ : Γ(E₂.obj.obj, U) ≃ₗ[Γ(X, U)]
      moduleSpecΓFunctor.obj ((restrictFunctor hU.fromSpec).obj E₂.obj.obj) :=
    E₂.obj.obj.fromSpecSectionsEquiv hU
  let e₃ : Γ(E₃.obj.obj, U) ≃ₗ[Γ(X, U)]
      moduleSpecΓFunctor.obj ((restrictFunctor hU.fromSpec).obj E₃.obj.obj) :=
    E₃.obj.obj.fromSpecSectionsEquiv hU
  have hnat_f (x : Γ(E₁.obj.obj, U)) :
      (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map f)).hom (e₁ x) =
        e₂ (secMap f U x) :=
    Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality E₁.obj.obj f hU x
  have hnat_g (y : Γ(E₂.obj.obj, U)) :
      (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map g)).hom (e₂ y) =
        e₃ (secMap g U y) :=
    Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality E₂.obj.obj g hU y
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply e₁.injective
    apply hfΓ
    rw [hnat_f, hnat_f, hab]
  · intro y
    constructor
    · intro hy
      have hy' : (moduleSpecΓFunctor.map ((restrictFunctor hU.fromSpec).map g)).hom (e₂ y) = 0 :=
        (hnat_g y).trans ((congrArg e₃ hy).trans e₃.map_zero)
      obtain ⟨x', hx'⟩ := (hfgΓ (e₂ y)).mp hy'
      refine ⟨e₁.symm x', e₂.injective ?_⟩
      rw [← hnat_f, e₁.apply_symm_apply, hx']
    · rintro ⟨x, rfl⟩
      apply e₃.injective
      rw [← hnat_g, ← hnat_f, map_zero]
      exact (hfgΓ _).mpr ⟨e₁ x, rfl⟩
  · intro z
    obtain ⟨y', hy'⟩ := hgΓ (e₃ z)
    refine ⟨e₂.symm y', e₃.injective ?_⟩
    rw [← hnat_g, e₂.apply_symm_apply, hy']

/-- On an affine open `U`, the canonical determinant isomorphism on sections of exterior powers
`Γ(⋀^{r₁} E₁ ⊗ ⋀^{r₃} E₃, U) ≃ₗ[Γ(X, U)] Γ(⋀^{r₁ + r₃} E₂, U)`. -/
private def affineDetEquiv (hS : (ShortComplex.mk f g w).ShortExact)
    (U : X.Opens) (hU : IsAffineOpen U) :
    ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X (r₁ + r₃) E₂.obj.obj)) := by
  have ⟨hfin₁, hproj₁, hr₁⟩ := affineOpen_fixedRank_data U hU E₁
  have ⟨hfin₃, hproj₃, hr₃⟩ := affineOpen_fixedRank_data U hU E₃
  have ⟨hf, hfg, hg⟩ := affineOpen_shortExact_sections hS U hU
  let eDet : TensorProduct Γ(X, U) (⋀[Γ(X, U)]^r₁ Γ(E₁.obj.obj, U))
      (⋀[Γ(X, U)]^r₃ Γ(E₃.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ⋀[Γ(X, U)]^(r₁ + r₃) Γ(E₂.obj.obj, U) :=
    exteriorPower.projectiveShortExactDetEquiv hf hfg hg hr₁ hr₃
  have : (extPowObj X r₁ E₁.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₁
  have : (extPowObj X r₃ E₃.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₃
  let w₁ : (⋀[Γ(X, U)]^r₁ Γ(E₁.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj)) :=
    LinearEquiv.ofBijective (wedgeSectionsMap E₁.obj.obj r₁ U).hom
      (bijective_wedgeSectionsMap_of_isAffineOpen E₁.obj.obj r₁ hU)
  let w₃ : (⋀[Γ(X, U)]^r₃ Γ(E₃.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X r₃ E₃.obj.obj)) :=
    LinearEquiv.ofBijective (wedgeSectionsMap E₃.obj.obj r₃ U).hom
      (bijective_wedgeSectionsMap_of_isAffineOpen E₃.obj.obj r₃ hU)
  let w₂ : (⋀[Γ(X, U)]^(r₁ + r₃) Γ(E₂.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X (r₁ + r₃) E₂.obj.obj)) :=
    LinearEquiv.ofBijective (wedgeSectionsMap E₂.obj.obj (r₁ + r₃) U).hom
      (bijective_wedgeSectionsMap_of_isAffineOpen E₂.obj.obj (r₁ + r₃) hU)
  let mU : TensorProduct Γ(X, U) ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj))
      ((sectionsFunctor U).obj (extPowObj X r₃ E₃.obj.obj)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj)) :=
    LinearEquiv.ofBijective
      (Functor.LaxMonoidal.μ (sectionsFunctor U)
        (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj)).hom
      (bijective_sectionsFunctor_μ_of_isAffineOpen
        (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj) hU)
  exact ((TensorProduct.congr w₁ w₃).trans mU).symm.trans (eDet.trans w₂)

private lemma affineDetEquiv_apply_tmul (hS : (ShortComplex.mk f g w).ShortExact)
    (U : X.Opens) (hU : IsAffineOpen U)
    (u : Fin r₁ → Γ(E₁.obj.obj, U)) (v : Fin r₃ → Γ(E₂.obj.obj, U)) :
    affineDetEquiv hS U hU
      (Functor.LaxMonoidal.μ (sectionsFunctor U)
        (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj)
        (wedgeSectionsMap E₁.obj.obj r₁ U (exteriorPower.ιMulti Γ(X, U) r₁ u) ⊗ₜ[Γ(X, U)]
          wedgeSectionsMap E₃.obj.obj r₃ U
            (exteriorPower.ιMulti Γ(X, U) r₃ (fun k ↦ secMap g U (v k))))) =
      wedgeSectionsMap E₂.obj.obj (r₁ + r₃) U
        (exteriorPower.ιMulti Γ(X, U) (r₁ + r₃)
          (Fin.append (fun k ↦ secMap f U (u k)) v)) := by
  have ⟨hfin₁, hproj₁, hr₁⟩ := affineOpen_fixedRank_data U hU E₁
  have ⟨hfin₃, hproj₃, hr₃⟩ := affineOpen_fixedRank_data U hU E₃
  have ⟨hf, hfg, hg⟩ := affineOpen_shortExact_sections hS U hU
  have : (extPowObj X r₁ E₁.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₁
  have : (extPowObj X r₃ E₃.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₃
  let w₁ : (⋀[Γ(X, U)]^r₁ Γ(E₁.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj)) :=
    LinearEquiv.ofBijective (wedgeSectionsMap E₁.obj.obj r₁ U).hom
      (bijective_wedgeSectionsMap_of_isAffineOpen E₁.obj.obj r₁ hU)
  let w₃ : (⋀[Γ(X, U)]^r₃ Γ(E₃.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X r₃ E₃.obj.obj)) :=
    LinearEquiv.ofBijective (wedgeSectionsMap E₃.obj.obj r₃ U).hom
      (bijective_wedgeSectionsMap_of_isAffineOpen E₃.obj.obj r₃ hU)
  let w₂ : (⋀[Γ(X, U)]^(r₁ + r₃) Γ(E₂.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X (r₁ + r₃) E₂.obj.obj)) :=
    LinearEquiv.ofBijective (wedgeSectionsMap E₂.obj.obj (r₁ + r₃) U).hom
      (bijective_wedgeSectionsMap_of_isAffineOpen E₂.obj.obj (r₁ + r₃) hU)
  let mU : TensorProduct Γ(X, U) ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj))
      ((sectionsFunctor U).obj (extPowObj X r₃ E₃.obj.obj)) ≃ₗ[Γ(X, U)]
      ((sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj)) :=
    LinearEquiv.ofBijective
      (Functor.LaxMonoidal.μ (sectionsFunctor U)
        (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj)).hom
      (bijective_sectionsFunctor_μ_of_isAffineOpen
        (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj) hU)
  let eDet : TensorProduct Γ(X, U) (⋀[Γ(X, U)]^r₁ Γ(E₁.obj.obj, U))
      (⋀[Γ(X, U)]^r₃ Γ(E₃.obj.obj, U)) ≃ₗ[Γ(X, U)]
      ⋀[Γ(X, U)]^(r₁ + r₃) Γ(E₂.obj.obj, U) :=
    exteriorPower.projectiveShortExactDetEquiv hf hfg hg hr₁ hr₃
  let lhs0 := exteriorPower.ιMulti Γ(X, U) r₁ u ⊗ₜ[Γ(X, U)]
      exteriorPower.ιMulti Γ(X, U) r₃ (fun k ↦ secMap g U (v k))
  have h1 : ((TensorProduct.congr w₁ w₃).trans mU) lhs0 =
      Functor.LaxMonoidal.μ (sectionsFunctor U)
        (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj)
        (wedgeSectionsMap E₁.obj.obj r₁ U (exteriorPower.ιMulti Γ(X, U) r₁ u) ⊗ₜ[Γ(X, U)]
          wedgeSectionsMap E₃.obj.obj r₃ U
            (exteriorPower.ιMulti Γ(X, U) r₃ (fun k ↦ secMap g U (v k)))) := rfl
  rw [← h1]
  change w₂ (eDet (((TensorProduct.congr w₁ w₃).trans mU).symm
      (((TensorProduct.congr w₁ w₃).trans mU) lhs0))) = _
  rw [LinearEquiv.symm_apply_apply]
  change wedgeSectionsMap E₂.obj.obj (r₁ + r₃) U
    (eDet (exteriorPower.ιMulti Γ(X, U) r₁ u ⊗ₜ[Γ(X, U)]
      exteriorPower.ιMulti Γ(X, U) r₃ (secMap g U ∘ v))) = _
  rw [exteriorPower.projectiveShortExactDetEquiv_tmul_ιMulti]
  rfl

private lemma affineDetEquiv_naturality (hS : (ShortComplex.mk f g w).ShortExact)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ⟶ U)
    (x : (sectionsFunctor U).obj (extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj)) :
    (show (sectionsFunctor V).obj (extPowObj X (r₁ + r₃) E₂.obj.obj) from
        (extPowObj X (r₁ + r₃) E₂.obj.obj).presheaf.map i.op (affineDetEquiv hS U hU x)) =
      affineDetEquiv hS V hV
        (show (sectionsFunctor V).obj (extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj) from
          (extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj).presheaf.map i.op x) := by
  let M : X.Modules := extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj
  let N : X.Modules := extPowObj X (r₁ + r₃) E₂.obj.obj
  have : (extPowObj X r₁ E₁.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₁
  have : (extPowObj X r₃ E₃.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₃
  have ⟨_, _, hg⟩ := affineOpen_shortExact_sections hS U hU
  let mU := Functor.LaxMonoidal.μ (sectionsFunctor U)
    (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj)
  let rN (y : (sectionsFunctor U).obj N) : (sectionsFunctor V).obj N := N.presheaf.map i.op y
  let rM (y : (sectionsFunctor U).obj M) : (sectionsFunctor V).obj M := M.presheaf.map i.op y
  have hrN_zero : rN 0 = 0 := (N.presheaf.map i.op).hom.map_zero
  have hrM_zero : rM 0 = 0 := (M.presheaf.map i.op).hom.map_zero
  have hrN_add (a b : (sectionsFunctor U).obj N) : rN (a + b) = rN a + rN b :=
    (N.presheaf.map i.op).hom.map_add a b
  have hrM_add (a b : (sectionsFunctor U).obj M) : rM (a + b) = rM a + rM b :=
    (M.presheaf.map i.op).hom.map_add a b
  have hrN_smul (r : Γ(X, U)) (a : (sectionsFunctor U).obj N) :
      rN (r • a) = (X.presheaf.map i.op r) • rN a :=
    PresheafOfModules.map_smul N.val i.op r a
  have hrM_smul (r : Γ(X, U)) (a : (sectionsFunctor U).obj M) :
      rM (r • a) = (X.presheaf.map i.op r) • rM a :=
    PresheafOfModules.map_smul M.val i.op r a
  have hzero : rN (affineDetEquiv hS U hU 0) = affineDetEquiv hS V hV (rM 0) := by
    rw [(affineDetEquiv hS U hU).map_zero, hrN_zero, hrM_zero, (affineDetEquiv hS V hV).map_zero]
  have hadd (y₁ y₂ : (sectionsFunctor U).obj M)
      (h₁ : rN (affineDetEquiv hS U hU y₁) = affineDetEquiv hS V hV (rM y₁))
      (h₂ : rN (affineDetEquiv hS U hU y₂) = affineDetEquiv hS V hV (rM y₂)) :
      rN (affineDetEquiv hS U hU (y₁ + y₂)) = affineDetEquiv hS V hV (rM (y₁ + y₂)) := by
    rw [(affineDetEquiv hS U hU).map_add, hrN_add, h₁, h₂,
      hrM_add, (affineDetEquiv hS V hV).map_add]
  have hsmul (r : Γ(X, U)) (y : (sectionsFunctor U).obj M)
      (hy : rN (affineDetEquiv hS U hU y) = affineDetEquiv hS V hV (rM y)) :
      rN (affineDetEquiv hS U hU (r • y)) = affineDetEquiv hS V hV (rM (r • y)) := by
    rw [(affineDetEquiv hS U hU).map_smul, hrN_smul, hy,
      hrM_smul, (affineDetEquiv hS V hV).map_smul]
  change rN (affineDetEquiv hS U hU x) = affineDetEquiv hS V hV (rM x)
  obtain ⟨t, rfl⟩ := (bijective_sectionsFunctor_μ_of_isAffineOpen
    (extPowObj X r₁ E₁.obj.obj) (extPowObj X r₃ E₃.obj.obj) hU).2 x
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ht₁ ht₂ =>
    rw [mU.hom.map_add]
    exact hadd _ _ ht₁ ht₂
  | tmul a b =>
    obtain ⟨a', rfl⟩ := (bijective_wedgeSectionsMap_of_isAffineOpen E₁.obj.obj r₁ hU).2 a
    obtain ⟨b', rfl⟩ := (bijective_wedgeSectionsMap_of_isAffineOpen E₃.obj.obj r₃ hU).2 b
    have ha' : a' ∈ Submodule.span Γ(X, U)
        (Set.range (exteriorPower.ιMulti Γ(X, U) r₁ (M := Γ(E₁.obj.obj, U)))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction ha' using Submodule.span_induction with
    | zero =>
      rw [(wedgeSectionsMap E₁.obj.obj r₁ U).hom.map_zero, TensorProduct.zero_tmul, mU.hom.map_zero]
      exact hzero
    | add x₁ x₂ _ _ h₁ h₂ =>
      rw [(wedgeSectionsMap E₁.obj.obj r₁ U).hom.map_add, TensorProduct.add_tmul, mU.hom.map_add]
      exact hadd _ _ h₁ h₂
    | smul r x₁ _ hz =>
      rw [(wedgeSectionsMap E₁.obj.obj r₁ U).hom.map_smul, ← TensorProduct.smul_tmul',
        mU.hom.map_smul]
      exact hsmul r _ hz
    | mem _ hma =>
      obtain ⟨u, rfl⟩ := hma
      have hb' : b' ∈ Submodule.span Γ(X, U)
          (Set.range (exteriorPower.ιMulti Γ(X, U) r₃ (M := Γ(E₃.obj.obj, U)))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hb' using Submodule.span_induction with
      | zero =>
        rw [(wedgeSectionsMap E₃.obj.obj r₃ U).hom.map_zero, TensorProduct.tmul_zero,
          mU.hom.map_zero]
        exact hzero
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [(wedgeSectionsMap E₃.obj.obj r₃ U).hom.map_add, TensorProduct.tmul_add, mU.hom.map_add]
        exact hadd _ _ h₁ h₂
      | smul r y₁ _ hz =>
        rw [(wedgeSectionsMap E₃.obj.obj r₃ U).hom.map_smul, TensorProduct.tmul_smul,
          mU.hom.map_smul]
        exact hsmul r _ hz
      | mem _ hmb =>
        obtain ⟨z, rfl⟩ := hmb
        let v : Fin r₃ → Γ(E₂.obj.obj, U) := fun k ↦ (hg (z k)).choose
        have hv : (fun k ↦ secMap g U (v k)) = z :=
          funext fun k ↦ (hg (z k)).choose_spec
        rw [← hv]
        change (extPowObj X (r₁ + r₃) E₂.obj.obj).presheaf.map i.op
            (affineDetEquiv hS U hU (mU _)) =
          affineDetEquiv hS V hV
            (show (sectionsFunctor V).obj M from M.presheaf.map i.op (mU _))
        rw [affineDetEquiv_apply_tmul hS U hU u v,
          wedgeSectionsMap_res E₂.obj.obj (r₁ + r₃) i]
        have hresM := sectionsFunctor_μ_res (extPowObj X r₁ E₁.obj.obj)
          (extPowObj X r₃ E₃.obj.obj) i
          (wedgeSectionsMap E₁.obj.obj r₁ U (exteriorPower.ιMulti Γ(X, U) r₁ u))
          (wedgeSectionsMap E₃.obj.obj r₃ U
            (exteriorPower.ιMulti Γ(X, U) r₃ (fun k ↦ secMap g U (v k))))
        rw [hresM, wedgeSectionsMap_res E₁.obj.obj r₁ i,
          wedgeSectionsMap_res E₃.obj.obj r₃ i]
        have hg_res : (fun k ↦ E₃.obj.obj.presheaf.map i.op (secMap g U (v k))) =
            (fun k ↦ secMap g V (E₂.obj.obj.presheaf.map i.op (v k))) :=
          funext fun k ↦ (ConcreteCategory.congr_hom (g.val.naturality i.op) (v k)).symm
        rw [hg_res, affineDetEquiv_apply_tmul hS V hV]
        congr 2
        ext k
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
        · simp only [Fin.append_left]
          exact (ConcreteCategory.congr_hom (f.val.naturality i.op) (u j)).symm
        · simp only [Fin.append_right]

/-- **Short-exact multiplicativity of the determinant on any scheme.**
Given a short exact sequence `0 → E₁ → E₂ → E₃ → 0` of fixed-rank vector bundles of ranks
`r₁`, `r₁ + r₃`, `r₃` on a scheme `X`, there is a canonical isomorphism
`det E₁ ⊗ det E₃ ≅ det E₂`. -/
def determinantShortExactIso (hS : (ShortComplex.mk f g w).ShortExact) :
    InvertibleSheaf.tensorProduct ((determinant X r₁).obj E₁) ((determinant X r₃).obj E₃) ≅
      (determinant X (r₁ + r₃)).obj E₂ := by
  let M : X.Modules := extPowObj X r₁ E₁.obj.obj ⊗ extPowObj X r₃ E₃.obj.obj
  let N : X.Modules := extPowObj X (r₁ + r₃) E₂.obj.obj
  have : (extPowObj X r₁ E₁.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₁
  have : (extPowObj X r₃ E₃.obj.obj).IsQuasicoherent := isQuasicoherent_extPowObj E₃
  have : M.IsQuasicoherent := inferInstance
  have : N.IsQuasicoherent := isQuasicoherent_extPowObj E₂
  let ι : X.affineOpens → X.Opens := Subtype.val
  have hbasis : TopologicalSpace.Opens.IsBasis (Set.range ι) := by
    convert X.isBasis_affineOpens using 1
    ext U
    simp [ι]
  let αBasis : (inducedFunctor ι).op ⋙ M.presheaf ⟶ (inducedFunctor ι).op ⋙ N.presheaf :=
    { app U := AddCommGrpCat.ofHom (affineDetEquiv hS U.unop.1 U.unop.2).toAddMonoidHom
      naturality {U V} i := by
        ext x
        exact (affineDetEquiv_naturality hS U.unop.2 V.unop.2 i.unop.hom x).symm }
  let αSheaf : M.presheaf ⟶ N.presheaf :=
    TopCat.Sheaf.restrictHomEquivHom M.presheaf ⟨N.presheaf, N.isSheaf⟩ hbasis αBasis
  have hα_affine (U : X.affineOpens) :
      αSheaf.app (.op U.1) =
        AddCommGrpCat.ofHom (affineDetEquiv hS U.1 U.2).toAddMonoidHom :=
    TopCat.Sheaf.extend_hom_app M.presheaf ⟨N.presheaf, N.isSheaf⟩ hbasis αBasis U
  let Ψval : M.val ⟶ N.val :=
    PresheafOfModules.homMk αSheaf fun W t m ↦ by
      apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
      intro x hxW
      obtain ⟨_, ⟨_, ⟨U', rfl⟩, rfl⟩, hxU, hUW⟩ := hbasis.exists_subset_of_mem_open hxW W.unop.2
      refine ⟨U'.1, hUW, hxU, ?_⟩
      let i : U'.1 ⟶ W.unop := homOfLE hUW
      have hn (z : M.val.obj W) :
          αSheaf.app (.op U'.1) (M.presheaf.map i.op z) =
            N.presheaf.map i.op (αSheaf.app W z) :=
        ConcreteCategory.congr_hom (αSheaf.naturality i.op) z
      have hMsmul : M.presheaf.map i.op (t • m) =
          (X.presheaf.map i.op t) •
            (show (sectionsFunctor U'.1).obj M from M.presheaf.map i.op m) :=
        PresheafOfModules.map_smul M.val i.op t m
      have hNsmul (y : N.val.obj W) : N.presheaf.map i.op (t • y) =
          (X.presheaf.map i.op t) •
            (show (sectionsFunctor U'.1).obj N from N.presheaf.map i.op y) :=
        PresheafOfModules.map_smul N.val i.op t y
      change N.presheaf.map i.op (αSheaf.app W (t • m)) =
        N.presheaf.map i.op (t • (show N.val.obj W from αSheaf.app W m))
      rw [← hn (t • m), hMsmul, hNsmul, ← hn m, hα_affine U']
      exact (affineDetEquiv hS U'.1 U'.2).map_smul _ _
  let Ψ : M ⟶ N := ⟨Ψval⟩
  have hΨ_bij (U : X.affineOpens) : Function.Bijective (Ψ.app U.1) := by
    change Function.Bijective (αSheaf.app (.op U.1))
    rw [hα_affine U]
    exact (affineDetEquiv hS U.1 U.2).bijective
  have hΨ_iso : IsIso Ψ :=
    Scheme.Modules.Hom.isIso_of_bijective_app Ψ
      (U := fun U : X.affineOpens ↦ U.1) (fun U ↦ U.2) (iSup_affineOpens_eq_top X) hΨ_bij
  let eM : ((determinant X r₁).obj E₁).obj ⊗ ((determinant X r₃).obj E₃).obj ≅ M :=
    tensorIso (eqToIso (determinant_obj_obj E₁)) (eqToIso (determinant_obj_obj E₃))
  let eN : N ≅ ((determinant X (r₁ + r₃)).obj E₂).obj :=
    eqToIso (determinant_obj_obj E₂).symm
  exact ObjectProperty.isoMk (SheafOfModules.isInvertible X)
    (InvertibleSheaf.tensorProductObjIso ((determinant X r₁).obj E₁) ((determinant X r₃).obj E₃) ≪≫
      eM ≪≫ @asIso _ _ _ _ Ψ hΨ_iso ≪≫ eN)

end DeterminantShortExact

end

end TauCeti.AlgebraicGeometry
