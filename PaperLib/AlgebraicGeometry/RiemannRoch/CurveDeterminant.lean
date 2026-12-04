module

public import PaperLib.AlgebraicGeometry.RiemannRoch.CurveResolution
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic

import PaperLib.AlgebraicGeometry.AlgebraicCycle.NormOrder
import Mathlib.RingTheory.LocalRing.Length
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Determinant degree identity for vector bundles on regular proper curves

On a regular proper integral curve `C` over a field `K`, every constant-rank `r` finite locally
free sheaf `E` satisfies `E.vectorBundleDegree K = (det E).eulerDegree K`. We establish
`(det E) ⊗ L ≅ det (E ⊞ L)`, verify the identity on `iterBiprod r L`, embed
`iterBiprod r 𝒪_C(D) ↪ E` via `exists_mono_iterBiprod_of_fixedRank`, and compare the torsion
cokernels `cokernel φ` and `cokernel (det φ)` locally at each closed point via
`Matrix.length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one`.

## Main declarations

- `TauCeti.AlgebraicGeometry.vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver`:
  Atiyah–Weil determinant degree identity `E.vectorBundleDegree K = (det E).eulerDegree K` for
  any constant-rank finite locally free sheaf `E` on a regular proper integral curve.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Order
open scoped TensorProduct
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Two sections of a scheme module over an open `W` are equal if they agree on an open
neighborhood of every point of `W`. -/
private lemma eq_of_exists_open_map_eq {X : Scheme.{u}} {M : X.Modules} {W : X.Opens}
    {s t : Γ(M, W)}
    (hloc : ∀ x : W, ∃ (V : X.Opens) (hVW : V ≤ W), x.1 ∈ V ∧
      M.presheaf.map (homOfLE hVW).op s = M.presheaf.map (homOfLE hVW).op t) :
    s = t := by
  let Ufam : W → X.Opens := fun x ↦ (hloc x).choose
  have hle : ∀ x : W, Ufam x ≤ W := fun x ↦ (hloc x).choose_spec.choose
  have hcov : W ≤ ⨆ x : W, Ufam x := fun y hy ↦
    Opens.mem_iSup.mpr ⟨⟨y, hy⟩, (hloc ⟨y, hy⟩).choose_spec.choose_spec.1⟩
  exact TopCat.Sheaf.eq_of_locally_eq'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    Ufam W (fun x ↦ homOfLE (hle x)) hcov s t fun x ↦
      (hloc x).choose_spec.choose_spec.2

/-- The `Γ(X, U)`-linear map on sections over `U` induced by a morphism of `𝒪_X`-modules. -/
private def sectionsLinearMap {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) where
  toFun := φ.app U
  map_add' := map_add (φ.app U).hom
  map_smul' r s := (φ.val.app (op U)).hom.map_smul r s

/-! ### Section 1: Determinant of a biproduct with a line bundle -/

section DeterminantBiprod

/-- The `R`-linear wedge map `(⋀[R]^n A) ⊗[R] B →ₗ[R] ⋀[R]^(n + 1) C` induced by `j₁ : A → C`
and `j₂ : B → C`. -/
private def wedgeRightLinear (R : Type u) [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (n : ℕ) (j₁ : A →ₗ[R] C) (j₂ : B →ₗ[R] C) :
    (⋀[R]^n A) ⊗[R] B →ₗ[R] ⋀[R]^(n + 1) C :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦
            exteriorPower.wedge R C n 1 (exteriorPower.map n j₁ x)
              ((exteriorPower.oneEquiv R C).symm (j₂ y))
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun r y ↦ by rw [map_smul, map_smul, map_smul]; rfl }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun r x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          map_smul] }

private lemma wedgeRightLinear_ιMulti_tmul {R A B C : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (n : ℕ) (j₁ : A →ₗ[R] C) (j₂ : B →ₗ[R] C)
    (v : Fin n → A) (y : B) :
    wedgeRightLinear R n j₁ j₂ (exteriorPower.ιMulti R n v ⊗ₜ[R] y) =
      exteriorPower.ιMulti R (n + 1) (Fin.append (j₁ ∘ v) (fun _ : Fin 1 ↦ j₂ y)) := by
  rw [wedgeRightLinear, TensorProduct.lift.tmul]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, exteriorPower.map_apply_ιMulti,
    exteriorPower.oneEquiv_symm_apply, exteriorPower.wedge_ιMulti]

/-- For a split short exact sequence `0 → A → C → B → 0` of finite free modules of ranks `n` and
`1`, `wedgeRightLinear` coincides with `shortExactEquivOfBasis` and is therefore bijective. -/
private lemma bijective_wedgeRightLinear_of_split {R A B C : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {n : ℕ}
    {j₁ : A →ₗ[R] C} {j₂ : B →ₗ[R] C} {q : C →ₗ[R] B}
    (hj₁ : Function.Injective j₁) (hex : Function.Exact j₁ q) (hqj₂ : ∀ b, q (j₂ b) = b)
    (b₁ : Module.Basis (Fin n) R A) (b₂ : Module.Basis (Fin 1) R B) :
    Function.Bijective (wedgeRightLinear R n j₁ j₂) := by
  have hq : Function.Surjective q := fun b ↦ ⟨j₂ b, hqj₂ b⟩
  let e : (⋀[R]^n A) ⊗[R] B ≃ₗ[R] ⋀[R]^(n + 1) C :=
    (TensorProduct.congr (LinearEquiv.refl R _) (exteriorPower.oneEquiv R B).symm).trans
      (TauCeti.exteriorPower.shortExactEquivOfBasis hj₁ hex hq b₁ b₂)
  have heq : wedgeRightLinear R n j₁ j₂ = e.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    obtain ⟨a, rfl⟩ := b₁.exists_smul_ιMulti_eq x
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    rw [wedgeRightLinear_ιMulti_tmul]
    change _ = TauCeti.exteriorPower.shortExactEquivOfBasis hj₁ hex hq b₁ b₂
      (exteriorPower.ιMulti R n b₁ ⊗ₜ[R] exteriorPower.ιMulti R 1 (fun _ : Fin 1 ↦ y))
    have hcomp : q ∘ (fun _ : Fin 1 ↦ j₂ y) = fun _ : Fin 1 ↦ y := by
      funext _; exact hqj₂ y
    rw [← hcomp, TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti]
  rw [heq]
  exact e.bijective

/-- `ModuleCat`-level wedge map `(⋀ⁿ A) ⊗ B ⟶ ⋀^(n + 1) C`. -/
private def moduleCatWedgeRight {R : Type u} [CommRing R] (n : ℕ)
    {A B C : ModuleCat.{u} R} (j₁ : A ⟶ C) (j₂ : B ⟶ C) :
    A.exteriorPower n ⊗ B ⟶ C.exteriorPower (n + 1) :=
  ModuleCat.ofHom (wedgeRightLinear R n j₁.hom j₂.hom)

private lemma moduleCatWedgeRight_naturality {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) {A B C : ModuleCat.{u} R} {A' B' C' : ModuleCat.{u} S}
    (j₁ : A ⟶ C) (j₂ : B ⟶ C) (j₁' : A' ⟶ C') (j₂' : B' ⟶ C')
    (fA : A ⟶ (ModuleCat.restrictScalars φ).obj A')
    (fB : B ⟶ (ModuleCat.restrictScalars φ).obj B')
    (fC : C ⟶ (ModuleCat.restrictScalars φ).obj C')
    (fAn : A.exteriorPower n ⟶ (ModuleCat.restrictScalars φ).obj (A'.exteriorPower n))
    (fCn1 : C.exteriorPower (n + 1) ⟶ (ModuleCat.restrictScalars φ).obj (C'.exteriorPower (n + 1)))
    (h₁ : ∀ a, j₁' (fA a) = fC (j₁ a)) (h₂ : ∀ b, j₂' (fB b) = fC (j₂ b))
    (hAn : ∀ v : Fin n → A,
      fAn (ModuleCat.exteriorPower.mk (M := A) v) =
        ModuleCat.exteriorPower.mk (M := A') (fun k ↦ fA (v k)))
    (hCn1 : ∀ w : Fin (n + 1) → C,
      fCn1 (ModuleCat.exteriorPower.mk (M := C) w) =
        ModuleCat.exteriorPower.mk (M := C') (fun i ↦ fC (w i)))
    (x : A.exteriorPower n) (y : B) :
    moduleCatWedgeRight n j₁' j₂' (fAn x ⊗ₜ[S] fB y) =
      fCn1 (moduleCatWedgeRight n j₁ j₂ (x ⊗ₜ[R] y)) := by
  let g₁ : A.exteriorPower n ⟶ (ModuleCat.restrictScalars φ).obj (C'.exteriorPower (n + 1)) :=
    fAn ≫ (ModuleCat.restrictScalars φ).map
      (ModuleCat.ofHom (R := S) (LinearMap.comp (wedgeRightLinear S n j₁'.hom j₂'.hom)
        ((TensorProduct.mk S (A'.exteriorPower n) B').flip (fB y))))
  let g₂ : A.exteriorPower n ⟶ (ModuleCat.restrictScalars φ).obj (C'.exteriorPower (n + 1)) :=
    ModuleCat.ofHom (R := R) (LinearMap.comp (wedgeRightLinear R n j₁.hom j₂.hom)
      ((TensorProduct.mk R (A.exteriorPower n) B).flip y)) ≫ fCn1
  have h : g₁ = g₂ := ModuleCat.exteriorPower.hom_ext (by
    ext v
    let x' : A'.exteriorPower n := fAn (ModuleCat.exteriorPower.mk (M := A) v)
    let v' : Fin n → A' := fun k ↦ fA (v k)
    let y' : B' := fB y
    have hv : x' = exteriorPower.ιMulti S n v' := hAn v
    change wedgeRightLinear S n j₁'.hom j₂'.hom (x' ⊗ₜ[S] y') =
      fCn1 (wedgeRightLinear R n j₁.hom j₂.hom (exteriorPower.ιMulti R n v ⊗ₜ[R] y))
    rw [hv, wedgeRightLinear_ιMulti_tmul, wedgeRightLinear_ιMulti_tmul]
    refine Eq.trans ?_ (hCn1 (Fin.append (j₁.hom ∘ v) (fun _ ↦ j₂.hom y))).symm
    refine congrArg (exteriorPower.ιMulti S (n + 1)) (funext fun i ↦ ?_)
    refine Fin.addCases (fun k ↦ ?_) (fun _ ↦ ?_) i
    · simp only [Fin.append_left, Function.comp_apply]; exact h₁ (v k)
    · simp only [Fin.append_right]; exact h₂ y)
  exact ConcreteCategory.congr_hom h x

private lemma presheafTensor_map_comp_eq {𝒞 : Type*} [Category 𝒞] {R : 𝒞ᵒᵖ ⥤ CommRingCat.{u}}
    {M₁ M₂ N : PresheafOfModulesOfCommRing.{u} R} {U V : 𝒞ᵒᵖ} (f : U ⟶ V)
    (gU : M₁.obj U ⊗ M₂.obj U ⟶ N.obj U) (gV : M₁.obj V ⊗ M₂.obj V ⟶ N.obj V)
    (h : ∀ (x : M₁.obj U) (y : M₂.obj U),
      gV (M₁.map f x ⊗ₜ[R.obj V] M₂.map f y) = N.map f (gU (x ⊗ₜ[R.obj U] y))) :
    (M₁ ⊗ M₂).map f ≫ (ModuleCat.restrictScalars (R.map f).hom).map gV = gU ≫ N.map f :=
  ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ h x y

/-- Sectionwise wedge map `(⋀ⁿ P₁) ⊗ P₂ ⟶ ⋀^(n + 1) P₁₂` on presheaves of modules. -/
private def presheafWedgeRightHom {𝒞 : Type*} [Category 𝒞] {R : 𝒞ᵒᵖ ⥤ CommRingCat.{u}}
    (n : ℕ) {P₁ P₂ P₁₂ : PresheafOfModulesOfCommRing.{u} R}
    (inl : P₁ ⟶ P₁₂) (inr : P₂ ⟶ P₁₂) :
    ((PresheafOfModulesOfCommRing.exteriorPower n).obj P₁) ⊗ P₂ ⟶
      (PresheafOfModulesOfCommRing.exteriorPower (n + 1)).obj P₁₂ :=
  PresheafOfModulesOfCommRing.homMk
    (fun U ↦ moduleCatWedgeRight n (inl.app' U) (inr.app' U))
    (fun {U V} f ↦ presheafTensor_map_comp_eq f _ _ fun x y ↦
      moduleCatWedgeRight_naturality (R.map f).hom n
        (inl.app' U) (inr.app' U) (inl.app' V) (inr.app' V)
        (P₁.map f) (P₂.map f) (P₁₂.map f)
        (((PresheafOfModulesOfCommRing.exteriorPower n).obj P₁).map f)
        (((PresheafOfModulesOfCommRing.exteriorPower (n + 1)).obj P₁₂).map f)
        (fun a ↦ PresheafOfModulesOfCommRing.naturality_apply inl f a)
        (fun b ↦ PresheafOfModulesOfCommRing.naturality_apply inr f b)
        (fun v ↦ PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n P₁ f v)
        (fun w ↦ PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk (n + 1) P₁₂ f w) x y)

/-- Presheaf-level wedge map `(⋀ⁿ M₁) ⊗ M₂ ⟶ ⋀^(n + 1)(M₁ ⊞ M₂)`. -/
private def biprodWedgePresheafHom {X : Scheme.{u}} (n : ℕ) (M₁ M₂ : X.Modules) :
    ((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj M₁.val) ⊗ M₂.val ⟶
      (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) (n + 1)).obj
        (M₁ ⊞ M₂).val :=
  presheafWedgeRightHom n (biprod.inl : M₁ ⟶ M₁ ⊞ M₂).val (biprod.inr : M₂ ⟶ M₁ ⊞ M₂).val

/-- Given a local trivialization of `M` over `W` with `Nat.card σ.I = n`, sections of `M` over
any open `V ≤ W` admit a `Γ(X, V)`-basis indexed by `Fin n`. -/
private def localBasisOfGeneratingSections {X : Scheme.{u}} {M : X.Modules} {W V : X.Opens}
    (hVW : V ≤ W) (σ : (M.over W).GeneratingSections) [IsIso σ.π] [Finite σ.I] {n : ℕ}
    (hcard : Nat.card σ.I = n) :
    Module.Basis (Fin n) Γ(X, V) Γ(M, V) :=
  let U : (Over W)ᵒᵖ := op (Over.mk (homOfLE hVW))
  let hσ : @IsIso (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (X.sheaf.over W)))
      _ _ _ σ.π := ‹IsIso σ.π›
  let e : (σ.I → Γ(X, V)) ≃ₗ[Γ(X, V)] Γ(M, V) :=
    ((TauCeti.SheafOfModules.evaluationFreeIso (R := X.sheaf.over W) σ.I U).symm ≪≫
      (SheafOfModules.evaluation _ U).mapIso
        (@asIso (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (X.sheaf.over W)))
          _ _ _ σ.π hσ)).toLinearEquiv
  ((Pi.basisFun Γ(X, V) σ.I).map e).reindex (Finite.equivFinOfCardEq hcard)

/-- For a fixed-rank bundle `E` of rank `n` and a line bundle `L`, every point of `U` has a
neighborhood `V ≤ U` on which `biprodWedgePresheafHom n E.obj.obj L.obj` is bijective. -/
private lemma exists_nhd_bijective_biprodWedgePresheafHom {X : Scheme.{u}} {n : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X n) (L : InvertibleSheaf X) (U : X.Opens) {x : X}
    (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : V ≤ U), x ∈ V ∧
      Function.Bijective ((biprodWedgePresheafHom n E.obj.obj L.obj).app (op V)) := by
  obtain ⟨W₁, hxW₁, σ, hσ, hfin₁⟩ := E.obj.exists_generatingSections x
  let L_flf : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  obtain ⟨W₂, hxW₂, τ, hτ, hfin₂⟩ := L_flf.exists_generatingSections x
  let V : X.Opens := U ⊓ (W₁ ⊓ W₂)
  have hcard₁ : Nat.card σ.I = n := by
    rw [← E.obj.rank_apply_eq_natCard hxW₁ σ, FiniteLocallyFreeSheaf.FixedRank.rank_apply]
  have hcard₂ : Nat.card τ.I = 1 := by
    rw [← L_flf.rank_apply_eq_natCard hxW₂ τ, InvertibleSheaf.rank_toFiniteLocallyFree_apply]
  let b₁ : Module.Basis (Fin n) Γ(X, V) Γ(E.obj.obj, V) :=
    localBasisOfGeneratingSections (inf_le_right.trans inf_le_left) σ hcard₁
  let b₂ : Module.Basis (Fin 1) Γ(X, V) Γ(L.obj, V) :=
    localBasisOfGeneratingSections (inf_le_right.trans inf_le_right) τ hcard₂
  let j₁ := ((biprod.inl : E.obj.obj ⟶ E.obj.obj ⊞ L.obj).val.app' (op V)).hom
  let j₂ := ((biprod.inr : L.obj ⟶ E.obj.obj ⊞ L.obj).val.app' (op V)).hom
  let p₁ := ((biprod.fst : E.obj.obj ⊞ L.obj ⟶ E.obj.obj).val.app' (op V)).hom
  let q := ((biprod.snd : E.obj.obj ⊞ L.obj ⟶ L.obj).val.app' (op V)).hom
  have hp₁j₁ (a : Γ(E.obj.obj, V)) : p₁ (j₁ a) = a :=
    congrArg (fun φ : E.obj.obj ⟶ E.obj.obj ↦ φ.app V a)
      (biprod.inl_fst (X := E.obj.obj) (Y := L.obj))
  have hqj₁ (a : Γ(E.obj.obj, V)) : q (j₁ a) = 0 :=
    congrArg (fun φ : E.obj.obj ⟶ L.obj ↦ φ.app V a)
      (biprod.inl_snd (X := E.obj.obj) (Y := L.obj))
  have hqj₂ (b : Γ(L.obj, V)) : q (j₂ b) = b :=
    congrArg (fun φ : L.obj ⟶ L.obj ↦ φ.app V b)
      (biprod.inr_snd (X := E.obj.obj) (Y := L.obj))
  have htot (c : Γ(E.obj.obj ⊞ L.obj, V)) : j₁ (p₁ c) + j₂ (q c) = c :=
    congrArg (fun φ : E.obj.obj ⊞ L.obj ⟶ E.obj.obj ⊞ L.obj ↦ φ.app V c)
      (biprod.total (X := E.obj.obj) (Y := L.obj))
  have hj₁ : Function.Injective j₁ := Function.LeftInverse.injective hp₁j₁
  have hex : Function.Exact j₁ q := fun c ↦
    ⟨fun hqc ↦ ⟨p₁ c, by have h := htot c; rwa [hqc, map_zero, add_zero] at h⟩,
      fun ⟨a, ha⟩ ↦ ha ▸ hqj₁ a⟩
  exact ⟨V, inf_le_left, ⟨hx, hxW₁, hxW₂⟩,
    bijective_wedgeRightLinear_of_split hj₁ hex hqj₂ b₁ b₂⟩

/-- **Determinant of a bundle plus a line bundle**: `(det E) ⊗ L ≅ det (E ⊞ L)`. -/
private def determinantBiprodLineRightIso {X : Scheme.{u}} {n : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X n) (L : InvertibleSheaf X) :
    InvertibleSheaf.tensorProduct ((FiniteLocallyFreeSheaf.determinant X n).obj E) L ≅
      (FiniteLocallyFreeSheaf.determinant X (n + 1)).obj
        (FiniteLocallyFreeSheaf.FixedRank.biprod E ((InvertibleSheaf.toFixedRankOne X).obj L)) := by
  let w := biprodWedgePresheafHom n E.obj.obj L.obj
  have hlocInj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map w) :=
    ⟨fun {U} z z' h x hx ↦ by
      obtain ⟨V, hVU, hxV, hbij⟩ := exists_nhd_bijective_biprodWedgePresheafHom E L U.unop hx
      refine ⟨V, homOfLE hVU, hbij.1 ?_, hxV⟩
      exact (PresheafOfModules.naturality_apply w (homOfLE hVU).op z).trans
        ((congrArg (((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) (n + 1)).obj
            (E.obj.obj ⊞ L.obj).val).map (homOfLE hVU).op) h).trans
          (PresheafOfModules.naturality_apply w (homOfLE hVU).op z').symm)⟩
  have hlocSurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map w) :=
    ⟨fun {U} s x hx ↦ by
      obtain ⟨V, hVU, hxV, hbij⟩ := exists_nhd_bijective_biprodWedgePresheafHom E L U hx
      obtain ⟨t, ht⟩ := hbij.2
        (((PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) (n + 1)).obj
          (E.obj.obj ⊞ L.obj).val).map (homOfLE hVU).op s)
      exact ⟨V, homOfLE hVU, ⟨t, ht⟩, hxV⟩⟩
  have hwIso : IsIso ((PresheafOfModules.sheafification (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).map w) := by
    change ((MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj))) w
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
    exact (Opens.grothendieckTopology X).W_of_isLocallyBijective _
  let M₀ : PresheafOfModules X.ringCatSheaf.obj :=
    (PresheafOfModulesOfCommRing.exteriorPower (R := X.presheaf) n).obj E.obj.obj.val
  have hunitIso : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app M₀ ▷
        L.obj.val)) := by
    rw [← MorphismProperty.isomorphisms.iff, ← MorphismProperty.inverseImage_iff (.isomorphisms _),
      ← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
    exact PresheafOfModules.inverseImage_W_toPresheaf_whiskerRight (Opens.grothendieckTopology X)
      (f := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app M₀)
      ((Opens.grothendieckTopology X).W_toSheafify M₀.presheaf) L.obj.val
  let EL : X.Modules := E.obj.obj ⊞ L.obj
  let eBiprod : EL ≅
      (FiniteLocallyFreeSheaf.FixedRank.biprod E
        ((InvertibleSheaf.toFixedRankOne X).obj L)).obj.obj :=
    (biprod.mapIso (Iso.refl _) (eqToIso (by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj])).symm) ≪≫
      (FiniteLocallyFreeSheaf.FixedRank.biprodObjIso E
        ((InvertibleSheaf.toFixedRankOne X).obj L)).symm
  let eSheaf :
      (InvertibleSheaf.tensorProduct ((FiniteLocallyFreeSheaf.determinant X n).obj E) L).obj ≅
        ((FiniteLocallyFreeSheaf.determinant X (n + 1)).obj
          (FiniteLocallyFreeSheaf.FixedRank.biprod E
            ((InvertibleSheaf.toFixedRankOne X).obj L))).obj :=
    eqToIso (InvertibleSheaf.tensorProduct_obj _ _) ≪≫
      TauCeti.SheafOfModules.tensorProductIso X.sheaf _ L.obj ≪≫
      (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
        (whiskerRightIso
          ((SheafOfModules.forget _).mapIso
            (eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E) ≪≫
              SheafOfModules.exteriorPowerIso n E.obj.obj)) L.obj.val) ≪≫
      (@asIso _ _ _ _ _ hunitIso).symm ≪≫
      @asIso _ _ _ _ _ hwIso ≪≫
      (SheafOfModules.exteriorPowerIso (n + 1) EL).symm ≪≫
      (SheafOfModules.exteriorPower X.sheaf (n + 1)).mapIso eBiprod ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj _).symm
  exact ObjectProperty.isoMk (SheafOfModules.isInvertible X) eSheaf

end DeterminantBiprod

/-! ### Section 2: Rank-zero bundles and iterated biproducts -/

section BaseCases

/-- Every finite locally free sheaf of constant rank `0` has a zero underlying `𝒪_X`-module. -/
private lemma isZero_of_fixedRank_zero {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf.FixedRank X 0) :
    IsZero E.obj.obj := by
  have hsub : ∀ W : X.Opens, Subsingleton Γ(E.obj.obj, W) := by
    intro W
    refine ⟨fun s t ↦ eq_of_exists_open_map_eq fun x ↦ ?_⟩
    obtain ⟨U, hxU, σ, hσ, hfin⟩ := E.obj.exists_generatingSections x.1
    have hcard : Nat.card σ.I = 0 := by
      rw [← E.obj.rank_apply_eq_natCard hxU σ, FiniteLocallyFreeSheaf.FixedRank.rank_apply]
    have hempty : IsEmpty σ.I :=
      (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr hfin)
    let V : X.Opens := W ⊓ U
    let U_op : (Over U)ᵒᵖ := op (Over.mk (homOfLE (inf_le_right : V ≤ U)))
    have hzero : IsZero
        (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (X.sheaf.over U)) σ.I) :=
      TauCeti.SheafOfModules.isZero_free σ.I
    have hsubF : Subsingleton
        ((SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (X.sheaf.over U))
          σ.I).val.obj U_op) :=
      ⟨fun a b ↦
        have hid := hzero.eq_of_src (𝟙 _) 0
        (congrArg (fun φ ↦ φ.val.app U_op a) hid).trans
          (congrArg (fun φ ↦ φ.val.app U_op b) hid).symm⟩
    let e := ((SheafOfModules.evaluation _ U_op).mapIso (asIso σ.π)).toLinearEquiv
    have hsubV : Subsingleton Γ(E.obj.obj, V) := ⟨fun a b ↦ e.symm.injective (hsubF.elim _ _)⟩
    exact ⟨V, inf_le_left, ⟨x.2, hxU⟩, Subsingleton.elim _ _⟩
  rw [IsZero.iff_id_eq_zero]
  exact Scheme.Modules.hom_ext _ _ fun W ↦ by ext s; exact (hsub W).elim _ _

/-- Determinant degree identity in rank `0` (unconditionally on any scheme over `K`). -/
private lemma vectorBundleDegree_eq_eulerDegree_determinant_zero (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (E : FiniteLocallyFreeSheaf.FixedRank X 0) :
    E.vectorBundleDegree K = ((FiniteLocallyFreeSheaf.determinant X 0).obj E).eulerDegree K := by
  let e : E.obj.obj ≅ (FiniteLocallyFreeSheaf.FixedRank.free X 0).obj.obj :=
    (isZero_of_fixedRank_zero E).iso (isZero_fixedRank_free_zero X)
  have hLHS : E.vectorBundleDegree K = 0 := by
    rw [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def,
      Scheme.Modules.eulerCharBelow_congr K e 2,
      ← FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def,
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_free]
  have hRHS : ((FiniteLocallyFreeSheaf.determinant X 0).obj E).eulerDegree K = 0 := by
    rw [InvertibleSheaf.eulerDegree_congr K
        ((SheafOfModules.isInvertible X).ι.mapIso
          ((FiniteLocallyFreeSheaf.determinantZeroIso X).app E))]
    exact InvertibleSheaf.eulerDegree_trivial K
  exact hLHS.trans hRHS.symm

/-- Determinant degree identity for every iterated biproduct `iterBiprod r L` on a regular proper
integral curve. -/
private lemma vectorBundleDegree_iterBiprod_eq_eulerDegree_determinant (K : Type u) [Field K]
    {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (r : ℕ) (L : InvertibleSheaf C) :
    (iterBiprod r L).vectorBundleDegree K =
      ((FiniteLocallyFreeSheaf.determinant C r).obj (iterBiprod r L)).eulerDegree K := by
  have _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := K)
  have _ : (InvertibleSheaf.trivial C).obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)).2.2
  have _ : (InvertibleSheaf.trivial C).obj.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (InvertibleSheaf.trivial C).obj
  have _ : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K _ 1
  induction r with
  | zero => exact vectorBundleDegree_eq_eulerDegree_determinant_zero K (iterBiprod 0 L)
  | succ n ih =>
    have _ (k : ℕ) : FiniteDimensional K (Scheme.Modules.Cohomology (iterBiprod n L).obj.obj k) :=
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K _ k
    have _ (k : ℕ) : FiniteDimensional K
        (Scheme.Modules.Cohomology ((InvertibleSheaf.toFixedRankOne C).obj L).obj.obj k) :=
      Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K _ k
    rw [iterBiprod_succ,
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_biprod K (iterBiprod n L)
        ((InvertibleSheaf.toFixedRankOne C).obj L),
      ih, FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj]
    have hmul :
        ((FiniteLocallyFreeSheaf.determinant C n).obj (iterBiprod n L)).eulerDegree K +
            L.eulerDegree K =
          (InvertibleSheaf.tensorProduct
            ((FiniteLocallyFreeSheaf.determinant C n).obj (iterBiprod n L)) L).eulerDegree K := by
      rw [← LineBundleClass.eulerDegree_mk K, ← LineBundleClass.eulerDegree_mk K,
        ← LineBundleClass.eulerDegree_mul K hdim, ← LineBundleClass.mk_tensorProduct,
        LineBundleClass.eulerDegree_mk]
    rw [hmul]
    exact InvertibleSheaf.eulerDegree_congr K
      ((SheafOfModules.isInvertible C).ι.mapIso
        (determinantBiprodLineRightIso (iterBiprod n L) L))

end BaseCases

/-! ### Section 3: Torsion sheaves on a curve and sum of stalk dimensions -/

section TorsionSheaves

variable (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]

/-- If a sheaf of `𝒪_C`-modules `T` has subsingleton stalks at all points of an open `W`, then
`Γ(T, W)` is subsingleton. -/
private lemma subsingleton_sections_of_forall_stalk_subsingleton (T : C.Modules) (W : C.Opens)
    (hW : ∀ y ∈ W, Subsingleton (T.presheaf.stalk y)) :
    Subsingleton Γ(T, W) := by
  refine ⟨fun s t ↦ eq_of_exists_open_map_eq fun x ↦ ?_⟩
  have hgerm : T.presheaf.germ W x.1 x.2 s = T.presheaf.germ W x.1 x.2 t :=
    (hW x.1 x.2).elim _ _
  obtain ⟨V, hxV, i₁, i₂, heq⟩ := T.presheaf.germ_eq x.1 x.2 x.2 s t hgerm
  have hVW : V ≤ W := leOfHom i₁
  rw [Subsingleton.elim i₁ (homOfLE hVW), Subsingleton.elim i₂ (homOfLE hVW)] at heq
  exact ⟨V, hVW, hxV, heq⟩

/-- For a sheaf `T` whose stalks vanish outside a finite set `S` of closed points, taking germs
identifies `Γ(T, ⊤)` with `∀ x : S, T_x` as a `K`-vector space. -/
private def globalSectionsEquivPiStalks (T : C.Modules) (S : Finset C)
    (hcl : ∀ x ∈ S, IsClosed ({x} : Set C))
    (hvan : ∀ y : C, y ∉ S → Subsingleton (T.presheaf.stalk y)) :
    Γ(T, ⊤) ≃ₗ[K] (∀ x : S, T.presheaf.stalk x.1) := by
  let _ : ∀ x : S, Module K (T.presheaf.stalk x.1) := fun x ↦ T.stalkBaseModule x.1 K
  let f : Γ(T, ⊤) →ₗ[K] (∀ x : S, T.presheaf.stalk x.1) :=
    { toFun := fun s x ↦ T.presheaf.germ ⊤ x.1 (Opens.mem_top x.1) s
      map_add' := fun s t ↦ by
        ext x
        exact map_add (T.presheaf.germ ⊤ x.1 (Opens.mem_top x.1)).hom s t
      map_smul' := fun r s ↦ by
        ext x
        simp only [Pi.smul_apply, RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
          Scheme.Modules.base_smul_stalk_def]
        rw [T.germ_smul x.1 ⊤ (Opens.mem_top x.1), Scheme.baseRingToStalk_apply] }
  classical
  have hfin_closed (A : Finset C) (hA : ∀ x ∈ A, IsClosed ({x} : Set C)) :
      IsClosed (A : Set C) := by
    rw [show (A : Set C) = ⋃ x ∈ A, ({x} : Set C) by ext z; simp]
    exact Set.Finite.isClosed_biUnion A.finite_toSet hA
  let U₀ : C.Opens := ⟨(S : Set C)ᶜ, (hfin_closed S hcl).isOpen_compl⟩
  have hsub_le_U₀ (W : C.Opens) (hW : W ≤ U₀) : Subsingleton Γ(T, W) :=
    subsingleton_sections_of_forall_stalk_subsingleton T W fun y hy ↦ hvan y (hW hy)
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun s hs ↦
    eq_of_exists_open_map_eq fun y ↦ by
      have hgerm : T.presheaf.germ ⊤ y.1 (Opens.mem_top y.1) s =
          T.presheaf.germ ⊤ y.1 (Opens.mem_top y.1) 0 :=
        if hy : y.1 ∈ S then (congrFun hs ⟨y.1, hy⟩).trans (map_zero _).symm
        else (hvan y.1 hy).elim _ _
      obtain ⟨V, hyV, i₁, i₂, heq⟩ :=
        T.presheaf.germ_eq y.1 (Opens.mem_top y.1) (Opens.mem_top y.1) s 0 hgerm
      rw [Subsingleton.elim i₁ (homOfLE le_top), Subsingleton.elim i₂ (homOfLE le_top)] at heq
      exact ⟨V, le_top, hyV, heq⟩
  have hf_surj : Function.Surjective f := by
    intro g
    have hex_germ (x : S) := T.presheaf.exists_germ_eq (g x)
    let W_x (x : S) : C.Opens :=
      (hex_germ x).choose ⊓
        ⟨((S.erase x.1 : Finset C) : Set C)ᶜ,
          (hfin_closed (S.erase x.1) fun z hz ↦ hcl z (Finset.mem_of_mem_erase hz)).isOpen_compl⟩
    have hxW (x : S) : x.1 ∈ W_x x := ⟨(hex_germ x).choose_spec.choose, by simp⟩
    let s_x (x : S) : Γ(T, W_x x) :=
      T.presheaf.map (homOfLE inf_le_left).op (hex_germ x).choose_spec.choose_spec.choose
    let Ufam : Option S → C.Opens | none => U₀ | some x => W_x x
    let sf : ∀ i : Option S, Γ(T, Ufam i) | none => 0 | some x => s_x x
    have hcov : (⊤ : C.Opens) ≤ ⨆ i : Option S, Ufam i := fun y _ ↦
      Opens.mem_iSup.mpr (if hy : y ∈ S then ⟨some ⟨y, hy⟩, hxW ⟨y, hy⟩⟩ else ⟨none, hy⟩)
    have hcompat (i j : Option S) :
        T.presheaf.map (homOfLE inf_le_left : Ufam i ⊓ Ufam j ⟶ Ufam i).op (sf i) =
          T.presheaf.map (homOfLE inf_le_right : Ufam i ⊓ Ufam j ⟶ Ufam j).op (sf j) := by
      by_cases hij : i = j
      · subst hij; rfl
      · refine (hsub_le_U₀ _ fun y hy ↦ ?_).elim _ _
        cases i with
        | none => exact hy.1
        | some x₁ =>
          cases j with
          | none => exact hy.2
          | some x₂ =>
            intro hyS
            by_cases hy1 : y = x₁.1
            · subst hy1
              exact hy.2.2 (Finset.mem_erase.mpr
                ⟨fun h ↦ hij (congrArg some (Subtype.ext h)), x₁.2⟩)
            · exact hy.1.2 (Finset.mem_erase.mpr ⟨hy1, hyS⟩)
    obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing'
      (⟨T.presheaf, T.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat C)
      Ufam ⊤ (fun _ ↦ homOfLE le_top) hcov sf hcompat
    refine ⟨s, funext fun x ↦ ?_⟩
    change T.presheaf.germ ⊤ x.1 (Opens.mem_top x.1) s = g x
    have h1 := congrArg (T.presheaf.germ (W_x x) x.1 (hxW x)) (hs (some x))
    rw [T.presheaf.germ_res_apply] at h1; rw [h1]
    change T.presheaf.germ (W_x x) x.1 (hxW x) (T.presheaf.map (homOfLE inf_le_left).op _) = g x
    rw [T.presheaf.germ_res_apply]; exact (hex_germ x).choose_spec.choose_spec.choose_spec
  exact LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- A quasi-coherent module of finite type on a regular proper integral curve whose stalk at the
generic point is subsingleton has finite closed support `S`, vanishing `H¹`, and Euler
characteristic equal to the sum of the `K`-dimensions of its stalks over `S`. -/
private lemma exists_finset_closed_eulerCharBelow_eq_sum_finrank_stalk [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (T : C.Modules) [T.IsQuasicoherent] [T.IsFiniteType]
    (hη : Subsingleton (T.presheaf.stalk (genericPoint C))) :
    ∃ S : Finset C,
      (∀ x ∈ S, IsClosed ({x} : Set C) ∧ x ≠ genericPoint C) ∧
      (∀ y : C, y ∉ S → Subsingleton (T.presheaf.stalk y)) ∧
      (∀ x ∈ S,
        let _ : Module K (T.presheaf.stalk x) := T.stalkBaseModule x K
        FiniteDimensional K (T.presheaf.stalk x)) ∧
      Scheme.Modules.eulerCharBelow K C T 2 =
        ∑ x ∈ S,
          let _ : Module K (T.presheaf.stalk x) := T.stalkBaseModule x K
          (finrank K (T.presheaf.stalk x) : ℤ) := by
  have _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have hT_fin : ∀ U : C.affineOpens, Module.Finite Γ(C, U) Γ(T, U) :=
    fun U ↦ (Scheme.Modules.isFiniteType_iff_finite_sections T).mp inferInstance U.1 U.2
  let I := T.annihilator hT_fin
  have hη_notMem : genericPoint C ∉ (I.support : Set C) := by
    rw [SetLike.mem_coe, T.mem_support_annihilator_iff_nontrivial_stalk hT_fin]
    exact not_nontrivial_iff_subsingleton.mpr hη
  have hdim_le : topologicalKrullDim C ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
  have hcl_pt : ∀ z ∈ (I.support : Set C), IsClosed ({z} : Set C) := fun z hz ↦
    isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      (Scheme.IsCurveOver.coheight_le_one (k := K))
      ((Scheme.coheight_eq_one_iff_ne_genericPoint hdim_le).mpr fun heq ↦ hη_notMem (heq ▸ hz))
  obtain ⟨ℱ, hℱf, hℱc, hℱi, hℱ_eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible I.support.isClosed
  have hsupp_fin : (I.support : Set C).Finite := by
    rw [hℱ_eq, Set.sUnion_eq_biUnion]
    refine hℱf.biUnion fun Z hZ ↦ ?_
    obtain ⟨g, hg⟩ : ∃ g, IsGenericPoint g Z :=
      ⟨_, (hℱc Z hZ).closure_eq ▸ (hℱi Z hZ).isGenericPoint_genericPoint_closure⟩
    have hg_mem : g ∈ (I.support : Set C) := hℱ_eq ▸ Set.subset_sUnion_of_mem hZ hg.mem
    rw [show Z = {g} by rw [← hg.def, (hcl_pt g hg_mem).closure_eq]]; exact Set.finite_singleton g
  have hfin_sub : IsFinite (I.subschemeι ≫ C ↘ Spec (.of K)) := by
    have _ : Finite (I.support : Set C) := hsupp_fin.to_subtype
    have _ : Finite I.subscheme := Finite.of_injective
      (fun z : I.subscheme ↦
        (⟨I.subschemeι z, I.range_subschemeι ▸ ⟨z, rfl⟩⟩ : (I.support : Set C)))
      fun _ _ h ↦ I.subschemeι.isClosedEmbedding.injective (congrArg Subtype.val h)
    have _ : T1Space I.subscheme := ⟨fun z ↦ by
      have hz_mem : I.subschemeι z ∈ (I.support : Set C) := I.range_subschemeι ▸ ⟨z, rfl⟩
      rw [show ({z} : Set I.subscheme) = I.subschemeι ⁻¹' {I.subschemeι z} by
        ext w; simp [I.subschemeι.isClosedEmbedding.injective.eq_iff]]
      exact (hcl_pt _ hz_mem).preimage I.subschemeι.continuous⟩
    have _ : DiscreteTopology I.subscheme := Finite.instDiscreteTopology
    exact (_root_.AlgebraicGeometry.IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr
      ⟨inferInstance, locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
        IsDiscrete.univ.mono (Set.subset_univ _)⟩
  have hker : I.subschemeι.ker ≤ I := (Scheme.IdealSheafData.ker_subschemeι I).le
  have _ : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app T) :=
    Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator I.subschemeι T fun U ↦
      (Scheme.IdealSheafData.le_def.mp hker U).trans_eq (T.annihilator_ideal hT_fin U)
  let G : I.subscheme.Modules := (Scheme.Modules.pullback I.subschemeι).obj T
  let eT : T ≅ (Scheme.Modules.pushforward I.subschemeι).obj G :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app T)
  have _ : IsFinite (I.subscheme ↘ Spec (.of K)) :=
    inferInstanceAs (IsFinite (I.subschemeι ≫ C ↘ Spec (.of K)))
  have _ : Subsingleton (Scheme.Modules.Cohomology G 1) :=
    Scheme.Modules.subsingleton_cohomology_succ_of_isAffineHom (I.subscheme ↘ Spec (.of K)) G 0
  have _ : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward I.subschemeι).obj G) 1) :=
    (cohomologyPushforwardIso I.subschemeι G 1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  have hH1 : finrank K (Scheme.Modules.Cohomology T 1) = 0 := by
    rw [Scheme.Modules.finrank_cohomology_congr K eT 1]; exact Module.finrank_zero_of_subsingleton
  let S : Finset C := hsupp_fin.toFinset
  have hmemS (z : C) : z ∈ S ↔ z ∈ (I.support : Set C) := Set.Finite.mem_toFinset hsupp_fin
  have hS_cl : ∀ x ∈ S, IsClosed ({x} : Set C) ∧ x ≠ genericPoint C := fun x hx ↦
    ⟨hcl_pt x ((hmemS x).mp hx), fun heq ↦ hη_notMem (heq ▸ (hmemS x).mp hx)⟩
  have hS_van : ∀ y : C, y ∉ S → Subsingleton (T.presheaf.stalk y) := fun y hy ↦ by
    have hy' : y ∉ (I.support : Set C) := fun h ↦ hy ((hmemS y).mpr h)
    rw [SetLike.mem_coe, T.mem_support_annihilator_iff_nontrivial_stalk hT_fin] at hy'
    exact not_nontrivial_iff_subsingleton.mp hy'
  let _ : ∀ x : S, Module K (T.presheaf.stalk x.1) := fun x ↦ T.stalkBaseModule x.1 K
  let eΓ : Scheme.Modules.Cohomology T 0 ≃ₗ[K] (∀ x : S, T.presheaf.stalk x.1) :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C T).trans
      (globalSectionsEquivPiStalks K T S (fun x hx ↦ (hS_cl x hx).1) hS_van)
  have _ : FiniteDimensional K (Scheme.Modules.Cohomology T 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver K T 0
  have _ : FiniteDimensional K (∀ x : S, T.presheaf.stalk x.1) := Module.Finite.equiv eΓ
  have hfd_pt : ∀ x : S, FiniteDimensional K (T.presheaf.stalk x.1) := fun x ↦
    Module.Finite.of_surjective (LinearMap.proj x : (∀ z : S, T.presheaf.stalk z.1) →ₗ[K] _)
      (Function.surjective_eval x)
  have hH0 : finrank K (Scheme.Modules.Cohomology T 0) =
      ∑ x ∈ S, finrank K (T.presheaf.stalk x) := by
    rw [eΓ.finrank_eq, Module.finrank_pi_fintype (R := K)]
    exact Finset.sum_attach S fun x ↦
      let _ : Module K (T.presheaf.stalk x) := T.stalkBaseModule x K; finrank K (T.presheaf.stalk x)
  refine ⟨S, hS_cl, hS_van, fun x hx ↦ hfd_pt ⟨x, hx⟩, ?_⟩
  rw [Scheme.Modules.eulerCharBelow_two, hH1, Nat.cast_zero, sub_zero, hH0, Nat.cast_sum]

/-- Given a finite set `S` of closed points outside which `T` has subsingleton stalks, and
`eulerCharBelow K C T 2` expressed over some smaller/other support, the sum over any superset
`S' ⊇ S` gives the same Euler characteristic. -/
private lemma sum_finrank_stalk_subset {T : C.Modules} {S S' : Finset C} (hsub : S ⊆ S')
    (hvan : ∀ y : C, y ∉ S → Subsingleton (T.presheaf.stalk y)) :
    (∑ x ∈ S,
        let _ : Module K (T.presheaf.stalk x) := T.stalkBaseModule x K
        (finrank K (T.presheaf.stalk x) : ℤ)) =
      ∑ x ∈ S',
        let _ : Module K (T.presheaf.stalk x) := T.stalkBaseModule x K
        (finrank K (T.presheaf.stalk x) : ℤ) := by
  refine Finset.sum_subset hsub fun x _ hxS ↦ ?_
  have _ : Subsingleton (T.presheaf.stalk x) := hvan x hxS
  let _ : Module K (T.presheaf.stalk x) := T.stalkBaseModule x K
  simp [Module.finrank_zero_of_subsingleton]

end TorsionSheaves

/-! ### Section 4: Local matrix presentation, `Mono (det φ)`, and stalk length comparison -/

section LocalComparison

/-- Elementary localization of a square matrix presentation: if `R → A` is a localization at
`S : Submonoid R`, `γ : M →ₗ[R] T` is an `S`-localization of `M` into an `A`-module `T`, and
`g : (Fin r → R) →ₗ[R] M` is surjective with `ker g = range A_mat.mulVecLin`, then
`((Fin r → A) ⧸ range (A_mat.map (algebraMap R A)).mulVecLin) ≃ₗ[A] T`. -/
private def localizedCokernelEquivOfMatrix {R A M T : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (S : Submonoid R) [IsLocalization S A]
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [Module A T]
    [IsScalarTower R A T] (γ : M →ₗ[R] T) (hγ : IsLocalizedModule S γ)
    {r : ℕ} (A_mat : Matrix (Fin r) (Fin r) R) (g : (Fin r → R) →ₗ[R] M)
    (hg_surj : Function.Surjective g) (hg_ker : LinearMap.ker g = LinearMap.range A_mat.mulVecLin) :
    ((Fin r → A) ⧸ LinearMap.range (A_mat.map (algebraMap R A)).mulVecLin) ≃ₗ[A] T := by
  classical
  let p : (Fin r → A) →ₗ[A] T :=
    { toFun := fun v ↦ ∑ i : Fin r, v i • γ (g (Pi.single i 1))
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hpi_decomp (u : Fin r → R) : u = ∑ i : Fin r, u i • Pi.single i (1 : R) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hp_algebraMap (u : Fin r → R) : p (algebraMap R A ∘ u) = γ (g u) := by
    change (∑ i : Fin r, algebraMap R A (u i) • γ (g (Pi.single i 1))) = γ (g u)
    conv_rhs => rw [hpi_decomp u]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, algebraMap_smul]
  have hp_surj : Function.Surjective p := by
    intro t
    obtain ⟨⟨m, s⟩, hms⟩ := hγ.surj t
    obtain ⟨u, rfl⟩ := hg_surj m
    let u_s : Aˣ := (IsLocalization.map_units A s).unit
    refine ⟨fun i ↦ ((u_s⁻¹ : Aˣ) : A) * algebraMap R A (u i), ?_⟩
    have hv_eq : (fun i ↦ ((u_s⁻¹ : Aˣ) : A) * algebraMap R A (u i)) =
        ((u_s⁻¹ : Aˣ) : A) • (algebraMap R A ∘ u) := rfl
    rw [hv_eq, map_smul, hp_algebraMap, ← hms, Submonoid.smul_def, ← algebraMap_smul A (s : R) t,
      smul_smul, show ((u_s⁻¹ : Aˣ) : A) * algebraMap R A s = 1 from Units.inv_mul u_s, one_smul]
  have hp_ker : LinearMap.ker p = LinearMap.range (A_mat.map (algebraMap R A)).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      let q (i : Fin r) := (IsLocalization.surj S (v i)).choose
      have hspec (i : Fin r) : v i * algebraMap R A (q i).2 = algebraMap R A (q i).1 :=
        (IsLocalization.surj S (v i)).choose_spec
      let d : S := ∏ i : Fin r, (q i).2
      let u : Fin r → R := fun i ↦ (q i).1 * ∏ j ∈ Finset.univ.erase i, ((q j).2 : R)
      have hdu (i : Fin r) : algebraMap R A d * v i = algebraMap R A (u i) := by
        have hd_split : (d : R) = ((q i).2 : R) * ∏ j ∈ Finset.univ.erase i, ((q j).2 : R) := by
          change S.subtype d = _
          rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun j ↦ S.subtype (q j).2)
            (Finset.mem_univ i)]; rfl
        rw [hd_split, map_mul, map_mul]
        calc _ = (v i * algebraMap R A (q i).2) *
              algebraMap R A (∏ j ∈ Finset.univ.erase i, ((q j).2 : R)) := by ring
          _ = _ := by rw [hspec i]
      have hγgu : γ (g u) = γ 0 := by
        rw [map_zero, ← hp_algebraMap,
          show algebraMap R A ∘ u = algebraMap R A d • v from funext fun i ↦ (hdu i).symm,
          map_smul, hv, smul_zero]
      obtain ⟨c, hc⟩ := hγ.exists_of_eq hγgu
      rw [smul_zero, Submonoid.smul_def, ← map_smul] at hc
      obtain ⟨y, hy⟩ : (c : R) • u ∈ LinearMap.range A_mat.mulVecLin := by
        rw [← hg_ker, LinearMap.mem_ker]; exact hc
      let u_cd : Aˣ := (IsLocalization.map_units A (c * d)).unit
      refine ⟨fun j ↦ ((u_cd⁻¹ : Aˣ) : A) * algebraMap R A (y j), funext fun i ↦ ?_⟩
      change ∑ j : Fin r,
          algebraMap R A (A_mat i j) * (((u_cd⁻¹ : Aˣ) : A) * algebraMap R A (y j)) = v i
      have hsum : ∑ j : Fin r,
            algebraMap R A (A_mat i j) * (((u_cd⁻¹ : Aˣ) : A) * algebraMap R A (y j)) =
          ((u_cd⁻¹ : Aˣ) : A) * algebraMap R A (A_mat.mulVec y i) := by
        rw [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      have hmul : ((u_cd⁻¹ : Aˣ) : A) * (algebraMap R A c * algebraMap R A d) = 1 := by
        rw [← map_mul]; exact Units.inv_mul u_cd
      rw [hsum, show A_mat.mulVec y i = (c : R) * u i from congrFun hy i, map_mul, ← hdu i,
        ← mul_assoc (algebraMap R A c), ← mul_assoc, hmul, one_mul]
    · rintro ⟨w, rfl⟩
      change ∑ i : Fin r,
        (∑ j : Fin r, algebraMap R A (A_mat i j) * w j) • γ (g (Pi.single i 1)) = 0
      have hstep :
          (∑ i : Fin r,
              (∑ j : Fin r, algebraMap R A (A_mat i j) * w j) • γ (g (Pi.single i 1))) =
            ∑ j : Fin r, w j •
              (∑ i : Fin r, algebraMap R A (A_mat i j) • γ (g (Pi.single i 1))) := by
        simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul]
      rw [hstep]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hvec : A_mat.mulVecLin (Pi.single j 1) =
          ∑ i : Fin r, A_mat i j • Pi.single i (1 : R) := by
        funext k; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      have hcol : (∑ i : Fin r, algebraMap R A (A_mat i j) • γ (g (Pi.single i 1))) =
          γ (g (A_mat.mulVecLin (Pi.single j 1))) := by
        rw [hvec, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, algebraMap_smul]
      have hgj : g (A_mat.mulVecLin (Pi.single j 1)) = 0 :=
        (LinearMap.mem_ker.mp <| hg_ker.symm ▸ LinearMap.mem_range_self _ _)
      rw [hcol, hgj, map_zero, smul_zero]
  exact (Submodule.quotEquivOfEq _ _ hp_ker.symm).trans (p.quotKerEquivOfSurjective hp_surj)

/-- Over an integral domain `R`, an injective square matrix `A : Matrix (Fin r) (Fin r) R` has
nonzero determinant. -/
private lemma det_ne_zero_of_injective_mulVecLin {R : Type u} [CommRing R] [IsDomain R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (hinj : Function.Injective A.mulVecLin) :
    A.det ≠ 0 := by
  classical
  intro hdet
  let K₀ := FractionRing R
  let AK : Matrix (Fin r) (Fin r) K₀ := A.map (algebraMap R K₀)
  have hdetK : AK.det = 0 := by
    change ((algebraMap R K₀).mapMatrix A).det = 0; rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (Finset.univ.image v)
  let w : Fin r → R := fun i ↦ (hc (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))).choose
  have hw (i : Fin r) : algebraMap R K₀ (w i) = (c : R) • v i :=
    (hc (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))).choose_spec
  have hAw : A.mulVecLin w = 0 := funext fun i ↦ IsFractionRing.injective R K₀ <| by
    rw [Pi.zero_apply, map_zero]
    have h1 : algebraMap R K₀ (A.mulVec w i) = (c : R) • (AK.mulVec v i) := by
      rw [Matrix.mulVec, dotProduct, map_sum, Matrix.mulVec, dotProduct, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hw j, Algebra.smul_def, Algebra.smul_def]
      change algebraMap R K₀ (A i j) * (algebraMap R K₀ c * v j) =
        algebraMap R K₀ c * (algebraMap R K₀ (A i j) * v j)
      ring
    rw [Matrix.mulVecLin_apply, h1, congrFun hAv i, Pi.zero_apply, smul_zero]
  have hw0 : w = 0 := hinj (hAw.trans (map_zero A.mulVecLin).symm)
  apply hv_ne; funext i
  have hc_ne : algebraMap R K₀ (c : R) ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero c.2 (IsFractionRing.injective R K₀ (h0.trans (map_zero _).symm))
  have hcv : algebraMap R K₀ (c : R) * v i = 0 := by
    rw [← Algebra.smul_def, ← hw i, hw0, Pi.zero_apply, map_zero]
  exact (mul_eq_zero.mp hcv).resolve_left hc_ne

/-- Pulls injectivity of a linear map across equivalences with `Fin r → R` onto its matrix. -/
private lemma injective_mulVecLin_of_injective {R : Type u} [CommRing R] {r : ℕ}
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {f : M₁ → M₂} (e₁ : M₁ ≃ₗ[R] (Fin r → R)) (e₂ : M₂ ≃ₗ[R] (Fin r → R))
    (A : Matrix (Fin r) (Fin r) R) (hf : Function.Injective f)
    (hA : ∀ s, e₂ (f s) = A.mulVecLin (e₁ s)) :
    Function.Injective A.mulVecLin := fun _ _ hv ↦
  e₁.symm.injective <| hf <| e₂.injective <| by
    rw [hA, hA, e₁.apply_symm_apply, e₁.apply_symm_apply, hv]

/-- Computes the kernel of `π ∘ e₂⁻¹` when `ker π = range f` and `f` has matrix `A`. -/
private lemma ker_comp_symm_eq_range_mulVecLin {R : Type u} [CommRing R] {r : ℕ}
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (π : M₂ →ₗ[R] M₃)
    (e₁ : M₁ ≃ₗ[R] (Fin r → R)) (e₂ : M₂ ≃ₗ[R] (Fin r → R))
    (A : Matrix (Fin r) (Fin r) R) (hker : LinearMap.ker π = LinearMap.range f)
    (hA : ∀ s, e₂ (f s) = A.mulVecLin (e₁ s)) :
    LinearMap.ker (π.comp e₂.symm.toLinearMap) = LinearMap.range A.mulVecLin := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  change π (e₂.symm v) = 0 ↔ _
  rw [show π (e₂.symm v) = 0 ↔ e₂.symm v ∈ LinearMap.range f by rw [← hker, LinearMap.mem_ker],
    LinearMap.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨e₁ a, by rw [← hA a, ha, e₂.apply_symm_apply]⟩, fun ⟨w, hw⟩ ↦
    ⟨e₁.symm w, e₂.injective (by rw [hA, e₁.apply_symm_apply, e₂.apply_symm_apply, hw])⟩⟩

private lemma iso_conj_four {𝒞 : Type*} [Category 𝒞] {A B C₁ C₂ D₁ D₂ E₁ E₂ : 𝒞}
    (a : B ≅ A) (b₁ : B ≅ C₁) (b₂ : B ≅ C₂) (c₁ : D₁ ≅ C₁) (c₂ : D₂ ≅ C₂)
    (d₁ : D₁ ≅ E₁) (d₂ : D₂ ≅ E₂) {f : E₁ ⟶ E₂} {g : D₁ ⟶ D₂} {h : C₁ ⟶ C₂} {k : B ⟶ B}
    (hf : f = d₁.inv ≫ g ≫ d₂.hom) (hg : g ≫ c₂.hom = c₁.hom ≫ h)
    (hk : b₁.hom ≫ h ≫ b₂.inv = k) :
    (a.symm ≪≫ b₁ ≪≫ c₁.symm ≪≫ d₁).hom ≫ f ≫
      (a.symm ≪≫ b₂ ≪≫ c₂.symm ≪≫ d₂).inv = a.inv ≫ k ≫ a.hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, hf,
    Iso.hom_inv_id_assoc]
  rw [reassoc_of% hg, Iso.inv_hom_id_assoc, ← hk]; simp only [Category.assoc]

private lemma iso_conj_three_functor {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (S : 𝒞 ⥤ 𝒟)
    {P Q : 𝒞} {X Y : 𝒟} (a : X ≅ Y) (e₁ : X ≅ S.obj P) (p : P ≅ Q) (e₃ : S.obj Q ≅ Y)
    (ha : a.hom = e₁.hom ≫ S.map p.hom ≫ e₃.hom)
    {m : P ⟶ P} {f : X ⟶ X} {g : Y ⟶ Y} {gpre : Q ⟶ Q}
    (hf : f = e₁.hom ≫ S.map m ≫ e₁.inv) (hgpre : gpre = p.inv ≫ m ≫ p.hom)
    (hnat : S.map gpre ≫ e₃.hom = e₃.hom ≫ g) :
    a.inv ≫ f ≫ a.hom = g := by
  rw [Iso.inv_comp_eq, ha, hf]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hnat, hgpre, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]

private def detOverFreeIso {C : Scheme.{u}} {r : ℕ} (F : FiniteLocallyFreeSheaf.FixedRank C r)
    (U : C.Opens) {I : Type u} [LinearOrder I] [Finite I]
    (iF : SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) I ≅ F.obj.obj.over U) :
    SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) (Set.powersetCard I r) ≅
        ((FiniteLocallyFreeSheaf.determinant C r).obj F).obj.over U :=
  (SheafOfModules.exteriorPowerFreeIso (R := C.sheaf.over U) I r).symm ≪≫
    (SheafOfModules.exteriorPower (C.sheaf.over U) r).mapIso iF ≪≫
    (SheafOfModules.overExteriorPowerIso (R := C.sheaf) r F.obj.obj U).symm ≪≫
    (SheafOfModules.overFunctor C.ringCatSheaf U).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj F).symm)

private lemma determinant_over_conj_eq {C : Scheme.{u}} {r : ℕ}
    {F E : FiniteLocallyFreeSheaf.FixedRank C r} (φ : F.obj.obj ⟶ E.obj.obj)
    (U : C.Opens) {I : Type u} [LinearOrder I] [Finite I]
    (iF : SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) I ≅ F.obj.obj.over U)
    (iE : SheafOfModules.free
      (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) I ≅ E.obj.obj.over U) :
    let ψ : SheafOfModules.free
        (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) I ⟶
        SheafOfModules.free
          (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) I :=
      iF.hom ≫ φ.over U ≫ iE.inv
    let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
      (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
    (detOverFreeIso F U iF).hom ≫ detφ.over U ≫ (detOverFreeIso E U iE).inv =
      ⟨(SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).inv ≫
        (PresheafOfModulesOfCommRing.exteriorPower (R := (C.sheaf.over U).obj) r).map ψ.val ≫
        (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).hom⟩ := by
  let R_U := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)
  let ψ : SheafOfModules.free (R := R_U) I ⟶ SheafOfModules.free (R := R_U) I :=
    iF.hom ≫ φ.over U ≫ iE.inv
  let φ_fix : F ⟶ E := ObjectProperty.homMk (ObjectProperty.homMk φ)
  let detF : SheafOfModules C.ringCatSheaf := ((FiniteLocallyFreeSheaf.determinant C r).obj F).obj
  let detE : SheafOfModules C.ringCatSheaf := ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj
  let detφ : detF ⟶ detE := ((FiniteLocallyFreeSheaf.determinant C r).map φ_fix).hom
  let hdetF : detF = (SheafOfModules.exteriorPower C.sheaf r).obj F.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj F
  let hdetE : detE = (SheafOfModules.exteriorPower C.sheaf r).obj E.obj.obj :=
    FiniteLocallyFreeSheaf.determinant_obj_obj E
  let O := SheafOfModules.overFunctor C.ringCatSheaf U
  let f₁ : detF ⟶ (SheafOfModules.exteriorPower C.sheaf r).obj F.obj.obj := eqToHom hdetF
  let f₂ : (SheafOfModules.exteriorPower C.sheaf r).obj F.obj.obj ⟶
      (SheafOfModules.exteriorPower C.sheaf r).obj E.obj.obj :=
    (SheafOfModules.exteriorPower C.sheaf r).map φ
  let f₃ : (SheafOfModules.exteriorPower C.sheaf r).obj E.obj.obj ⟶ detE := eqToHom hdetE.symm
  have hdet_over : detφ.over U =
      (O.mapIso (eqToIso hdetF.symm)).inv ≫ f₂.over U ≫ (O.mapIso (eqToIso hdetE.symm)).hom :=
    (congrArg O.map (FiniteLocallyFreeSheaf.determinant_map_hom φ_fix)).trans
      ((O.map_comp f₁ (f₂ ≫ f₃)).trans (congrArg (O.map f₁ ≫ ·) (O.map_comp f₂ f₃)))
  let E_fun := SheafOfModules.exteriorPower (C.sheaf.over U) r
  let φU : F.obj.obj.over U ⟶ E.obj.obj.over U := φ.over U
  have hψ_ext : E_fun.map iF.hom ≫ E_fun.map φU ≫ E_fun.map iE.inv = E_fun.map ψ :=
    (congrArg (E_fun.map iF.hom ≫ ·) (E_fun.map_comp φU iE.inv).symm).trans
      (E_fun.map_comp iF.hom (φU ≫ iE.inv)).symm
  have hstep1 := iso_conj_four
    (SheafOfModules.exteriorPowerFreeIso (R := C.sheaf.over U) I r)
    (E_fun.mapIso iF) (E_fun.mapIso iE)
    (SheafOfModules.overExteriorPowerIso (R := C.sheaf) r F.obj.obj U)
    (SheafOfModules.overExteriorPowerIso (R := C.sheaf) r E.obj.obj U)
    (O.mapIso (eqToIso hdetF.symm)) (O.mapIso (eqToIso hdetE.symm))
    hdet_over (SheafOfModules.overExteriorPowerIso_hom_naturality (R := C.sheaf) r φ U) hψ_ext
  let β : SheafOfModules.free (R := R_U) (Set.powersetCard I r) ⟶
      SheafOfModules.free (R := R_U) (Set.powersetCard I r) :=
    ⟨(SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).inv ≫
      (PresheafOfModulesOfCommRing.exteriorPower (R := (C.sheaf.over U).obj) r).map ψ.val ≫
      (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).hom⟩
  exact hstep1.trans (iso_conj_three_functor
    (PresheafOfModules.sheafification (𝟙 R_U.obj))
    (SheafOfModules.exteriorPowerFreeIso (R := C.sheaf.over U) I r)
    (SheafOfModules.exteriorPowerIso (R := C.sheaf.over U) r (SheafOfModules.free (R := R_U) I))
    (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r)
    (TauCeti.SheafOfModules.sheafificationIso R_U
      (SheafOfModules.free (R := R_U) (Set.powersetCard I r)))
    (SheafOfModules.exteriorPowerFreeIso_hom (R := C.sheaf.over U) I r)
    (SheafOfModules.exteriorPower_map (R := C.sheaf.over U) r ψ) rfl
    (TauCeti.SheafOfModules.sheafificationIso_hom_naturality β))

private def sheafOverEvalEquiv {C : Scheme.{u}} (U : C.Opens) (W : (Over U)ᵒᵖ)
    {M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U))} (e : M ≅ N) :
    (PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj) M.val W) ≃ₗ[
      (C.sheaf.over U).obj.obj W]
    (PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj) N.val W) :=
  ((SheafOfModules.evaluation _ W).mapIso e).toLinearEquiv

private def sheafOverEvalHom {C : Scheme.{u}} (U : C.Opens) (W : (Over U)ᵒᵖ)
    {M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U))} (f : M ⟶ N) :
    (PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj) M.val W) →ₗ[
      (C.sheaf.over U).obj.obj W]
    (PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj) N.val W) :=
  ((SheafOfModules.evaluation _ W).map f).hom

private def presheafEvalEquiv {C : Scheme.{u}} (U : C.Opens) (W : (Over U)ᵒᵖ)
    {M N : PresheafOfModulesOfCommRing.{u} (C.sheaf.over U).obj} (e : M ≅ N) :
    (PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj) M W) ≃ₗ[
      (C.sheaf.over U).obj.obj W]
    (PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj) N W) :=
  ((PresheafOfModules.evaluation _ W).mapIso e).toLinearEquiv

private lemma conj_exteriorPower_map_top_eq_det_smul {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {r : ℕ}
    (b : Module.Basis (Fin r) R M) (f : M →ₗ[R] M) (e : (⋀[R]^r M) ≃ₗ[R] N) (z : N) :
    e (exteriorPower.map r f (e.symm z)) = (LinearMap.toMatrix b b f).det • z := by
  rw [b.map_exteriorPower_top_eq_det_smul f, LinearMap.smul_apply, LinearMap.id_apply,
    map_smul, e.apply_symm_apply, LinearMap.det_toMatrix b f]

private lemma equivFun_apply_eq_mulVecLin {R M N₁ N₂ : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    {r : ℕ} (b : Module.Basis (Fin r) R M) (f : M →ₗ[R] M) (e₁ : M ≃ₗ[R] N₁) (e₂ : M ≃ₗ[R] N₂)
    {x : N₁} {y : N₂} (h : e₂.symm y = f (e₁.symm x)) :
    (e₂.symm.trans b.equivFun) y =
      (LinearMap.toMatrix b b f).mulVecLin ((e₁.symm.trans b.equivFun) x) := by
  change b.equivFun (e₂.symm y) = (LinearMap.toMatrix b b f).mulVec (b.equivFun (e₁.symm x))
  rw [h]; exact (LinearMap.toMatrix_mulVec_repr b b f (e₁.symm x)).symm

private lemma equivFun_det_apply_eq_mulVecLin {R M N₁ N₂ : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (b : Module.Basis (Fin 1) R M) (d : R) (e₁ : M ≃ₗ[R] N₁) (e₂ : M ≃ₗ[R] N₂)
    {x : N₁} {y : N₂} (h : e₂.symm y = d • e₁.symm x) :
    (e₂.symm.trans b.equivFun) y =
      (Matrix.of fun _ _ : Fin 1 ↦ d).mulVecLin ((e₁.symm.trans b.equivFun) x) := by
  change b.equivFun (e₂.symm y) = (Matrix.of fun _ _ : Fin 1 ↦ d).mulVec (b.equivFun (e₁.symm x))
  rw [h, map_smul]; funext i; rw [Fin.eq_zero i]; simp [Matrix.mulVec, dotProduct]

private lemma presheafExteriorPower_conj_apply_eq_det_smul {C : Scheme.{u}} (U : C.Opens) {r : ℕ}
    (ψ : SheafOfModules.free
        (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) (ULift.{u} (Fin r)) ⟶
      SheafOfModules.free
        (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)) (ULift.{u} (Fin r)))
    (z : PresheafOfModulesOfCommRing.obj (R := (C.sheaf.over U).obj)
      (SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U))
        (Set.powersetCard (ULift.{u} (Fin r)) r)).val (op (Over.mk (𝟙 U)))) :
    let I := ULift.{u} (Fin r)
    let _ : LinearOrder I := LinearOrder.lift' ULift.down ULift.down_injective
    let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
    let bI := (TauCeti.SheafOfModules.freeBasis (R := C.sheaf.over U) I W).reindex Equiv.ulift
    let β_pre :=
      (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).inv ≫
        (PresheafOfModulesOfCommRing.exteriorPower (R := (C.sheaf.over U).obj) r).map ψ.val ≫
        (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).hom
    (β_pre.app' W).hom z = (LinearMap.toMatrix bI bI (sheafOverEvalHom U W ψ)).det • z := by
  let I := ULift.{u} (Fin r)
  let _ : LinearOrder I := LinearOrder.lift' ULift.down ULift.down_injective
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let bI := (TauCeti.SheafOfModules.freeBasis (R := C.sheaf.over U) I W).reindex Equiv.ulift
  let e := presheafEvalEquiv U W
    (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r)
  exact conj_exteriorPower_map_top_eq_det_smul bI (sheafOverEvalHom U W ψ) e z

/-- Helper packaging a local affine trivialization of a morphism `φ : F ⟶ E` of rank-`r` bundles
around a point `x`, giving a matrix `A` over `Γ(C, U)` representing `φ` and its determinant `A.det`
representing `det φ`. -/
private lemma exists_affine_matrix_presentation {C : Scheme.{u}} {r : ℕ}
    {F E : FiniteLocallyFreeSheaf.FixedRank C r} (φ : F.obj.obj ⟶ E.obj.obj)
    (x : C) (W₀ : C.Opens) (hxW₀ : x ∈ W₀) :
    ∃ (U : C.Opens) (_ : IsAffineOpen U), U ≤ W₀ ∧ x ∈ U ∧
      ∃ (eF : Γ(F.obj.obj, U) ≃ₗ[Γ(C, U)] (Fin r → Γ(C, U)))
        (eE : Γ(E.obj.obj, U) ≃ₗ[Γ(C, U)] (Fin r → Γ(C, U)))
        (eDetF : Γ(((FiniteLocallyFreeSheaf.determinant C r).obj F).obj, U) ≃ₗ[Γ(C, U)]
          (Fin 1 → Γ(C, U)))
        (eDetE : Γ(((FiniteLocallyFreeSheaf.determinant C r).obj E).obj, U) ≃ₗ[Γ(C, U)]
          (Fin 1 → Γ(C, U)))
        (A : Matrix (Fin r) (Fin r) Γ(C, U)),
        (∀ s, eE (φ.app U s) = A.mulVecLin (eF s)) ∧
        (∀ t, eDetE ((((FiniteLocallyFreeSheaf.determinant C r).map
            (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom).app U t) =
          (Matrix.of fun _ _ : Fin 1 ↦ A.det).mulVecLin (eDetF t)) := by
  obtain ⟨U₁, hxU₁, σ, hσ, hfin₁⟩ := F.obj.exists_generatingSections x
  obtain ⟨U₂, hxU₂, τ, hτ, hfin₂⟩ := E.obj.exists_generatingSections x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hU_sub⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open
      (⟨hxW₀, hxU₁, hxU₂⟩ : x ∈ (W₀ ⊓ (U₁ ⊓ U₂) : C.Opens)) (W₀ ⊓ (U₁ ⊓ U₂)).isOpen
  have hUU₁ : U ≤ U₁ := hU_sub.trans (inf_le_right.trans inf_le_left)
  have hUU₂ : U ≤ U₂ := hU_sub.trans (inf_le_right.trans inf_le_right)
  let σ' := σ.restrict (homOfLE hUU₁)
  let τ' := τ.restrict (homOfLE hUU₂)
  have _ : σ.IsFiniteType := ⟨hfin₁⟩
  have _ : τ.IsFiniteType := ⟨hfin₂⟩
  have hfinσ' : Finite σ'.I :=
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ (homOfLE hUU₁)).finite
  have hfinτ' : Finite τ'.I :=
    (SheafOfModules.GeneratingSections.isFiniteType_restrict τ (homOfLE hUU₂)).finite
  let R_U := TauCeti.SheafOfModules.ringCatSheaf (C.sheaf.over U)
  have hσ' : @IsIso (SheafOfModules R_U) _ _ _ σ'.π :=
    SheafOfModules.GeneratingSections.isIso_restrict_π σ (homOfLE hUU₁)
  have hτ' : @IsIso (SheafOfModules R_U) _ _ _ τ'.π :=
    SheafOfModules.GeneratingSections.isIso_restrict_π τ (homOfLE hUU₂)
  have hcardσ' : Nat.card σ'.I = r := by
    rw [congrArg Nat.card (SheafOfModules.GeneratingSections.restrict_I σ (homOfLE hUU₁)),
      ← F.obj.rank_apply_eq_natCard hxU₁ σ, FiniteLocallyFreeSheaf.FixedRank.rank_apply]
  have hcardτ' : Nat.card τ'.I = r := by
    rw [congrArg Nat.card (SheafOfModules.GeneratingSections.restrict_I τ (homOfLE hUU₂)),
      ← E.obj.rank_apply_eq_natCard hxU₂ τ, FiniteLocallyFreeSheaf.FixedRank.rank_apply]
  let I := ULift.{u} (Fin r)
  let _ : LinearOrder I := LinearOrder.lift' ULift.down ULift.down_injective
  let eσ : I ≃ σ'.I := Equiv.ulift.trans (Finite.equivFinOfCardEq hcardσ').symm
  let eτ : I ≃ τ'.I := Equiv.ulift.trans (Finite.equivFinOfCardEq hcardτ').symm
  let iF : SheafOfModules.free (R := R_U) I ≅ F.obj.obj.over U :=
    (SheafOfModules.freeFunctor (R := R_U)).mapIso eσ.toIso ≪≫
      @asIso (SheafOfModules R_U) _ _ _ σ'.π hσ'
  let iE : SheafOfModules.free (R := R_U) I ≅ E.obj.obj.over U :=
    (SheafOfModules.freeFunctor (R := R_U)).mapIso eτ.toIso ≪≫
      @asIso (SheafOfModules R_U) _ _ _ τ'.π hτ'
  let ψ : SheafOfModules.free (R := R_U) I ⟶ SheafOfModules.free (R := R_U) I :=
    iF.hom ≫ φ.over U ≫ iE.inv
  let S_pow := Set.powersetCard I r
  have hcardS : Nat.card S_pow = 1 := by
    rw [Set.powersetCard.card, Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.choose_self]
  let jF := detOverFreeIso F U iF
  let jE := detOverFreeIso E U iE
  let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
    (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
  have hconj_det := determinant_over_conj_eq φ U iF iE
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let bI := (TauCeti.SheafOfModules.freeBasis (R := C.sheaf.over U) I W).reindex Equiv.ulift
  let ψW := sheafOverEvalHom U W ψ
  let A := LinearMap.toMatrix bI bI ψW
  let bS := (TauCeti.SheafOfModules.freeBasis (R := C.sheaf.over U) S_pow W).reindex
    (Finite.equivFinOfCardEq hcardS)
  let eF_raw := sheafOverEvalEquiv U W iF
  let eE_raw := sheafOverEvalEquiv U W iE
  let eDetF_raw := sheafOverEvalEquiv U W jF
  let eDetE_raw := sheafOverEvalEquiv U W jE
  let eF := eF_raw.symm.trans bI.equivFun
  let eE := eE_raw.symm.trans bI.equivFun
  let eDetF := eDetF_raw.symm.trans bS.equivFun
  let eDetE := eDetE_raw.symm.trans bS.equivFun
  refine ⟨U, hU, hU_sub.trans inf_le_left, hxU, eF, eE, eDetF, eDetE, A, ?_, ?_⟩
  · intro s
    have hψ : eE_raw.symm (φ.app U s) = ψW (eF_raw.symm s) :=
      let s' : (F.obj.obj.over U).val.obj W := s
      let hhi : iF.hom.val.app W (iF.inv.val.app W s') = s' :=
        ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app W) iF.inv_hom_id) s'
      congrArg (fun z ↦ iE.inv.val.app W ((φ.over U).val.app W z)) hhi.symm
    exact equivFun_apply_eq_mulVecLin bI ψW eF_raw eE_raw hψ
  · intro t
    let β_pre :=
      (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).inv ≫
        (PresheafOfModulesOfCommRing.exteriorPower (R := (C.sheaf.over U).obj) r).map ψ.val ≫
        (SheafOfModules.presheafExteriorPowerFreeIso (R := C.sheaf.over U) I r).hom
    have hβ_app : eDetE_raw.symm (detφ.app U t) = (β_pre.app' W).hom (eDetF_raw.symm t) :=
      let t' : (((FiniteLocallyFreeSheaf.determinant C r).obj F).obj.over U).val.obj W := t
      let h1 : jE.inv.val.app W
          ((detφ.over U).val.app W (jF.hom.val.app W (jF.inv.val.app W t'))) =
          (β_pre.app' W).hom (jF.inv.val.app W t') :=
        ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app W) hconj_det) (jF.inv.val.app W t')
      let hhi : jF.hom.val.app W (jF.inv.val.app W t') = t' :=
        ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app W) jF.inv_hom_id) t'
      (congrArg (fun z ↦ jE.inv.val.app W ((detφ.over U).val.app W z)) hhi.symm).trans h1
    have hβ_smul : (β_pre.app' W).hom (eDetF_raw.symm t) = A.det • eDetF_raw.symm t :=
      presheafExteriorPower_conj_apply_eq_det_smul U ψ (eDetF_raw.symm t)
    exact equivFun_det_apply_eq_mulVecLin bS A.det eDetF_raw eDetE_raw (hβ_app.trans hβ_smul)

/-- For an affine open `U` and a monomorphism `φ : M₁ ⟶ M₂` of quasi-coherent modules, `φ.app U`
is injective and `(cokernel.π φ).app U` is surjective with kernel equal to `range (φ.app U)`. -/
private lemma exact_sections_cokernel_of_isAffineOpen {C : Scheme.{u}} {M₁ M₂ : C.Modules}
    [M₁.IsQuasicoherent] [M₂.IsQuasicoherent] (φ : M₁ ⟶ M₂) [Mono φ]
    {U : C.Opens} (hU : IsAffineOpen U) :
    Function.Injective (φ.app U) ∧
      Function.Surjective ((cokernel.π φ).app U) ∧
      LinearMap.ker (sectionsLinearMap (cokernel.π φ) U) =
        LinearMap.range (sectionsLinearMap φ U) := by
  have _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hS : (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel φ) inferInstance inferInstance
  let S_res : ShortComplex (Spec Γ(C, U)).Modules :=
    ShortComplex.mk ((Scheme.Modules.restrictFunctor hU.fromSpec).map φ)
      ((Scheme.Modules.restrictFunctor hU.fromSpec).map (cokernel.π φ))
      (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])
  have hS_res : S_res.ShortExact := hS.map_of_exact (Scheme.Modules.restrictFunctor hU.fromSpec)
  have _ : (cokernel φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel φ
  have hS_mod := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent (S := S_res) hS_res
  let e₁ := M₁.fromSpecSectionsEquiv hU
  let e₂ := M₂.fromSpecSectionsEquiv hU
  have hφ_inj : Function.Injective (φ.app U) := by
    have hinj := (ModuleCat.mono_iff_injective (S_res.map (moduleSpecΓFunctor (R := Γ(C, U)))).f).mp
      hS_mod.mono_f
    intro a b hab
    apply e₁.injective
    apply hinj
    change ((Scheme.Modules.restrictFunctor hU.fromSpec).map φ).app ⊤ (e₁ a) =
      ((Scheme.Modules.restrictFunctor hU.fromSpec).map φ).app ⊤ (e₁ b)
    rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality,
      Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality, hab]
  have hπ_surj : Function.Surjective ((cokernel.π φ).app U) :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (cokernel.π φ) U hU
  have hker : LinearMap.ker (sectionsLinearMap (cokernel.π φ) U) =
      LinearMap.range (sectionsLinearMap φ U) := by
    have hex_mod := (ShortComplex.moduleCat_exact_iff
      (S_res.map (moduleSpecΓFunctor (R := Γ(C, U))))).mp hS_mod.exact
    ext s
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hs
      have hs' : ((S_res.map (moduleSpecΓFunctor (R := Γ(C, U)))).g) (e₂ s) = 0 := by
        change ((Scheme.Modules.restrictFunctor hU.fromSpec).map (cokernel.π φ)).app ⊤
            (M₂.fromSpecSectionsEquiv hU s) = 0
        rw [Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality]
        exact (congrArg ((cokernel φ).fromSpecSectionsEquiv hU) hs).trans (map_zero _)
      obtain ⟨y, hy⟩ := hex_mod (e₂ s) hs'
      let y' : Γ(M₁.restrict hU.fromSpec, ⊤) := y
      refine ⟨e₁.symm y', e₂.injective ?_⟩
      change M₂.fromSpecSectionsEquiv hU (φ.app U (e₁.symm y')) = e₂ s
      rw [← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality]
      have h1 : M₁.fromSpecSectionsEquiv hU (e₁.symm y') = y' := e₁.apply_symm_apply y'
      rw [h1]
      exact hy
    · rintro ⟨a, rfl⟩
      exact congrArg (fun ψ : M₁ ⟶ cokernel φ ↦ ψ.app U a) (cokernel.condition φ)
  exact ⟨hφ_inj, hπ_surj, hker⟩

/-- If `φ : F ⟶ E` is a monomorphism of constant-rank `r` vector bundles on an integral scheme `C`,
then `det φ : det F ⟶ det E` is also a monomorphism. -/
private lemma mono_determinant_map_of_mono {C : Scheme.{u}} [IsIntegral C] {r : ℕ}
    {F E : FiniteLocallyFreeSheaf.FixedRank C r} (φ : F.obj.obj ⟶ E.obj.obj) [Mono φ] :
    Mono (((FiniteLocallyFreeSheaf.determinant C r).map
      (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom) := by
  let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
    (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
  have hinj : ∀ W : C.Opens, Function.Injective (detφ.app W) := by
    intro W s₁ s₂ hs
    refine eq_of_exists_open_map_eq fun x ↦ ?_
    obtain ⟨U, hU, hUW, hxU, eF, eE, eDetF, eDetE, A, hφA, hdetA⟩ :=
      exists_affine_matrix_presentation φ x.1 W x.2
    have _ : Nonempty U := ⟨⟨x.1, hxU⟩⟩
    have _ : IsDomain Γ(C, U) := IsIntegral.component_integral U
    have _ : F.obj.obj.IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F.obj.obj
    have _ : E.obj.obj.IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E.obj.obj
    have hφ_inj : Function.Injective (φ.app U) :=
      (exact_sections_cokernel_of_isAffineOpen φ hU).1
    have hA_inj : Function.Injective A.mulVecLin :=
      injective_mulVecLin_of_injective eF eE A hφ_inj hφA
    have hdet_ne : A.det ≠ 0 := det_ne_zero_of_injective_mulVecLin A hA_inj
    have hdet_inj : Function.Injective (detφ.app U) := by
      intro t₁ t₂ ht
      apply eDetF.injective
      funext i
      have h1 := congrFun (congrArg eDetE ht) i
      rw [hdetA, hdetA] at h1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply] at h1
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact mul_left_cancel₀ hdet_ne h1
    refine ⟨U, hUW, hxU, hdet_inj ?_⟩
    exact (detφ.mapPresheaf.naturality_apply (homOfLE hUW).op s₁).trans
      ((congrArg _ hs).trans (detφ.mapPresheaf.naturality_apply (homOfLE hUW).op s₂).symm)
  refine ⟨fun {Z} g₁ g₂ hEq ↦ ?_⟩
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext z
  exact hinj W (by change (g₁ ≫ detφ).app W z = (g₂ ≫ detφ).app W z; rw [hEq])

/-- Stalk comparison at any closed point `x ≠ genericPoint C`: the `𝒪_{C,x}`-lengths of
`(cokernel φ)_x` and `(cokernel (det φ))_x` are equal, and therefore their `K`-lengths are equal. -/
private lemma length_stalk_cokernel_eq_determinant (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {r : ℕ} {F E : FiniteLocallyFreeSheaf.FixedRank C r} (φ : F.obj.obj ⟶ E.obj.obj) [Mono φ]
    (x : C) (hx_ne : x ≠ genericPoint C) :
    let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
      (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
    let _ : Module K ((cokernel φ).presheaf.stalk x) := (cokernel φ).stalkBaseModule x K
    let _ : Module K ((cokernel detφ).presheaf.stalk x) := (cokernel detφ).stalkBaseModule x K
    Module.length K ((cokernel φ).presheaf.stalk x) =
      Module.length K ((cokernel detφ).presheaf.stalk x) := by
  let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
    (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
  have _ : Mono detφ := mono_determinant_map_of_mono φ
  obtain ⟨U, hU, _, hxU, eF, eE, eDetF, eDetE, A, hφA, hdetA⟩ :=
    exists_affine_matrix_presentation φ x ⊤ trivial
  have _ : Nonempty U := ⟨⟨x, hxU⟩⟩
  have _ : IsDomain Γ(C, U) := IsIntegral.component_integral U
  have _ : F.obj.obj.IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F.obj.obj
  have _ : E.obj.obj.IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E.obj.obj
  have _ : ((FiniteLocallyFreeSheaf.determinant C r).obj F).obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj _).2.2
  have _ : ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj _).2.2
  have _ : ((FiniteLocallyFreeSheaf.determinant C r).obj F).obj.IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation
      ((FiniteLocallyFreeSheaf.determinant C r).obj F).obj
  have _ : ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj.IsQuasicoherent :=
    SheafOfModules.instIsQuasicoherentOfIsFinitePresentation
      ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj
  have _ : (cokernel φ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel φ
  have _ : (cokernel detφ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel detφ
  obtain ⟨hφ_inj, hπ₁_surj, hker₁⟩ := exact_sections_cokernel_of_isAffineOpen φ hU
  obtain ⟨_, hπ₂_surj, hker₂⟩ := exact_sections_cokernel_of_isAffineOpen detφ hU
  have hA_inj : Function.Injective A.mulVecLin :=
    injective_mulVecLin_of_injective eF eE A hφ_inj hφA
  have hdet_ne : A.det ≠ 0 := det_ne_zero_of_injective_mulVecLin A hA_inj
  -- Setup DVR structure on `A_x := C.presheaf.stalk x` and localization `Γ(C, U) → A_x`.
  have hdim_le : topologicalKrullDim C ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
  have hx_coh : coheight x = 1 :=
    (Scheme.coheight_eq_one_iff_ne_genericPoint hdim_le).mpr hx_ne
  let y_cod : CodimensionOnePoint C := ⟨x, hx_coh⟩
  let A_x := C.presheaf.stalk x
  have _ : IsDiscreteValuationRing A_x :=
    inferInstanceAs (IsDiscreteValuationRing (C.presheaf.stalk y_cod))
  have _ : IsDomain A_x := inferInstance
  have _ : IsNoetherianRing A_x := inferInstance
  have _ : Ring.KrullDimLE 1 A_x := inferInstance
  let xU : U := ⟨x, hxU⟩
  let S_p : Submonoid Γ(C, U) := (hU.primeIdealOf xU).asIdeal.primeCompl
  let _ : Algebra Γ(C, U) A_x := C.presheaf.algebra_section_stalk xU
  have _ : IsLocalization S_p A_x := hU.isLocalization_stalk xU
  let _ : Module Γ(C, U) ((cokernel φ).presheaf.stalk x) := (cokernel φ).moduleSectionStalk xU
  let _ : Module Γ(C, U) ((cokernel detφ).presheaf.stalk x) := (cokernel detφ).moduleSectionStalk xU
  have _ : IsScalarTower Γ(C, U) A_x ((cokernel φ).presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower Γ(C, U) A_x ((cokernel detφ).presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  -- Present `(cokernel φ)_x` by `A_x := A.map (algebraMap Γ(C, U) A_x)`.
  let g₁ : (Fin r → Γ(C, U)) →ₗ[Γ(C, U)] Γ(cokernel φ, U) :=
    (sectionsLinearMap (cokernel.π φ) U).comp eE.symm.toLinearMap
  have hg₁_surj : Function.Surjective g₁ := hπ₁_surj.comp eE.symm.surjective
  have hg₁_ker : LinearMap.ker g₁ = LinearMap.range A.mulVecLin :=
    ker_comp_symm_eq_range_mulVecLin (sectionsLinearMap φ U) (sectionsLinearMap (cokernel.π φ) U)
      eF eE A hker₁ hφA
  let e_stalk₁ :
      ((Fin r → A_x) ⧸ LinearMap.range (A.map (algebraMap Γ(C, U) A_x)).mulVecLin) ≃ₗ[A_x]
        (cokernel φ).presheaf.stalk x :=
    localizedCokernelEquivOfMatrix S_p ((cokernel φ).germₗ xU)
      ((cokernel φ).isLocalizedModule_germₗ xU hU) A g₁ hg₁_surj hg₁_ker
  -- Present `(cokernel detφ)_x` by `1 × 1` matrix `(A.det)` over `A_x`.
  let D_mat : Matrix (Fin 1) (Fin 1) Γ(C, U) := Matrix.of fun _ _ ↦ A.det
  let g₂ : (Fin 1 → Γ(C, U)) →ₗ[Γ(C, U)] Γ(cokernel detφ, U) :=
    (sectionsLinearMap (cokernel.π detφ) U).comp eDetE.symm.toLinearMap
  have hg₂_surj : Function.Surjective g₂ := hπ₂_surj.comp eDetE.symm.surjective
  have hg₂_ker : LinearMap.ker g₂ = LinearMap.range D_mat.mulVecLin :=
    ker_comp_symm_eq_range_mulVecLin (sectionsLinearMap detφ U)
      (sectionsLinearMap (cokernel.π detφ) U) eDetF eDetE D_mat hker₂ hdetA
  let e_stalk₂ :
      ((Fin 1 → A_x) ⧸ LinearMap.range (D_mat.map (algebraMap Γ(C, U) A_x)).mulVecLin) ≃ₗ[A_x]
        (cokernel detφ).presheaf.stalk x :=
    localizedCokernelEquivOfMatrix S_p ((cokernel detφ).germₗ xU)
      ((cokernel detφ).isLocalizedModule_germₗ xU hU) D_mat g₂ hg₂_surj hg₂_ker
  -- Both `A_x`-lengths equal `Ring.ord A_x (algebraMap Γ(C, U) A_x A.det)`.
  have hinj_loc : Function.Injective (algebraMap Γ(C, U) A_x) :=
    IsLocalization.injective (M := S_p) A_x fun s hs ↦
      mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ Ideal.zero_mem _)
  have hdetA_x_ne : (A.map (algebraMap Γ(C, U) A_x)).det ≠ 0 := by
    change ((algebraMap Γ(C, U) A_x).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ hinj_loc).mpr hdet_ne
  have hdetD_x_eq : (D_mat.map (algebraMap Γ(C, U) A_x)).det =
      (A.map (algebraMap Γ(C, U) A_x)).det := by
    change ((algebraMap Γ(C, U) A_x).mapMatrix D_mat).det =
      ((algebraMap Γ(C, U) A_x).mapMatrix A).det
    rw [← RingHom.map_det, ← RingHom.map_det]
    congr 1
    simp [D_mat]
  have hlen_Ax : Module.length A_x ((cokernel φ).presheaf.stalk x) =
      Module.length A_x ((cokernel detφ).presheaf.stalk x) := by
    rw [← e_stalk₁.length_eq, ← e_stalk₂.length_eq,
      Matrix.length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one _ hdetA_x_ne,
      Matrix.length_quotient_range_mulVecLin_eq_ord_det_of_krullDimLE_one _
        (hdetD_x_eq.symm ▸ hdetA_x_ne),
      hdetD_x_eq]
  -- Restrict scalars from `A_x` to `K`.
  let _ : Algebra K A_x := C.stalkBaseAlgebra K x
  have _ : IsLocalHom (algebraMap K A_x) :=
    ⟨fun a ha ↦ isUnit_iff_ne_zero.mpr fun h0 ↦ ha.ne_zero (by rw [h0, map_zero])⟩
  let _ : Module K ((cokernel φ).presheaf.stalk x) := (cokernel φ).stalkBaseModule x K
  let _ : Module K ((cokernel detφ).presheaf.stalk x) := (cokernel detφ).stalkBaseModule x K
  have _ : IsScalarTower K A_x ((cokernel φ).presheaf.stalk x) :=
    (cokernel φ).isScalarTower_baseStalk x K
  have _ : IsScalarTower K A_x ((cokernel detφ).presheaf.stalk x) :=
    (cokernel detφ).isScalarTower_baseStalk x K
  change Module.length K ((cokernel φ).presheaf.stalk x) =
    Module.length K ((cokernel detφ).presheaf.stalk x)
  rw [IsLocalRing.length_restrictScalars K A_x ((cokernel φ).presheaf.stalk x),
    IsLocalRing.length_restrictScalars K A_x ((cokernel detφ).presheaf.stalk x), hlen_Ax]

/-- For a monomorphism `φ : F ⟶ E` of rank-`r` bundles on a regular proper integral curve,
the cokernels `cokernel φ` and `cokernel (det φ)` have the same Euler characteristic. -/
private lemma eulerCharBelow_cokernel_eq_determinant (K : Type u) [Field K] {C : Scheme.{u}}
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {r : ℕ} {F E : FiniteLocallyFreeSheaf.FixedRank C r} (φ : F.obj.obj ⟶ E.obj.obj) [Mono φ] :
    let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
      (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
    Scheme.Modules.eulerCharBelow K C (cokernel φ) 2 =
      Scheme.Modules.eulerCharBelow K C (cokernel detφ) 2 := by
  classical
  let detφ := ((FiniteLocallyFreeSheaf.determinant C r).map
    (ObjectProperty.homMk (ObjectProperty.homMk φ) : F ⟶ E)).hom
  have _ : Mono detφ := mono_determinant_map_of_mono φ
  have _ : ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj.IsFinitePresentation :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ((FiniteLocallyFreeSheaf.determinant C r).obj E)).2.2
  have _ : ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation
      ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj
  let T₁ := cokernel φ
  let T₂ := cokernel detφ
  have _ : T₁.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel φ
  have _ : T₂.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel detφ
  have _ : T₁.IsFiniteType := Scheme.Modules.isFiniteType_of_epi (cokernel.π φ)
  have _ : T₂.IsFiniteType := Scheme.Modules.isFiniteType_of_epi (cokernel.π detφ)
  -- Stalks at the generic point vanish because `φ` and `detφ` are equal-rank monomorphisms.
  have hη_vanish : ∀ {s : ℕ} {G₁ G₂ : FiniteLocallyFreeSheaf.FixedRank C s}
      (ψ : G₁.obj.obj ⟶ G₂.obj.obj) [Mono ψ],
      Subsingleton ((cokernel ψ).presheaf.stalk (genericPoint C)) := by
    intro s G₁ G₂ ψ _
    obtain ⟨U, hU, _, hηU, e₁, e₂, _, _, A, hψA, _⟩ :=
      exists_affine_matrix_presentation ψ (genericPoint C) ⊤ trivial
    have _ : Nonempty U := ⟨⟨genericPoint C, hηU⟩⟩
    have _ : IsDomain Γ(C, U) := IsIntegral.component_integral U
    have _ : G₁.obj.obj.IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation G₁.obj.obj
    have _ : G₂.obj.obj.IsQuasicoherent :=
      SheafOfModules.instIsQuasicoherentOfIsFinitePresentation G₂.obj.obj
    have _ : (cokernel ψ).IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel ψ
    obtain ⟨hψ_inj, hπ_surj, hker⟩ := exact_sections_cokernel_of_isAffineOpen ψ hU
    have hA_inj : Function.Injective A.mulVecLin :=
      injective_mulVecLin_of_injective e₁ e₂ A hψ_inj hψA
    have hdet_ne : A.det ≠ 0 := det_ne_zero_of_injective_mulVecLin A hA_inj
    let ηU : U := ⟨genericPoint C, hηU⟩
    let S_p : Submonoid Γ(C, U) := (hU.primeIdealOf ηU).asIdeal.primeCompl
    let K₀ := C.presheaf.stalk (genericPoint C)
    let _ : Field K₀ := inferInstanceAs (Field C.functionField)
    let _ : Algebra Γ(C, U) K₀ := C.presheaf.algebra_section_stalk ηU
    have _ : IsLocalization S_p K₀ := hU.isLocalization_stalk ηU
    let _ : Module Γ(C, U) ((cokernel ψ).presheaf.stalk (genericPoint C)) :=
      (cokernel ψ).moduleSectionStalk ηU
    have _ : IsScalarTower Γ(C, U) K₀ ((cokernel ψ).presheaf.stalk (genericPoint C)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let g : (Fin s → Γ(C, U)) →ₗ[Γ(C, U)] Γ(cokernel ψ, U) :=
      (sectionsLinearMap (cokernel.π ψ) U).comp e₂.symm.toLinearMap
    have hg_surj : Function.Surjective g := hπ_surj.comp e₂.symm.surjective
    have hg_ker : LinearMap.ker g = LinearMap.range A.mulVecLin :=
      ker_comp_symm_eq_range_mulVecLin (sectionsLinearMap ψ U) (sectionsLinearMap (cokernel.π ψ) U)
        e₁ e₂ A hker hψA
    let e_stalk := localizedCokernelEquivOfMatrix (A := K₀) S_p ((cokernel ψ).germₗ ηU)
      ((cokernel ψ).isLocalizedModule_germₗ ηU hU) A g hg_surj hg_ker
    have hinj_loc : Function.Injective (algebraMap Γ(C, U) K₀) :=
      IsLocalization.injective (M := S_p) K₀ fun t ht ↦
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ht (h0 ▸ Ideal.zero_mem _)
    have hdetK_ne : (A.map (algebraMap Γ(C, U) K₀)).det ≠ 0 := by
      change ((algebraMap Γ(C, U) K₀).mapMatrix A).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero_iff _ hinj_loc).mpr hdet_ne
    have hsurj_K : Function.Surjective (A.map (algebraMap Γ(C, U) K₀)).mulVecLin := by
      rw [← LinearMap.range_eq_top]
      have hunit : IsUnit (A.map (algebraMap Γ(C, U) K₀)).det := isUnit_iff_ne_zero.mpr hdetK_ne
      rw [LinearMap.range_eq_top]
      intro v
      refine ⟨(A.map (algebraMap Γ(C, U) K₀))⁻¹.mulVec v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
        Matrix.one_mulVec]
    have hsub_quot : Subsingleton
        ((Fin s → K₀) ⧸ LinearMap.range (A.map (algebraMap Γ(C, U) K₀)).mulVecLin) := by
      rw [LinearMap.range_eq_top.mpr hsurj_K]
      infer_instance
    exact ⟨fun a b ↦ e_stalk.symm.injective (hsub_quot.elim _ _)⟩
  have hη₁ : Subsingleton (T₁.presheaf.stalk (genericPoint C)) := hη_vanish φ
  have hη₂ : Subsingleton (T₂.presheaf.stalk (genericPoint C)) := by
    let F₁ : FiniteLocallyFreeSheaf.FixedRank C 1 :=
      (InvertibleSheaf.toFixedRankOne C).obj ((FiniteLocallyFreeSheaf.determinant C r).obj F)
    let E₁ : FiniteLocallyFreeSheaf.FixedRank C 1 :=
      (InvertibleSheaf.toFixedRankOne C).obj ((FiniteLocallyFreeSheaf.determinant C r).obj E)
    have hF₁ : F₁.obj.obj = ((FiniteLocallyFreeSheaf.determinant C r).obj F).obj := by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
    have hE₁ : E₁.obj.obj = ((FiniteLocallyFreeSheaf.determinant C r).obj E).obj := by
      rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
    let detφ₁ : F₁.obj.obj ⟶ E₁.obj.obj := eqToHom hF₁ ≫ detφ ≫ eqToHom hE₁.symm
    have _ : Mono detφ₁ := mono_comp _ _
    have hsub₁ := hη_vanish detφ₁
    let eCok := cokernel.mapIso detφ₁ detφ (eqToIso hF₁) (eqToIso hE₁) (by simp [detφ₁])
    let ePre := (SheafOfModules.forget C.ringCatSheaf ⋙
      PresheafOfModules.toPresheaf C.ringCatSheaf.obj).mapIso eCok
    let eStalk := (TopCat.Presheaf.stalkFunctor AddCommGrpCat (genericPoint C)).mapIso ePre
    exact ⟨fun a b ↦ eStalk.addCommGroupIsoToAddEquiv.symm.injective (hsub₁.elim _ _)⟩
  obtain ⟨S₁, hS₁_cl, hS₁_van, hS₁_fd, hχ₁⟩ :=
    exists_finset_closed_eulerCharBelow_eq_sum_finrank_stalk K T₁ hη₁
  obtain ⟨S₂, hS₂_cl, hS₂_van, hS₂_fd, hχ₂⟩ :=
    exists_finset_closed_eulerCharBelow_eq_sum_finrank_stalk K T₂ hη₂
  change Scheme.Modules.eulerCharBelow K C T₁ 2 = Scheme.Modules.eulerCharBelow K C T₂ 2
  rw [hχ₁, hχ₂, sum_finrank_stalk_subset K Finset.subset_union_left hS₁_van,
    sum_finrank_stalk_subset K Finset.subset_union_right hS₂_van]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_ne : x ≠ genericPoint C :=
    (Finset.mem_union.mp hx).elim (fun h ↦ (hS₁_cl x h).2) (fun h ↦ (hS₂_cl x h).2)
  let _ : Module K (T₁.presheaf.stalk x) := T₁.stalkBaseModule x K
  let _ : Module K (T₂.presheaf.stalk x) := T₂.stalkBaseModule x K
  have hfd₁ : FiniteDimensional K (T₁.presheaf.stalk x) :=
    if hx₁ : x ∈ S₁ then hS₁_fd x hx₁ else let _ := hS₁_van x hx₁; inferInstance
  have hfd₂ : FiniteDimensional K (T₂.presheaf.stalk x) :=
    if hx₂ : x ∈ S₂ then hS₂_fd x hx₂ else let _ := hS₂_van x hx₂; inferInstance
  have hlen := length_stalk_cokernel_eq_determinant K φ x hx_ne
  change Module.length K (T₁.presheaf.stalk x) = Module.length K (T₂.presheaf.stalk x) at hlen
  rw [Module.length_eq_finrank, Module.length_eq_finrank] at hlen
  exact congrArg Nat.cast (Nat.cast_injective (R := ENat) hlen)

end LocalComparison

/-! ### Section 5: Main determinant degree theorem -/

section MainTheorem

open FiniteLocallyFreeSheaf in
/-- **Determinant degree identity on a regular proper integral curve**: for every finite locally
free sheaf `E` of constant rank `r`, `E.vectorBundleDegree K = (det E).eulerDegree K`. -/
public theorem vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver (K : Type u) [Field K]
    {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank C r) :
    E.vectorBundleDegree K = ((FiniteLocallyFreeSheaf.determinant C r).obj E).eulerDegree K := by
  have _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have hdim : ∀ y : C, coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := K)
  obtain ⟨D, φ, hφ_mono⟩ := exists_mono_iterBiprod_of_fixedRank K C E
  let L := SchemeWeilDivisor.toInvertibleSheaf hdim D
  let F := iterBiprod r L
  let φ_fix : F ⟶ E := ObjectProperty.homMk (ObjectProperty.homMk φ)
  let detφ := ((determinant C r).map φ_fix).hom
  have _ : Mono detφ := mono_determinant_map_of_mono φ
  have hS₁ : (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel φ) inferInstance inferInstance
  have hdeg₁ := FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver K
    hS₁
  let F₁ : FixedRank C 1 := (InvertibleSheaf.toFixedRankOne C).obj ((determinant C r).obj F)
  let E₁ : FixedRank C 1 := (InvertibleSheaf.toFixedRankOne C).obj ((determinant C r).obj E)
  have hF₁ : F₁.obj.obj = ((determinant C r).obj F).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  have hE₁ : E₁.obj.obj = ((determinant C r).obj E).obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let detφ₁ : F₁.obj.obj ⟶ E₁.obj.obj := eqToHom hF₁ ≫ detφ ≫ eqToHom hE₁.symm
  have _ : Mono detφ₁ := mono_comp _ _
  have hS₂ : (ShortComplex.mk detφ₁ (cokernel.π detφ₁) (cokernel.condition detφ₁)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel detφ₁) inferInstance inferInstance
  have hdeg₂ := FixedRank.vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver K
    hS₂
  rw [FixedRank.vectorBundleDegree_toFixedRankOne_obj,
    FixedRank.vectorBundleDegree_toFixedRankOne_obj,
    Scheme.Modules.eulerCharBelow_congr K
      (cokernel.mapIso detφ₁ detφ (eqToIso hF₁) (eqToIso hE₁) (by simp [detφ₁])) 2] at hdeg₂
  rw [hdeg₁, hdeg₂, vectorBundleDegree_iterBiprod_eq_eulerDegree_determinant K r L,
    eulerCharBelow_cokernel_eq_determinant K φ]

end MainTheorem

end

end TauCeti.AlgebraicGeometry
