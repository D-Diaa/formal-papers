module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.OpenLocality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive

/-!
# Affine-Local Exactness and Vector Bundle Short Exact Sequences

This module provides affine-local exactness detection for quasi-coherent sheaves via
`Scheme.Modules.sectionsFunctor`, shows that `sectionsFunctor U` is strong monoidal on
quasi-coherent sheaves for affine opens `U`, and proves basic exactness properties for
finite locally free sheaves (kernels of epimorphisms, additivity of rank, duality,
base change, and vanishing of top exterior powers).

## Main declarations

* `AlgebraicGeometry.shortExact_sectionsFunctor_of_shortExact`,
  `AlgebraicGeometry.shortExact_of_forall_sectionsFunctor`: exactness of quasi-coherent short
  complexes is detected affine-locally by `Scheme.Modules.sectionsFunctor`.
* `AlgebraicGeometry.isIso_sectionsFunctor_μ`: on an affine open, the lax monoidal comparison
  `Γ(M, U) ⊗ Γ(N, U) ⟶ Γ(M ⊗ N, U)` is an isomorphism for quasi-coherent `M, N`.
* `AlgebraicGeometry.splitLinearEquivOfSection`: splits a short exact sequence of modules given a
  linear section of the quotient map.
* `AlgebraicGeometry.isFiniteLocallyFree_kernel_of_epi`,
  `AlgebraicGeometry.rank_shortExact`, `AlgebraicGeometry.shortExact_dual_of_shortExact`,
  `AlgebraicGeometry.shortExact_pullback_of_finiteLocallyFree`,
  `AlgebraicGeometry.isZero_exteriorPower_of_rank_lt`: kernels, ranks, duals, pullbacks, and top
  exterior vanishing for finite locally free sheaves.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open scoped ZeroObject
open AlgebraicGeometry Opposite TensorProduct Scheme.Modules TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

universe u

section ModuleSplitting

/-- Given a short exact sequence `0 → A →^i B →^p C → 0` in `ModuleCat R` and a linear section
`s : C →ₗ[R] B` of `p.hom`, construct the splitting isomorphism `B ≃ₗ[R] A × C`. -/
@[expose]
def splitLinearEquivOfSection {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    {i : A ⟶ B} {p : B ⟶ C} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (s : C →ₗ[R] B) (hs : ∀ c : C, p.hom (s c) = c) :
    B ≃ₗ[R] A × C := by
  have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).mp hS.mono_f
  have hker : LinearMap.range i.hom = LinearMap.ker p.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hS.exact
  have hmem : ∀ b : B, ∃ a : A, i.hom a = b - s (p.hom b) := fun b ↦ by
    have : b - s (p.hom b) ∈ LinearMap.range i.hom := by
      rw [hker, LinearMap.mem_ker, map_sub, hs, sub_self]
    exact this
  let f : B →ₗ[R] A × C :=
    { toFun := fun b ↦ ((hmem b).choose, p.hom b)
      map_add' := fun b₁ b₂ ↦ by
        ext
        · apply hinj
          have h12 := (hmem (b₁ + b₂)).choose_spec
          have h1 := (hmem b₁).choose_spec
          have h2 := (hmem b₂).choose_spec
          calc
            i.hom (hmem (b₁ + b₂)).choose = (b₁ + b₂) - s (p.hom (b₁ + b₂)) := h12
            _ = (b₁ - s (p.hom b₁)) + (b₂ - s (p.hom b₂)) := by
              rw [map_add, map_add]; abel
            _ = i.hom (hmem b₁).choose + i.hom (hmem b₂).choose := by rw [h1, h2]
            _ = i.hom ((hmem b₁).choose + (hmem b₂).choose) := (map_add i.hom _ _).symm
        · simp
      map_smul' := fun c b ↦ by
        ext
        · apply hinj
          have hcb := (hmem (c • b)).choose_spec
          have h1 := (hmem b).choose_spec
          calc
            i.hom (hmem (c • b)).choose = c • b - s (p.hom (c • b)) := hcb
            _ = c • (b - s (p.hom b)) := by
              rw [_root_.map_smul, _root_.map_smul, smul_sub]
            _ = c • i.hom (hmem b).choose := by rw [h1]
            _ = i.hom (c • (hmem b).choose) := (_root_.map_smul i.hom _ _).symm
        · simp }
  refine LinearEquiv.ofBijective f ⟨fun b₁ b₂ hEq ↦ ?_, fun ⟨a, c⟩ ↦ ?_⟩
  · have hfst := congrArg Prod.fst hEq
    have hsnd := congrArg Prod.snd hEq
    dsimp [f] at hfst hsnd
    have h1 := (hmem b₁).choose_spec
    have h2 := (hmem b₂).choose_spec
    have hsub : b₁ - s (p.hom b₁) = b₂ - s (p.hom b₂) := by
      rw [← h1, ← h2, hfst]
    rw [hsnd] at hsub
    exact sub_left_inj.mp hsub
  · refine ⟨i.hom a + s c, ?_⟩
    have hp_ia : p.hom (i.hom a) = 0 := ConcreteCategory.congr_hom hip a
    ext
    · apply hinj
      simpa [f, hp_ia, hs] using (hmem (i.hom a + s c)).choose_spec
    · simp [f, hp_ia, hs]

@[simp]
lemma splitLinearEquivOfSection_snd {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    {i : A ⟶ B} {p : B ⟶ C} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (s : C →ₗ[R] B) (hs : ∀ c : C, p.hom (s c) = c) (b : B) :
    (splitLinearEquivOfSection hS s hs b).2 = p.hom b :=
  rfl

private lemma splitLinearEquivOfSection_fst_spec {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    {i : A ⟶ B} {p : B ⟶ C} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (s : C →ₗ[R] B) (hs : ∀ c : C, p.hom (s c) = c) (b : B) :
    i.hom (splitLinearEquivOfSection hS s hs b).1 = b - s (p.hom b) := by
  have hmem : ∃ a : A, i.hom a = b - s (p.hom b) := by
    have hker : LinearMap.range i.hom = LinearMap.ker p.hom :=
      (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hS.exact
    have : b - s (p.hom b) ∈ LinearMap.range i.hom := by
      rw [hker, LinearMap.mem_ker, map_sub, hs, sub_self]
    exact this
  exact hmem.choose_spec

lemma splitLinearEquivOfSection_comp_inl {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    {i : A ⟶ B} {p : B ⟶ C} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (s : C →ₗ[R] B) (hs : ∀ c : C, p.hom (s c) = c) :
    (splitLinearEquivOfSection hS s hs).toLinearMap.comp i.hom = LinearMap.inl R A C := by
  have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).mp hS.mono_f
  ext a
  · apply hinj
    have hp_ia : p.hom (i.hom a) = 0 := ConcreteCategory.congr_hom hip a
    change i.hom (splitLinearEquivOfSection hS s hs (i.hom a)).1 = i.hom a
    rw [splitLinearEquivOfSection_fst_spec, hp_ia, map_zero, sub_zero]
  · have hp_ia : p.hom (i.hom a) = 0 := ConcreteCategory.congr_hom hip a
    change (splitLinearEquivOfSection hS s hs (i.hom a)).2 = 0
    rw [splitLinearEquivOfSection_snd, hp_ia]

lemma splitLinearEquivOfSection_symm_inr {R : Type u} [CommRing R] {A B C : ModuleCat.{u} R}
    {i : A ⟶ B} {p : B ⟶ C} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (s : C →ₗ[R] B) (hs : ∀ c : C, p.hom (s c) = c) (c : C) :
    (splitLinearEquivOfSection hS s hs).symm (0, c) = s c := by
  have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).mp hS.mono_f
  apply (splitLinearEquivOfSection hS s hs).injective
  rw [LinearEquiv.apply_symm_apply]
  ext
  · apply hinj
    change i.hom 0 = i.hom (splitLinearEquivOfSection hS s hs (s c)).1
    rw [splitLinearEquivOfSection_fst_spec, hs, sub_self, map_zero]
  · change c = (splitLinearEquivOfSection hS s hs (s c)).2
    rw [splitLinearEquivOfSection_snd, hs]

end ModuleSplitting

section AffineExactness

variable {X : Scheme.{u}}

/-- The sections functor over an open `U` is additive. -/
instance sectionsFunctor_additive (U : X.Opens) : (sectionsFunctor U).Additive where
  map_add := rfl

/-- The unit of `TauCeti.SheafOfModules.sheafificationForgetAdjunction` agrees with the unit of
Mathlib's `PresheafOfModules.sheafificationAdjunction`. -/
theorem sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj) :
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf).unit.app P =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app P := by
  let R₀ := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let adj₁ := TauCeti.SheafOfModules.sheafificationForgetAdjunction X.sheaf
  let adj₂ := PresheafOfModules.sheafificationAdjunction (𝟙 R₀.obj)
  let L := PresheafOfModules.sheafification (𝟙 R₀.obj)
  let u₂ : P ⟶ (_root_.SheafOfModules.forget R₀).obj (L.obj P) := adj₂.unit.app P
  have hc : adj₁.counit.app (L.obj P) = adj₂.counit.app (L.obj P) :=
    (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app X.sheaf (L.obj P)).trans
      (TauCeti.SheafOfModules.sheafificationIso_hom _ (L.obj P))
  have h1 : adj₁.homEquiv P (L.obj P) (L.map u₂ ≫ adj₁.counit.app (L.obj P)) =
      adj₁.unit.app P := by
    rw [hc]
    have htri : L.map u₂ ≫ adj₂.counit.app (L.obj P) = 𝟙 (L.obj P) :=
      adj₂.left_triangle_components P
    rw [htri]
    refine (adj₁.homEquiv_unit P (L.obj P) (𝟙 (L.obj P))).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have h2 : adj₁.homEquiv P (L.obj P) (L.map u₂ ≫ adj₁.counit.app (L.obj P)) = u₂ := by
    rw [adj₁.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
    erw [← adj₁.unit.naturality u₂]
    rw [Category.assoc, adj₁.right_triangle_components (L.obj P)]
    exact Category.comp_id _
  exact h1.symm.trans h2

/-- On an affine open `U`, `sectionsFunctor U` preserves short exact sequences of quasi-coherent
module sheaves. -/
theorem shortExact_sectionsFunctor_of_shortExact {U : X.Opens} (hU : IsAffineOpen U)
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (S.map (sectionsFunctor U)).ShortExact := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : (moduleSpecΓFunctor (R := Γ(X, U))).Additive :=
    (moduleSpecΓFunctor (R := Γ(X, U))).additive_of_preserves_binary_products
  have : (S.map (restrictFunctor hU.fromSpec)).X₂.IsQuasicoherent :=
    inferInstanceAs ((restrictFunctor hU.fromSpec).obj S.X₂).IsQuasicoherent
  have : (S.map (restrictFunctor hU.fromSpec)).X₃.IsQuasicoherent :=
    inferInstanceAs ((restrictFunctor hU.fromSpec).obj S.X₃).IsQuasicoherent
  have hR : (S.map (restrictFunctor hU.fromSpec)).ShortExact :=
    hS.map_of_exact (restrictFunctor hU.fromSpec)
  have hΓ : ((S.map (restrictFunctor hU.fromSpec)).map moduleSpecΓFunctor).ShortExact :=
    shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hR
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.mapNatIso S hU.restrictFromSpecCompModuleSpecΓFunctorIso) hΓ

/-- On `Spec R`, a short complex of quasi-coherent sheaves is short exact if and only if its
image under `moduleSpecΓFunctor` is short exact. -/
theorem shortExact_iff_map_moduleSpecΓFunctor {R : CommRingCat.{u}}
    {S : ShortComplex (Spec R).Modules}
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    S.ShortExact ↔ (S.map (moduleSpecΓFunctor (R := R))).ShortExact := by
  have : (moduleSpecΓFunctor (R := R)).Additive :=
    (moduleSpecΓFunctor (R := R)).additive_of_preserves_binary_products
  refine ⟨fun hS ↦ shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS, fun hΓ ↦ ?_⟩
  have hT : ((S.map (moduleSpecΓFunctor (R := R))).map (tilde.functor R)).ShortExact :=
    hΓ.map_of_exact (tilde.functor R)
  have e : (S.map (moduleSpecΓFunctor (R := R))).map (tilde.functor R) ≅ S :=
    ShortComplex.isoMk
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ S.X₁)
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent S.X₁))
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ S.X₂)
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent S.X₂))
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ S.X₃)
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent S.X₃))
      ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality S.f).symm
      ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality S.g).symm
  exact ShortComplex.shortExact_of_iso e hT

/-- Exactness of a short complex of quasi-coherent sheaves is detected on an affine open
neighborhood of every point via `sectionsFunctor`. -/
theorem shortExact_of_forall_sectionsFunctor {S : ShortComplex X.Modules}
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      (S.map (sectionsFunctor U)).ShortExact) :
    S.ShortExact := by
  choose U hxU hU hS using h
  have hsup : iSup U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  refine (shortExact_iff_of_iSup_eq_top U hsup S).mpr fun x ↦ ?_
  have : IsOpenImmersion (hU x).fromSpec := (hU x).isOpenImmersion_fromSpec
  have : (moduleSpecΓFunctor (R := Γ(X, U x))).Additive :=
    (moduleSpecΓFunctor (R := Γ(X, U x))).additive_of_preserves_binary_products
  have : (S.map (restrictFunctor (hU x).fromSpec)).X₁.IsQuasicoherent :=
    inferInstanceAs ((restrictFunctor (hU x).fromSpec).obj S.X₁).IsQuasicoherent
  have : (S.map (restrictFunctor (hU x).fromSpec)).X₂.IsQuasicoherent :=
    inferInstanceAs ((restrictFunctor (hU x).fromSpec).obj S.X₂).IsQuasicoherent
  have : (S.map (restrictFunctor (hU x).fromSpec)).X₃.IsQuasicoherent :=
    inferInstanceAs ((restrictFunctor (hU x).fromSpec).obj S.X₃).IsQuasicoherent
  have hΓ : ((S.map (restrictFunctor (hU x).fromSpec)).map moduleSpecΓFunctor).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.mapNatIso S (hU x).restrictFromSpecCompModuleSpecΓFunctorIso).symm (hS x)
  have hSpec : (S.map (restrictFunctor (hU x).fromSpec)).ShortExact :=
    shortExact_iff_map_moduleSpecΓFunctor.mpr hΓ
  let eFun : restrictFunctor (U x).ι ⋙ restrictFunctor (hU x).isoSpec.inv ≅
      restrictFunctor (hU x).fromSpec :=
    (restrictFunctorComp (hU x).isoSpec.inv (U x).ι).symm
  have hU_eIso : ((S.map (restrictFunctor (U x).ι)).map
      (restrictFunctor (hU x).isoSpec.inv)).ShortExact :=
    ShortComplex.shortExact_of_iso (ShortComplex.mapNatIso S eFun).symm hSpec
  have hU_id : ((S.map (restrictFunctor (U x).ι)).map
      (restrictFunctor (hU x).isoSpec.inv ⋙ restrictFunctor (hU x).isoSpec.hom)).ShortExact :=
    hU_eIso.map_of_exact (restrictFunctor (hU x).isoSpec.hom)
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.mapNatIso (S.map (restrictFunctor (U x).ι))
      (restrictFunctorInvCompHomIso (hU x).isoSpec)) hU_id

/-- A quasi-coherent sheaf is zero if its sections vanish on an affine open neighborhood of every
point. -/
theorem isZero_of_forall_sectionsFunctor {M : X.Modules} [M.IsQuasicoherent]
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      IsZero ((sectionsFunctor U).obj M)) :
    IsZero M := by
  choose U hxU hU hzero using h
  have hsup : iSup U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  refine (isZero_iff_of_iSup_eq_top U hsup M).mpr fun x ↦ ?_
  have : IsOpenImmersion (hU x).fromSpec := (hU x).isOpenImmersion_fromSpec
  have hΓ : IsZero (moduleSpecΓFunctor.obj ((restrictFunctor (hU x).fromSpec).obj M)) :=
    (hzero x).of_iso ((hU x).restrictFromSpecCompModuleSpecΓFunctorIso.app M)
  have hT : IsZero (tilde (moduleSpecΓFunctor.obj ((restrictFunctor (hU x).fromSpec).obj M))) :=
    (tilde.functor Γ(X, U x)).map_isZero hΓ
  have : ((restrictFunctor (hU x).fromSpec).obj M).IsQuasicoherent := inferInstance
  have hSpec : IsZero ((restrictFunctor (hU x).fromSpec).obj M) :=
    hT.of_iso (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ _)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _)).symm
  have hU_eIso : IsZero ((restrictFunctor (hU x).isoSpec.inv).obj (M.restrict (U x).ι)) :=
    hSpec.of_iso ((restrictFunctorComp (hU x).isoSpec.inv (U x).ι).app M).symm
  have hU_id : IsZero ((restrictFunctor (hU x).isoSpec.hom).obj
      ((restrictFunctor (hU x).isoSpec.inv).obj (M.restrict (U x).ι))) :=
    (restrictFunctor (hU x).isoSpec.hom).map_isZero hU_eIso
  exact hU_id.of_iso ((restrictFunctorInvCompHomIso (hU x).isoSpec).app (M.restrict (U x).ι)).symm

/-- A morphism of quasi-coherent sheaves is a monomorphism if it is injective on sections over an
affine open neighborhood of every point. -/
theorem mono_of_forall_sectionsFunctor {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      Mono ((sectionsFunctor U).map f)) :
    Mono f := by
  have hz : IsZero (kernel f) := by
    refine isZero_of_forall_sectionsFunctor fun x ↦ ?_
    obtain ⟨U, hxU, hU, hmono⟩ := h x
    refine ⟨U, hxU, hU, ?_⟩
    let S : ShortComplex X.Modules :=
      ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f)) (cokernel.condition _)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance
    have hS_U := shortExact_sectionsFunctor_of_shortExact hU hS
    have hcomp : (sectionsFunctor U).map (kernel.ι f) ≫ (sectionsFunctor U).map f = 0 := by
      rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
    have hzero_k : (sectionsFunctor U).map (kernel.ι f) = 0 := by
      rw [← cancel_mono ((sectionsFunctor U).map f), hcomp, zero_comp]
    have hmono_U : Mono ((sectionsFunctor U).map (kernel.ι f)) := hS_U.mono_f
    exact Limits.IsZero.of_mono_eq_zero _ hzero_k
  exact Preadditive.mono_of_isZero_kernel' _ (kernelIsKernel f) hz

/-- A morphism of quasi-coherent sheaves is an epimorphism if it is surjective on sections over an
affine open neighborhood of every point. -/
theorem epi_of_forall_sectionsFunctor {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      Epi ((sectionsFunctor U).map f)) :
    Epi f := by
  have hz : IsZero (cokernel f) := by
    refine isZero_of_forall_sectionsFunctor fun x ↦ ?_
    obtain ⟨U, hxU, hU, hepi⟩ := h x
    refine ⟨U, hxU, hU, ?_⟩
    have hcond : image.ι f ≫ cokernel.π f = 0 := by
      rw [← cancel_epi (factorThruImage f), image.fac_assoc, cokernel.condition, comp_zero]
    let S : ShortComplex X.Modules := ShortComplex.mk (image.ι f) (cokernel.π f) hcond
    have hcok : IsColimit (CokernelCofork.ofπ (cokernel.π f) hcond) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun w hw ↦ cokernel.desc f w (by rw [← image.fac f, Category.assoc, hw, comp_zero]))
        (fun w hw ↦ cokernel.π_desc f w _)
        (fun w hw m hm ↦ by
          rw [← cancel_epi (cokernel.π f), hm, cokernel.π_desc])
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ hcok) inferInstance inferInstance
    have hS_U := shortExact_sectionsFunctor_of_shortExact hU hS
    have hcomp : (sectionsFunctor U).map f ≫ (sectionsFunctor U).map (cokernel.π f) = 0 := by
      rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
    have hzero_c : (sectionsFunctor U).map (cokernel.π f) = 0 := by
      rw [← cancel_epi ((sectionsFunctor U).map f), hcomp, comp_zero]
    have hepi_U : Epi ((sectionsFunctor U).map (cokernel.π f)) := hS_U.epi_g
    exact Limits.IsZero.of_epi_eq_zero _ hzero_c
  exact Preadditive.epi_of_isZero_cokernel' _ (cokernelIsCokernel f) hz

/-- A morphism of quasi-coherent sheaves is an isomorphism if it induces an isomorphism on sections
over an affine open neighborhood of every point. -/
theorem isIso_of_forall_sectionsFunctor {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      IsIso ((sectionsFunctor U).map f)) :
    IsIso f := by
  have : Mono f := mono_of_forall_sectionsFunctor f fun x ↦ by
    obtain ⟨U, hxU, hU, _⟩ := h x
    exact ⟨U, hxU, hU, inferInstance⟩
  have : Epi f := epi_of_forall_sectionsFunctor f fun x ↦ by
    obtain ⟨U, hxU, hU, _⟩ := h x
    exact ⟨U, hxU, hU, inferInstance⟩
  exact isIso_of_mono_of_epi f

/-- On an affine open `U`, `sectionsFunctor U` preserves monomorphisms between quasi-coherent
sheaves. -/
theorem mono_sectionsFunctor_of_mono {U : X.Opens} (hU : IsAffineOpen U)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Mono f] :
    Mono ((sectionsFunctor U).map f) := by
  let S : ShortComplex X.Modules :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)) inferInstance inferInstance
  exact (shortExact_sectionsFunctor_of_shortExact hU hS).mono_f

/-- On an affine open `U`, `sectionsFunctor U` preserves epimorphisms between quasi-coherent
sheaves. -/
theorem epi_sectionsFunctor_of_epi {U : X.Opens} (hU : IsAffineOpen U)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f] :
    Epi ((sectionsFunctor U).map f) := by
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) inferInstance inferInstance
  exact (shortExact_sectionsFunctor_of_shortExact hU hS).epi_g

/-- On an affine open `U`, the lax monoidal comparison
`μ (sectionsFunctor U) M N : Γ(M, U) ⊗ Γ(N, U) ⟶ Γ(M ⊗ N, U)` is an isomorphism for
quasi-coherent `M` and `N`. -/
theorem isIso_sectionsFunctor_μ {U : X.Opens} (hU : IsAffineOpen U)
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) M N) := by
  let R₀ := TauCeti.SheafOfModules.ringCatSheaf X.sheaf
  let M' : _root_.SheafOfModules R₀ := M
  let N' : _root_.SheafOfModules R₀ := N
  let P : PresheafOfModules R₀.obj := M'.val ⊗ N'.val
  let φ : P ⟶ (M' ⊗ N').val :=
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget R₀) M' N'
  let η : P ⟶ ((PresheafOfModules.sheafification (𝟙 R₀.obj)).obj P).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R₀.obj)).unit.app P
  let ψ : ((PresheafOfModules.sheafification (𝟙 R₀.obj)).obj P).val ⟶ (M' ⊗ N').val :=
    (_root_.SheafOfModules.forget R₀).map (M'.tensorUnderlyingIso N').inv
  have hφ_eq : φ = η ≫ ψ := by
    dsimp only [φ, η, ψ, P]
    rw [TauCeti.SheafOfModules.forget_μ X.sheaf M' N', sheafificationForgetAdjunction_unit_app]
    rfl
  let J := Opens.grothendieckTopology X
  let F := PresheafOfModules.toPresheaf R₀.obj
  have : Presheaf.IsLocallyInjective J (F.map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R₀.obj) P).symm ▸
      Presheaf.isLocallyInjective_toSheafify' (J := J) P.presheaf
  have : Presheaf.IsLocallySurjective J (F.map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R₀.obj) P).symm ▸
      Presheaf.isLocallySurjective_toSheafify' (J := J) P.presheaf
  have : IsIso ψ := Functor.map_isIso (_root_.SheafOfModules.forget R₀) _
  have : IsIso (F.map ψ) := Functor.map_isIso F ψ
  have hinj : Presheaf.IsLocallyInjective J (F.map φ) := by
    rw [hφ_eq, Functor.map_comp]
    exact Presheaf.isLocallyInjective_comp J (F.map η) (F.map ψ)
  have hsurj : Presheaf.IsLocallySurjective J (F.map φ) := by
    rw [hφ_eq, Functor.map_comp]
    exact Presheaf.isLocallySurjective_comp J (F.map η) (F.map ψ)
  let φ₀ : (M.val ⊗ N.val : PresheafOfModulesOfCommRing X.presheaf) ⟶ (M ⊗ N).val := φ
  have : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map φ₀) := hinj
  have : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (X.presheaf ⋙ forget₂ CommRingCat RingCat)).map φ₀) := hsurj
  have hbij : Function.Bijective (φ.app (op U)) := by
    refine hU.bijective_app_of_isLocalizedModule (M := M ⊗ N) φ₀ fun f ↦ ?_
    let A := Γ(X, U)
    let B := Γ(X, X.basicOpen f)
    let i : X.basicOpen f ⟶ U := homOfLE (X.basicOpen_le f)
    let : Algebra A B := (X.presheaf.map i.op).hom.toAlgebra
    let : IsLocalization (.powers f) B := hU.isLocalization_basicOpen f
    let M₀ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)
    let N₀ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) N.val (op U)
    let M₁ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op (X.basicOpen f))
    let N₁ := PresheafOfModulesOfCommRing.obj (R := X.presheaf) N.val (op (X.basicOpen f))
    let M₁A : Module A M₁ := Module.compHom M₁ (algebraMap A B)
    let N₁A : Module A N₁ := Module.compHom N₁ (algebraMap A B)
    let : @IsScalarTower A B M₁ _ M₁.isModule.toSMul M₁A.toSMul :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let : @IsScalarTower A B N₁ _ N₁.isModule.toSMul N₁A.toSMul :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let rM : M₀ →ₗ[A] M₁ :=
      (PresheafOfModulesOfCommRing.map (R := X.presheaf) M.val i.op).hom
    let rN : N₀ →ₗ[A] N₁ :=
      (PresheafOfModulesOfCommRing.map (R := X.presheaf) N.val i.op).hom
    have hrM : rM = M.basicOpenRestrict f := by
      ext m; exact (M.basicOpenRestrict_apply f m).symm
    have hrN : rN = N.basicOpenRestrict f := by
      ext n; exact (N.basicOpenRestrict_apply f n).symm
    let : IsLocalizedModule (.powers f) rM :=
      hrM.symm ▸ M.isLocalizedModule_basicOpenRestrict hU f
    let : IsLocalizedModule (.powers f) rN :=
      hrN.symm ▸ N.isLocalizedModule_basicOpenRestrict hU f
    let eT : (M₁ ⊗[A] N₁) ≃ₗ[A] (M₁ ⊗[B] N₁) :=
      (IsLocalization.moduleTensorEquiv (R := A) (S := Submonoid.powers f) (A := B)
        (M₁ := M₁) (M₂ := N₁)).symm.restrictScalars A
    have hcomp :
        ((M.val ⊗ N.val : PresheafOfModulesOfCommRing X.presheaf).map i.op).hom =
          eT.toLinearMap.comp (TensorProduct.map rM rN) := by
      apply TensorProduct.ext'
      intro m n
      change ((M.val ⊗ N.val : PresheafOfModulesOfCommRing X.presheaf).map i.op) (m ⊗ₜ[A] n) = _
      erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
    rw [hcomp]
    exact IsLocalizedModule.of_linearEquiv (.powers f) (TensorProduct.map rM rN) eT
  exact (ConcreteCategory.isIso_iff_bijective
    (Functor.LaxMonoidal.μ (sectionsFunctor U) M N)).mpr hbij

end AffineExactness

section VectorBundleExactness

variable {X : Scheme.{u}}

/-- Given generating sections trivializing `E` over an affine open `U` containing `x`, produce a
basis of `Γ(E, U)` indexed by `Fin (E.rank x)`. -/
private def basisOfGeneratingSections (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    (σ : (E.obj.over U).GeneratingSections) [IsIso σ.π] (hI : Finite σ.I) :
    Module.Basis (Fin (E.rank x)) Γ(X, U) ((sectionsFunctor U).obj E.obj) :=
  let _ : Fintype σ.I := Fintype.ofFinite σ.I
  have hcard : Nat.card σ.I = E.rank x := (E.rank_apply_eq_natCard hxU σ).symm
  let eFin : σ.I ≃ Fin (E.rank x) :=
    (Finite.equivFin σ.I).trans (finCongr (by rw [← hcard, Nat.card_eq_fintype_card]))
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let R : CommRingCat.{u} := Γ(X, U)
  let eOver : E.obj.over U ≅ _root_.SheafOfModules.free σ.I := (asIso σ.π).symm
  let eU : (restrictFunctor U.ι).obj E.obj ≅ _root_.SheafOfModules.free σ.I :=
    Scheme.Modules.restrictIsoFreeOfOverIsoFree E.obj U eOver
  let eSpec : (restrictFunctor hU.fromSpec).obj E.obj ≅
      _root_.SheafOfModules.free (R := (Spec R).ringCatSheaf) σ.I :=
    (restrictFunctorComp hU.isoSpec.inv U.ι).app E.obj ≪≫
      (restrictFunctor hU.isoSpec.inv).mapIso eU ≪≫
      Scheme.Modules.restrictFreeIso hU.isoSpec.inv σ.I
  let eFinsupp : (restrictFunctor hU.fromSpec).obj E.obj ≅ tilde (ModuleCat.of R (σ.I →₀ R)) :=
    eSpec ≪≫ (tildeFinsupp (R := R) σ.I).symm
  let eΓ : moduleSpecΓFunctor.obj ((restrictFunctor hU.fromSpec).obj E.obj) ≅
      ModuleCat.of R (σ.I →₀ R) :=
    (moduleSpecΓFunctor (R := R)).mapIso eFinsupp ≪≫
      (tilde.isoTop (R := R) (ModuleCat.of R (σ.I →₀ R))).symm
  let eSec : ((sectionsFunctor U).obj E.obj) ≃ₗ[R] (σ.I →₀ R) :=
    ((hU.restrictFromSpecCompModuleSpecΓFunctorIso.app E.obj).symm ≪≫ eΓ).toLinearEquiv
  ((Finsupp.basisSingleOne : Module.Basis σ.I R (σ.I →₀ R)).map eSec.symm).reindex eFin

/-- Every finite locally free sheaf is locally free on an affine open neighborhood of each point,
with global sections over that affine open carrying a basis of size `E.rank x`. -/
theorem exists_affineOpen_basis (E : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      Nonempty (Module.Basis (Fin (E.rank x)) Γ(X, U) ((sectionsFunctor U).obj E.obj)) := by
  obtain ⟨V, hxV, σ, hσ, hI⟩ := E.exists_generatingSections x
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, hUV⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open hxV V.isOpen
  have hU : IsAffineOpen U := hU
  have hUV' : U ≤ V := hUV
  have : σ.IsFiniteType := ⟨hI⟩
  let σ' := σ.restrict (homOfLE hUV')
  have : IsIso σ'.π := SheafOfModules.GeneratingSections.isIso_restrict_π σ (homOfLE hUV')
  have hI' : Finite σ'.I :=
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ (homOfLE hUV')).finite
  exact ⟨U, hxU, hU, ⟨basisOfGeneratingSections E hU hxU σ' hI'⟩⟩

/-- Any two finite locally free sheaves are simultaneously free on a common affine open
neighborhood of each point. -/
theorem exists_affineOpen_basis_two (E₁ E₂ : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      Nonempty (Module.Basis (Fin (E₁.rank x)) Γ(X, U) ((sectionsFunctor U).obj E₁.obj)) ∧
      Nonempty (Module.Basis (Fin (E₂.rank x)) Γ(X, U) ((sectionsFunctor U).obj E₂.obj)) := by
  obtain ⟨V₁, hxV₁, σ₁, hσ₁, hI₁⟩ := E₁.exists_generatingSections x
  obtain ⟨V₂, hxV₂, σ₂, hσ₂, hI₂⟩ := E₂.exists_generatingSections x
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, hUV⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open
      (Set.mem_inter hxV₁ hxV₂) (V₁.isOpen.inter V₂.isOpen)
  have hU : IsAffineOpen U := hU
  have hUV₁ : U ≤ V₁ := fun _ hy ↦ (hUV hy).1
  have hUV₂ : U ≤ V₂ := fun _ hy ↦ (hUV hy).2
  have : σ₁.IsFiniteType := ⟨hI₁⟩
  have : σ₂.IsFiniteType := ⟨hI₂⟩
  let σ₁' := σ₁.restrict (homOfLE hUV₁)
  let σ₂' := σ₂.restrict (homOfLE hUV₂)
  have : IsIso σ₁'.π := SheafOfModules.GeneratingSections.isIso_restrict_π σ₁ (homOfLE hUV₁)
  have : IsIso σ₂'.π := SheafOfModules.GeneratingSections.isIso_restrict_π σ₂ (homOfLE hUV₂)
  have hI₁' : Finite σ₁'.I :=
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ₁ (homOfLE hUV₁)).finite
  have hI₂' : Finite σ₂'.I :=
    (SheafOfModules.GeneratingSections.isFiniteType_restrict σ₂ (homOfLE hUV₂)).finite
  exact ⟨U, hxU, hU,
    ⟨basisOfGeneratingSections E₁ hU hxU σ₁' hI₁'⟩,
    ⟨basisOfGeneratingSections E₂ hU hxU σ₂' hI₂'⟩⟩

/-- Every rank-one finite locally free sheaf is trivial on an affine open neighborhood of each
point: its sections over that affine open are linearly equivalent to the coordinate ring. -/
theorem exists_affineOpen_trivial_of_rank_one (L : FiniteLocallyFreeSheaf X)
    (hL : ∀ x : X, L.rank x = 1) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      Nonempty (((sectionsFunctor U).obj L.obj) ≃ₗ[Γ(X, U)] Γ(X, U)) := by
  obtain ⟨U, hxU, hU, ⟨b⟩⟩ := exists_affineOpen_basis L x
  let b1 : Module.Basis (Fin 1) Γ(X, U) ((sectionsFunctor U).obj L.obj) :=
    b.reindex (finCongr (hL x))
  exact ⟨U, hxU, hU, ⟨b1.equivFun.trans (LinearEquiv.funUnique (Fin 1) Γ(X, U) Γ(X, U))⟩⟩

/-- On any affine open `U`, the sections of a finite locally free sheaf form a finitely generated
projective `Γ(X, U)`-module. -/
theorem finite_projective_sectionsFunctor (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) ((sectionsFunctor U).obj E.obj) ∧
      Module.Projective Γ(X, U) ((sectionsFunctor U).obj E.obj) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let E' : FiniteLocallyFreeSheaf (Spec Γ(X, U)) :=
    (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E
  obtain ⟨hfin, hproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E'
  let e : moduleSpecΓFunctor.obj E'.obj ≃ₗ[Γ(X, U)] (sectionsFunctor U).obj E.obj :=
    (moduleSpecΓFunctor.mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E) ≪≫
          (restrictFunctorIsoPullback hU.fromSpec).symm.app E.obj) ≪≫
      hU.restrictFromSpecCompModuleSpecΓFunctorIso.app E.obj).toLinearEquiv
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

/-- The kernel of an epimorphism between finite locally free sheaves is finite locally free. -/
theorem isFiniteLocallyFree_kernel_of_epi {E F : FiniteLocallyFreeSheaf X} (p : E.obj ⟶ F.obj)
    [Epi p] : Scheme.Modules.isFiniteLocallyFree X (kernel p) := by
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover]
  intro i
  let f := X.affineCover.f i
  have : IsOpenImmersion f := inferInstance
  let R := Γ(X.affineCover.X i, ⊤)
  let eSpec : X.affineCover.X i ≅ Spec R := (X.affineCover.X i).isoSpec
  let f' : Spec R ⟶ X := eSpec.inv ≫ f
  have : IsOpenImmersion f' := inferInstance
  let E' : FiniteLocallyFreeSheaf (Spec R) := (FiniteLocallyFreeSheaf.pullback f').obj E
  let F' : FiniteLocallyFreeSheaf (Spec R) := (FiniteLocallyFreeSheaf.pullback f').obj F
  let p' : E'.obj ⟶ F'.obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f' E) ≫
      (Scheme.Modules.pullback f').map p ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f' F).symm
  have : Epi ((Scheme.Modules.pullback f').map p) := inferInstance
  have : Epi p' := epi_comp _ _
  have hKiso : (Scheme.Modules.pullback f').obj (kernel p) ≅ kernel p' := by
    refine PreservesKernel.iso (Scheme.Modules.pullback f') p ≪≫ ?_
    exact Limits.kernel.mapIso _ _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f' E).symm)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f' F).symm) (by simp [p'])
  have hflfSpec : Scheme.Modules.isFiniteLocallyFree (Spec R) (kernel p') := by
    have : (moduleSpecΓFunctor (R := R)).Additive :=
      (moduleSpecΓFunctor (R := R)).additive_of_preserves_binary_products
    let S : ShortComplex (Spec R).Modules := ShortComplex.mk (kernel.ι p') p' (kernel.condition p')
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p')) inferInstance inferInstance
    have hΓ : (S.map moduleSpecΓFunctor).ShortExact :=
      shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS
    obtain ⟨_, hprojF⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ F'
    obtain ⟨hfinE, hprojE⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E'
    have hsurj : Function.Surjective ((moduleSpecΓFunctor.map p').hom) :=
      (ModuleCat.epi_iff_surjective _).mp hΓ.epi_g
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (moduleSpecΓFunctor.map p').hom
      LinearMap.id hsurj
    let eSplit := splitLinearEquivOfSection hΓ s (fun c ↦ LinearMap.congr_fun hs c)
    let r : moduleSpecΓFunctor.obj E'.obj →ₗ[R] moduleSpecΓFunctor.obj (kernel p') :=
      (LinearMap.fst R _ _).comp eSplit.toLinearMap
    have hr : r.comp (moduleSpecΓFunctor.map (kernel.ι p')).hom = LinearMap.id := by
      rw [LinearMap.comp_assoc, splitLinearEquivOfSection_comp_inl, LinearMap.fst_comp_inl]
    have hfinK : Module.Finite R (moduleSpecΓFunctor.obj (kernel p')) :=
      Module.Finite.of_surjective r fun x ↦ ⟨(moduleSpecΓFunctor.map (kernel.ι p')).hom x,
        LinearMap.congr_fun hr x⟩
    have hprojK : Module.Projective R (moduleSpecΓFunctor.obj (kernel p')) :=
      Module.Projective.of_split (moduleSpecΓFunctor.map (kernel.ι p')).hom r hr
    have htilde : Scheme.Modules.isFiniteLocallyFree (Spec R)
        (tilde (moduleSpecΓFunctor.obj (kernel p'))) :=
      (isFiniteLocallyFree_tilde_iff _).mpr ⟨hfinK, hprojK⟩
    have : (kernel p').IsQuasicoherent := inferInstance
    exact (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (kernel p'))
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (kernel p'))) htilde
  have hflfPull : Scheme.Modules.isFiniteLocallyFree (Spec R)
      ((Scheme.Modules.pullback f').obj (kernel p)) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso hKiso.symm hflfSpec
  have : ((Scheme.Modules.pullback f').obj (kernel p)).IsLocallyFree := hflfPull.1
  have : ((Scheme.Modules.pullback f').obj (kernel p)).IsFinitePresentation := hflfPull.2
  have hflfBack : Scheme.Modules.isFiniteLocallyFree (X.affineCover.X i)
      ((Scheme.Modules.pullback eSpec.hom).obj
        ((Scheme.Modules.pullback f').obj (kernel p))) :=
    ⟨Scheme.Modules.isLocallyFree_pullback eSpec.hom _,
      Scheme.Modules.isFinitePresentation_pullback eSpec.hom _⟩
  let eBack : (Scheme.Modules.pullback eSpec.hom).obj
        ((Scheme.Modules.pullback f').obj (kernel p)) ≅
      (Scheme.Modules.pullback f).obj (kernel p) :=
    (Scheme.Modules.pullbackComp eSpec.hom f').app (kernel p) ≪≫
      (Scheme.Modules.pullbackCongr (show eSpec.hom ≫ f' = f by simp [f'])).app (kernel p)
  exact (Scheme.Modules.isFiniteLocallyFree (X.affineCover.X i)).prop_of_iso eBack hflfBack

/-- On `Spec R`, any short exact sequence `0 → A → B → C → 0` of quasi-coherent sheaves whose
right term `C` is finite locally free splits in `(Spec R).Modules`. -/
private theorem exists_splitting_of_shortExact_spec {R : CommRingCat.{u}}
    {A B : (Spec R).Modules} [B.IsQuasicoherent] (C : FiniteLocallyFreeSheaf (Spec R))
    {i : A ⟶ B} {p : B ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    Nonempty (ShortComplex.Splitting (ShortComplex.mk i p hip)) := by
  have : (moduleSpecΓFunctor (R := R)).Additive :=
    (moduleSpecΓFunctor (R := R)).additive_of_preserves_binary_products
  let S := ShortComplex.mk i p hip
  have hΓ : (S.map (moduleSpecΓFunctor (R := R))).ShortExact :=
    shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hS
  obtain ⟨_, hprojC⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ C
  have hsurj : Function.Surjective ((moduleSpecΓFunctor.map p).hom) :=
    (ModuleCat.epi_iff_surjective _).mp hΓ.epi_g
  obtain ⟨sLin, hsLin⟩ := Module.projective_lifting_property (moduleSpecΓFunctor.map p).hom
    LinearMap.id hsurj
  let sΓ : (moduleSpecΓFunctor (R := R)).obj C.obj ⟶ (moduleSpecΓFunctor (R := R)).obj B :=
    ConcreteCategory.ofHom (C := ModuleCat R) sLin
  have hsΓ : sΓ ≫ (moduleSpecΓFunctor (R := R)).map p = 𝟙 _ := by
    ext x
    exact LinearMap.congr_fun hsLin x
  let T := tilde.functor R
  let eB : T.obj (moduleSpecΓFunctor.obj B) ≅ B :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ B)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent B)
  let eC : T.obj (moduleSpecΓFunctor.obj C.obj) ≅ C.obj :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ C.obj)
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent C.obj)
  let s : C.obj ⟶ B := eC.inv ≫ T.map sΓ ≫ eB.hom
  have hs : s ≫ p = 𝟙 C.obj := by
    calc
      s ≫ p = eC.inv ≫ T.map sΓ ≫ (eB.hom ≫ p) := by
        dsimp only [s]
        rw [Category.assoc, Category.assoc]
      _ = eC.inv ≫ T.map sΓ ≫ (T.map (moduleSpecΓFunctor.map p) ≫ eC.hom) := by
        congr 2
        exact ((Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality p).symm
      _ = eC.inv ≫ T.map (sΓ ≫ moduleSpecΓFunctor.map p) ≫ eC.hom := by
        rw [T.map_comp, Category.assoc]
      _ = 𝟙 C.obj := by rw [hsΓ, T.map_id, Category.id_comp, Iso.inv_hom_id]
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩

/-- Ranks are additive in short exact sequences of finite locally free sheaves. -/
theorem rank_shortExact {A B C : FiniteLocallyFreeSheaf X}
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (x : X) :
    B.rank x = A.rank x + C.rank x := by
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, _⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top x) isOpen_univ
  have hU : IsAffineOpen U := hU
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let xU : U.toScheme := ⟨x, hxU⟩
  let y : Spec Γ(X, U) := hU.isoSpec.hom xU
  have hy : hU.fromSpec y = x := by
    change ((hU.isoSpec.inv ≫ U.ι) (hU.isoSpec.hom xU)) = x
    rw [Scheme.Hom.comp_apply]
    have hinv : hU.isoSpec.inv (hU.isoSpec.hom xU) = xU := by
      have h : (hU.isoSpec.hom ≫ hU.isoSpec.inv) xU = (𝟙 U.toScheme) xU := by
        rw [hU.isoSpec.hom_inv_id]
      rw [Scheme.Hom.comp_apply] at h
      exact h
    rw [hinv]
    rfl
  let A' : FiniteLocallyFreeSheaf (Spec Γ(X, U)) :=
    (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj A
  let B' : FiniteLocallyFreeSheaf (Spec Γ(X, U)) :=
    (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj B
  let C' : FiniteLocallyFreeSheaf (Spec Γ(X, U)) :=
    (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj C
  let S := ShortComplex.mk i p hip
  have hSR : (S.map (restrictFunctor hU.fromSpec)).ShortExact :=
    hS.map_of_exact (restrictFunctor hU.fromSpec)
  have hSP : (S.map (Scheme.Modules.pullback hU.fromSpec)).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.mapNatIso S (restrictFunctorIsoPullback hU.fromSpec)) hSR
  let i' : A'.obj ⟶ B'.obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec A) ≫
      (Scheme.Modules.pullback hU.fromSpec).map i ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec B).symm
  let p' : B'.obj ⟶ C'.obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec B) ≫
      (Scheme.Modules.pullback hU.fromSpec).map p ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec C).symm
  have hip' : i' ≫ p' = 0 := by
    simp [i', p', ← Functor.map_comp_assoc, hip]
  let S' : ShortComplex (Spec Γ(X, U)).Modules := ShortComplex.mk i' p' hip'
  let eS : S.map (Scheme.Modules.pullback hU.fromSpec) ≅ S' :=
    ShortComplex.isoMk
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec A).symm)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec B).symm)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec C).symm)
      (by dsimp [S, S', i']; simp) (by dsimp [S, S', p']; simp)
  have hSP' : S'.ShortExact := ShortComplex.shortExact_of_iso eS hSP
  obtain ⟨spl⟩ := exists_splitting_of_shortExact_spec C' hSP'
  have : PreservesBinaryBiproducts
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U)))) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  let eB : B'.obj ≅ (A' ⊞ C').obj :=
    spl.isoBinaryBiproduct ≪≫
      ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U)))).mapBiprod A' C').symm
  have hrank := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso eB) y
  rw [FiniteLocallyFreeSheaf.rank_biprod_apply, FiniteLocallyFreeSheaf.rank_pullback_apply,
    FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_pullback_apply,
    hy] at hrank
  exact hrank

private lemma pre_zero_app {A B Z : X.Modules} :
    (MonoidalClosed.pre (0 : B ⟶ A)).app Z = 0 := by
  have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
  apply MonoidalClosed.uncurry_injective
  simp

private lemma pre_add_app {A B Z : X.Modules} (f g : B ⟶ A) :
    (MonoidalClosed.pre (f + g)).app Z =
      (MonoidalClosed.pre f).app Z + (MonoidalClosed.pre g).app Z := by
  have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    ← MonoidalClosed.uncurry_pre, ← MonoidalClosed.uncurry_pre]
  simp [MonoidalClosed.uncurry_eq]

/-- Dualizing a short exact sequence of finite locally free sheaves yields a short exact
sequence. -/
theorem shortExact_dual_of_shortExact {A B C : FiniteLocallyFreeSheaf X}
    {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    (ShortComplex.mk
      ((MonoidalClosed.pre p).app (𝟙_ X.Modules))
      ((MonoidalClosed.pre i).app (𝟙_ X.Modules))
      (by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hip, pre_zero_app])).ShortExact := by
  have hzero : (MonoidalClosed.pre p).app (𝟙_ X.Modules) ≫
      (MonoidalClosed.pre i).app (𝟙_ X.Modules) = 0 := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hip, pre_zero_app]
  let D : ShortComplex X.Modules := ShortComplex.mk
    ((MonoidalClosed.pre p).app (𝟙_ X.Modules))
    ((MonoidalClosed.pre i).app (𝟙_ X.Modules)) hzero
  have hU : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U),
      (D.map (restrictFunctor U.ι)).ShortExact := by
    intro x
    obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, _⟩ :=
      (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top x) isOpen_univ
    have hU : IsAffineOpen U := hU
    refine ⟨U, hxU, hU, ?_⟩
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    let S := ShortComplex.mk i p hip
    have hSP : (S.map (Scheme.Modules.pullback hU.fromSpec)).ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.mapNatIso S (restrictFunctorIsoPullback hU.fromSpec))
        (hS.map_of_exact (restrictFunctor hU.fromSpec))
    let C' := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj C
    let p' : (Scheme.Modules.pullback hU.fromSpec).obj B.obj ⟶ C'.obj :=
      (Scheme.Modules.pullback hU.fromSpec).map p ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec C).symm
    have hip' : (Scheme.Modules.pullback hU.fromSpec).map i ≫ p' = 0 := by
      simp [p', ← Functor.map_comp_assoc, hip]
    let S' : ShortComplex (Spec Γ(X, U)).Modules :=
      ShortComplex.mk ((Scheme.Modules.pullback hU.fromSpec).map i) p' hip'
    let eS : S.map (Scheme.Modules.pullback hU.fromSpec) ≅ S' :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec C).symm)
        (by dsimp [S, S']; simp) (by dsimp [S, S', p']; simp)
    have hSP' : S'.ShortExact := ShortComplex.shortExact_of_iso eS hSP
    obtain ⟨spl'⟩ := exists_splitting_of_shortExact_spec C' hSP'
    let spl : ShortComplex.Splitting (S.map (Scheme.Modules.pullback hU.fromSpec)) :=
      spl'.ofIso eS.symm
    let D' : ShortComplex (Spec Γ(X, U)).Modules := ShortComplex.mk
      ((MonoidalClosed.pre ((Scheme.Modules.pullback hU.fromSpec).map p)).app (𝟙_ _))
      ((MonoidalClosed.pre ((Scheme.Modules.pullback hU.fromSpec).map i)).app (𝟙_ _))
      (by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← Functor.map_comp, hip,
          Functor.map_zero, pre_zero_app])
    let sP : (Scheme.Modules.pullback hU.fromSpec).obj C.obj ⟶
        (Scheme.Modules.pullback hU.fromSpec).obj B.obj := spl.s
    let rP : (Scheme.Modules.pullback hU.fromSpec).obj B.obj ⟶
        (Scheme.Modules.pullback hU.fromSpec).obj A.obj := spl.r
    have hs_g : sP ≫ (Scheme.Modules.pullback hU.fromSpec).map p = 𝟙 _ := spl.s_g
    have hf_r : (Scheme.Modules.pullback hU.fromSpec).map i ≫ rP = 𝟙 _ := spl.f_r
    have hid : rP ≫ (Scheme.Modules.pullback hU.fromSpec).map i +
        (Scheme.Modules.pullback hU.fromSpec).map p ≫ sP = 𝟙 _ := spl.id
    have hsplD' : ShortComplex.Splitting D' :=
      { r := (MonoidalClosed.pre sP).app (𝟙_ _)
        s := (MonoidalClosed.pre rP).app (𝟙_ _)
        f_r := by
          dsimp only [D']
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hs_g, MonoidalClosed.pre_id,
            NatTrans.id_app]
        s_g := by
          dsimp only [D']
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hf_r, MonoidalClosed.pre_id,
            NatTrans.id_app]
        id := by
          dsimp only [D']
          rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
            ← MonoidalClosed.pre_map, ← pre_add_app, add_comm, hid, MonoidalClosed.pre_id,
            NatTrans.id_app] }
    have hD' : D'.ShortExact := hsplD'.shortExact
    let dNat (E : FiniteLocallyFreeSheaf X) :
        (Scheme.Modules.pullback hU.fromSpec).obj ((ihom E.obj).obj (𝟙_ X.Modules)) ≅
          (ihom ((Scheme.Modules.pullback hU.fromSpec).obj E.obj)).obj (𝟙_ _) :=
      (FiniteLocallyFreeSheaf.pullbackIhomIso E hU.fromSpec).app (𝟙_ X.Modules) ≪≫
        (ihom ((Scheme.Modules.pullback hU.fromSpec).obj E.obj)).mapIso
          (Scheme.Modules.pullbackObjUnitIso hU.fromSpec)
    have hdNat : ∀ {E F : FiniteLocallyFreeSheaf X} (φ : E.obj ⟶ F.obj),
        (dNat F).hom ≫
            (MonoidalClosed.pre ((Scheme.Modules.pullback hU.fromSpec).map φ)).app (𝟙_ _) =
          (Scheme.Modules.pullback hU.fromSpec).map ((MonoidalClosed.pre φ).app (𝟙_ _)) ≫
            (dNat E).hom := by
      intro E F φ
      dsimp only [dNat, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      rw [FiniteLocallyFreeSheaf.pullbackIhomIso_hom, FiniteLocallyFreeSheaf.pullbackIhomIso_hom,
        Category.assoc, NatTrans.naturality,
        ← pullback_map_pre_app_comp_pullbackIhomComparison_app_assoc]
    let eD : D.map (Scheme.Modules.pullback hU.fromSpec) ≅ D' :=
      ShortComplex.isoMk (dNat C) (dNat B) (dNat A) (hdNat p) (hdNat i)
    have hDP : (D.map (Scheme.Modules.pullback hU.fromSpec)).ShortExact :=
      ShortComplex.shortExact_of_iso eD.symm hD'
    have hDR : (D.map (restrictFunctor hU.fromSpec)).ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.mapNatIso D (restrictFunctorIsoPullback hU.fromSpec)).symm hDP
    let eFun : restrictFunctor U.ι ⋙ restrictFunctor hU.isoSpec.inv ≅
        restrictFunctor hU.fromSpec :=
      (restrictFunctorComp hU.isoSpec.inv U.ι).symm
    have hU_eIso : ((D.map (restrictFunctor U.ι)).map
        (restrictFunctor hU.isoSpec.inv)).ShortExact :=
      ShortComplex.shortExact_of_iso (ShortComplex.mapNatIso D eFun).symm hDR
    exact ShortComplex.shortExact_of_iso
      (ShortComplex.mapNatIso (D.map (restrictFunctor U.ι))
        (restrictFunctorInvCompHomIso hU.isoSpec))
      (hU_eIso.map_of_exact (restrictFunctor hU.isoSpec.hom))
  choose U hxU hU hDU using hU
  have hsup : iSup U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  exact (shortExact_iff_of_iSup_eq_top U hsup D).mpr hDU

/-- Pulling back a short exact sequence of quasi-coherent sheaves whose right term is finite
locally free yields a short exact sequence along any morphism of schemes. -/
theorem shortExact_pullback_of_finiteLocallyFree {Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : X.Modules} [B.IsQuasicoherent]
    (C : FiniteLocallyFreeSheaf X)
    {i : A ⟶ B} {p : B ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    ((ShortComplex.mk i p hip).map (Scheme.Modules.pullback f)).ShortExact := by
  let S := ShortComplex.mk i p hip
  let 𝒰 := X.affineCover
  let V : 𝒰.I₀ → Y.Opens := fun k ↦ f ⁻¹ᵁ (𝒰.f k).opensRange
  have hV : iSup V = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    refine Opens.mem_iSup.mpr ⟨𝒰.idx (f y), ?_⟩
    exact 𝒰.covers (f y)
  refine (shortExact_iff_of_iSup_eq_top V hV (S.map (Scheme.Modules.pullback f))).mpr fun k ↦ ?_
  let j := 𝒰.f k
  have : IsOpenImmersion j := inferInstance
  let R := Γ(𝒰.X k, ⊤)
  let eSpec : 𝒰.X k ≅ Spec R := (𝒰.X k).isoSpec
  let j' : Spec R ⟶ X := eSpec.inv ≫ j
  have : IsOpenImmersion j' := inferInstance
  have hSj' : (S.map (Scheme.Modules.pullback j')).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.mapNatIso S (restrictFunctorIsoPullback j'))
      (hS.map_of_exact (restrictFunctor j'))
  let C' := (FiniteLocallyFreeSheaf.pullback j').obj C
  let p' : (Scheme.Modules.pullback j').obj B ⟶ C'.obj :=
    (Scheme.Modules.pullback j').map p ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j' C).symm
  have hip' : (Scheme.Modules.pullback j').map i ≫ p' = 0 := by
    simp [p', ← Functor.map_comp_assoc, hip]
  let S' : ShortComplex (Spec R).Modules :=
    ShortComplex.mk ((Scheme.Modules.pullback j').map i) p' hip'
  let eS : S.map (Scheme.Modules.pullback j') ≅ S' :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j' C).symm)
      (by dsimp [S, S']; simp) (by dsimp [S, S', p']; simp)
  have hSP' : S'.ShortExact := ShortComplex.shortExact_of_iso eS hSj'
  obtain ⟨spl'⟩ := exists_splitting_of_shortExact_spec C' hSP'
  let spl : ShortComplex.Splitting (S.map (Scheme.Modules.pullback j')) :=
    spl'.ofIso eS.symm
  have hrange : Set.range ((V k).ι ≫ f) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    exact y.2
  let g0 : (V k).toScheme ⟶ 𝒰.X k := IsOpenImmersion.lift j ((V k).ι ≫ f) hrange
  let g : (V k).toScheme ⟶ Spec R := g0 ≫ eSpec.hom
  have hsq : g ≫ j' = (V k).ι ≫ f := by
    dsimp only [g, j', g0]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact IsOpenImmersion.lift_fac j ((V k).ι ≫ f) hrange
  have hsplit_g : ((S.map (Scheme.Modules.pullback j')).map
      (Scheme.Modules.pullback g)).ShortExact :=
    (spl.map (Scheme.Modules.pullback g)).shortExact
  let e1 : (S.map (Scheme.Modules.pullback j')).map (Scheme.Modules.pullback g) ≅
      S.map (Scheme.Modules.pullback (g ≫ j')) :=
    ShortComplex.mapNatIso S (Scheme.Modules.pullbackComp g j')
  let eMid : S.map (Scheme.Modules.pullback (g ≫ j')) ≅
      S.map (Scheme.Modules.pullback ((V k).ι ≫ f)) :=
    ShortComplex.mapNatIso S (Scheme.Modules.pullbackCongr hsq)
  let e2 : S.map (Scheme.Modules.pullback ((V k).ι ≫ f)) ≅
      (S.map (Scheme.Modules.pullback f)).map (restrictFunctor (V k).ι) :=
    ShortComplex.mapNatIso S (Scheme.Modules.pullbackComp (V k).ι f).symm ≪≫
      ShortComplex.mapNatIso (S.map (Scheme.Modules.pullback f))
        (restrictFunctorIsoPullback (V k).ι).symm
  exact ShortComplex.shortExact_of_iso (e1 ≪≫ eMid ≪≫ e2) hsplit_g

/-- A finite locally free sheaf of rank zero everywhere is zero. -/
theorem isZero_of_forall_rank_eq_zero (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, E.rank x = 0) : IsZero E.obj := by
  refine isZero_of_forall_sectionsFunctor fun x ↦ ?_
  obtain ⟨U, hxU, hU, ⟨b⟩⟩ := exists_affineOpen_basis E x
  refine ⟨U, hxU, hU, ?_⟩
  have hsub : Subsingleton ((sectionsFunctor U).obj E.obj) := by
    refine ⟨fun u v ↦ ?_⟩
    apply b.repr.injective
    ext i
    exact (hE x ▸ i).elim0
  exact ModuleCat.isZero_of_subsingleton _

/-- An exterior power of degree strictly exceeding the rank at every point is zero. -/
theorem isZero_exteriorPower_of_rank_lt (E : FiniteLocallyFreeSheaf X) (n : ℕ)
    (hE : ∀ x : X, E.rank x < n) :
    IsZero ((_root_.SheafOfModules.exteriorPower X.sheaf n).obj E.obj) := by
  have hz : IsZero ((FiniteLocallyFreeSheaf.exteriorPower X n).obj E).obj := by
    refine isZero_of_forall_rank_eq_zero
      ((FiniteLocallyFreeSheaf.exteriorPower X n).obj E) fun x ↦ ?_
    rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply]
    exact Nat.choose_eq_zero_of_lt (hE x)
  rwa [FiniteLocallyFreeSheaf.exteriorPower_obj_obj] at hz

/-- The structure sheaf `𝟙_ (FiniteLocallyFreeSheaf X)` has rank `1` at every point. -/
theorem rank_unit_apply (x : X) : (𝟙_ (FiniteLocallyFreeSheaf X)).rank x = 1 := by
  let L : InvertibleSheaf X := ⟨𝟙_ X.Modules, SheafOfModules.isInvertible_tensorUnit X⟩
  have h := InvertibleSheaf.rank_toFiniteLocallyFree_apply L x
  exact (DFunLike.congr_fun
    (FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl (𝟙_ X.Modules))) x).trans h

/-- Tensoring on the right with a quasi-coherent sheaf preserves short exact sequences whose right
term is finite locally free. -/
theorem shortExact_tensorRight_of_finiteLocallyFree
    {A B T : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent] [T.IsQuasicoherent]
    (C : FiniteLocallyFreeSheaf X)
    {i : A ⟶ B} {p : B ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    (ShortComplex.mk (i ▷ T) (p ▷ T) (by
      have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
      rw [← MonoidalCategory.comp_whiskerRight, hip,
        MonoidalPreadditive.zero_whiskerRight])).ShortExact := by
  have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
  let ST : ShortComplex X.Modules := ShortComplex.mk (i ▷ T) (p ▷ T) (by
    rw [← MonoidalCategory.comp_whiskerRight, hip, MonoidalPreadditive.zero_whiskerRight])
  refine shortExact_of_forall_sectionsFunctor (S := ST) fun x ↦ ?_
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, _⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open (Opens.mem_top x) isOpen_univ
  have hU : IsAffineOpen U := hU
  refine ⟨U, hxU, hU, ?_⟩
  let S := ShortComplex.mk i p hip
  have hSU : (S.map (sectionsFunctor U)).ShortExact :=
    shortExact_sectionsFunctor_of_shortExact hU hS
  obtain ⟨_, hprojC⟩ := finite_projective_sectionsFunctor C hU
  have hsurj : Function.Surjective (((sectionsFunctor U).map p).hom) :=
    (ModuleCat.epi_iff_surjective _).mp hSU.epi_g
  obtain ⟨sLin, hsLin⟩ :=
    Module.projective_lifting_property ((sectionsFunctor U).map p).hom LinearMap.id hsurj
  let sΓ : (sectionsFunctor U).obj C.obj ⟶ (sectionsFunctor U).obj B :=
    ConcreteCategory.ofHom (C := ModuleCat Γ(X, U)) sLin
  have hsΓ : sΓ ≫ (sectionsFunctor U).map p = 𝟙 _ := by
    ext c
    exact LinearMap.congr_fun hsLin c
  let spl : ShortComplex.Splitting (S.map (sectionsFunctor U)) :=
    ShortComplex.Splitting.ofExactOfSection (S.map (sectionsFunctor U)) hSU.exact sΓ hsΓ hSU.mono_f
  let F := MonoidalCategory.tensorRight ((sectionsFunctor U).obj T)
  have hFT : ((S.map (sectionsFunctor U)).map F).ShortExact := (spl.map F).shortExact
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) A T) :=
    isIso_sectionsFunctor_μ hU A T
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) B T) :=
    isIso_sectionsFunctor_μ hU B T
  have : IsIso (Functor.LaxMonoidal.μ (sectionsFunctor U) C.obj T) :=
    isIso_sectionsFunctor_μ hU C.obj T
  let e : (S.map (sectionsFunctor U)).map F ≅ ST.map (sectionsFunctor U) :=
    ShortComplex.isoMk
      (asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) A T))
      (asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) B T))
      (asIso (Functor.LaxMonoidal.μ (sectionsFunctor U) C.obj T))
      (by
        dsimp [S, ST, F]
        exact (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U) i T).symm)
      (by
        dsimp [S, ST, F]
        exact (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U) p T).symm)
  exact ShortComplex.shortExact_of_iso e hFT

/-- Tensoring on the left with a quasi-coherent sheaf preserves short exact sequences whose right
term is finite locally free. -/
theorem shortExact_tensorLeft_of_finiteLocallyFree
    {A B T : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent] [T.IsQuasicoherent]
    (C : FiniteLocallyFreeSheaf X)
    {i : A ⟶ B} {p : B ⟶ C.obj} {hip : i ≫ p = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) :
    (ShortComplex.mk (T ◁ i) (T ◁ p) (by
      have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
      rw [← MonoidalCategory.whiskerLeft_comp, hip,
        MonoidalPreadditive.whiskerLeft_zero])).ShortExact := by
  have : MonoidalPreadditive X.Modules := TauCeti.monoidalPreadditive_of_isLeftAdjoint X.Modules
  have hR := shortExact_tensorRight_of_finiteLocallyFree (T := T) C hS
  let e : ShortComplex.mk (i ▷ T) (p ▷ T) (by
        rw [← MonoidalCategory.comp_whiskerRight, hip, MonoidalPreadditive.zero_whiskerRight]) ≅
      ShortComplex.mk (T ◁ i) (T ◁ p) (by
        rw [← MonoidalCategory.whiskerLeft_comp, hip, MonoidalPreadditive.whiskerLeft_zero]) :=
    ShortComplex.isoMk (β_ A T) (β_ B T) (β_ C.obj T)
      (BraidedCategory.braiding_naturality_left i T).symm
      (BraidedCategory.braiding_naturality_left p T).symm
  exact ShortComplex.shortExact_of_iso e hR

end VectorBundleExactness

end AlgebraicGeometry
