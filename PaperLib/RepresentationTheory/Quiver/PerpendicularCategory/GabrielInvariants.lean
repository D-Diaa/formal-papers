module

public import PaperLib.RepresentationTheory.Quiver.PerpendicularCategory.Wide
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Acyclic

import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Invariant Preservation and Universe Normalization for Wide Subcategories

This module develops two foundational components for Schofield's (1991), Crawley-Boevey's (1993),
and Hubery–Krause's (2016) theorems on wide and perpendicular subcategories of quiver
representations:

1. **Exactness and invariant preservation along `k`-linear equivalences**:
   Given any `k`-linear equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between wide
   subcategories `P` of `QuiverRep k Q` and `R` of `QuiverRep k Q'`, `E` induces:
   * `k`-linear isomorphisms `(X.obj ⟶ Y.obj) ≃ₗ[k] ((E.functor.obj X).obj ⟶ (E.functor.obj Y).obj)`
     on `Hom` spaces (`wideEquivHomLinearEquiv`),
   * preservation and reflection of `ExtZero`, `IsHomExtOrthogonal`, `Indecomposable`, `Simple`,
     `IsExceptional`, and `IsExceptionalSeq` (`wideEquiv_extZero_iff`,
     `wideEquiv_isHomExtOrthogonal_iff`, `wideEquiv_indecomposable_iff`, `wideEquiv_simple_iff`,
     `wideEquiv_isExceptional_iff`, `wideEquiv_isExceptionalSeq_iff`), and
   * equality of `finrank k (extSpace _ _)` and `k`-linear isomorphisms on `extSpace` for all
     `P ≤ fdRep k Q` and `R ≤ fdRep k Q'` over finite quivers (`finrank_extSpace_eq_of_wideEquiv`,
     `nonempty_extSpace_linearEquiv_of_wideEquiv`).
2. **Universe normalization of finite quivers (`SmallQuiver`, `fdRepUliftEquiv`)**:
   * `fdRepUliftEquiv`: `k`-linear equivalence `(fdRep.{u, v, w, u} k Q).FullSubcategory ≌
     (fdRep.{u, v, w, max u t} k Q).FullSubcategory` changing the representation carrier universe.
   * `SmallQuiver Q`: canonical `Type 0` / `Quiver.{0}` representative of a finite quiver `Q`,
     inducing `smallQuiverRepEquiv : QuiverRep.{u, v, w, t} k Q ≌ QuiverRep.{u, 0, 0, t} k
     (SmallQuiver Q)` and `fdRepSmallQuiverEquiv`.

## Main declarations

* `TauCeti.QuiverRep.wideEquivHomLinearEquiv`, `TauCeti.QuiverRep.wideEquiv_extZero_iff`,
  `TauCeti.QuiverRep.wideEquiv_isHomExtOrthogonal_iff`,
  `TauCeti.QuiverRep.wideEquiv_indecomposable_iff`, `TauCeti.QuiverRep.wideEquiv_simple_iff`,
  `TauCeti.QuiverRep.wideEquiv_isExceptional_iff`,
  `TauCeti.QuiverRep.wideEquiv_isExceptionalSeq_iff`,
  `TauCeti.QuiverRep.finrank_extSpace_eq_of_wideEquiv`,
  `TauCeti.QuiverRep.nonempty_extSpace_linearEquiv_of_wideEquiv`.
* `TauCeti.QuiverRep.fdRepUliftEquiv`, `TauCeti.QuiverRep.SmallQuiver`,
  `TauCeti.QuiverRep.smallQuiverRepEquiv`, `TauCeti.QuiverRep.fdRepSmallQuiverEquiv`.

## Source correspondence

* A. Schofield, *Representations of rings over skew fields*, J. London Math. Soc. (2) **43**
  (1991), Theorem 2.3 & Theorem 2.5.
* W. Geigle and H. Lenzing, *Perpendicular categories with applications to representations and
  sheaves*, J. Algebra **144** (1991), Proposition 1.1 & Proposition 3.2.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits TauCeti
open PaperLib.RepresentationTheory.Quiver
open scoped BigOperators ZeroObject ModuleCat

universe u v w t v' w' t'

/-! ### 1. Invariant Preservation Across `k`-Linear Wide Equivalences -/

section WideEquivalenceInvariants

variable {k : Type u} [Field k]
  {Q : Type v} [Quiver.{w} Q] {Q' : Type v'} [Quiver.{w'} Q']
  {P : ObjectProperty (QuiverRep.{u, v, w, t} k Q)}
  {R : ObjectProperty (QuiverRep.{u, v', w', t'} k Q')}

/-- Any equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` preserves and reflects categorical
simplicity inside the respective full subcategories. -/
theorem wideEquiv_simple_iff
    (E : P.FullSubcategory ≌ R.FullSubcategory) (X : P.FullSubcategory) :
    Simple (E.functor.obj X) ↔ Simple X :=
  simple_obj_iff E.functor X

variable [IsWide P] [IsWide R]

omit [IsWide R] in
/-- `k`-linear equivalence on ambient `Hom` spaces induced by a `k`-linear equivalence
`E : P.FullSubcategory ≌ R.FullSubcategory`. -/
noncomputable def wideEquivHomLinearEquiv
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    (X Y : P.FullSubcategory) :
    (X.obj ⟶ Y.obj) ≃ₗ[k] ((E.functor.obj X).obj ⟶ (E.functor.obj Y).obj) where
  toFun f := (E.functor.map (ObjectProperty.homMk f)).hom
  map_add' f g := by
    have _ : E.functor.Additive := E.functor.additive_of_preserves_binary_products
    change (E.functor.map (ObjectProperty.homMk f + ObjectProperty.homMk g)).hom = _
    rw [E.functor.map_add]
    rfl
  map_smul' c f := by
    change (E.functor.map (c • ObjectProperty.homMk f)).hom = _
    rw [Functor.map_smul]
    rfl
  invFun g := (E.functor.preimage (ObjectProperty.homMk g)).hom
  left_inv f := by
    have := E.functor.preimage_map (ObjectProperty.homMk (X := X) (Y := Y) f)
    exact congrArg (fun m ↦ m.hom) this
  right_inv g := by
    have := E.functor.map_preimage
      (ObjectProperty.homMk (X := E.functor.obj X) (Y := E.functor.obj Y) g)
    exact congrArg (fun m ↦ m.hom) this

omit [IsWide R] in
@[simp]
theorem wideEquivHomLinearEquiv_apply
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    {X Y : P.FullSubcategory} (f : X.obj ⟶ Y.obj) :
    wideEquivHomLinearEquiv E X Y f = (E.functor.map (ObjectProperty.homMk f)).hom :=
  (rfl)

/-- Any equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between wide subcategories
preserves and reflects `ExtZero`. -/
theorem wideEquiv_extZero_iff
    (E : P.FullSubcategory ≌ R.FullSubcategory)
    (X Y : P.FullSubcategory) :
    ExtZero ((E.functor.obj X).obj) ((E.functor.obj Y).obj) ↔ ExtZero X.obj Y.obj := by
  rw [← forall_shortExact_splitting_iff_extZero, ← forall_shortExact_splitting_iff_extZero]
  have _ : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have _ : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
  constructor
  · intro h E₀ f₀ g₀ hfg₀ hS₀
    let S₀ := ShortComplex.mk f₀ g₀ hfg₀
    have hSE : (S₀.map E.functor).ShortExact := hS₀.map_of_exact E.functor
    obtain ⟨spE⟩ := h (E.functor.obj E₀) (E.functor.map f₀) (E.functor.map g₀)
      (S₀.map E.functor).zero hSE
    let spInv : ((S₀.map E.functor).map E.inverse).Splitting := spE.map E.inverse
    let eIso : (S₀.map E.functor).map E.inverse ≅ S₀ :=
      ShortComplex.isoMk (E.unitIso.symm.app Y) (E.unitIso.symm.app E₀)
        (E.unitIso.symm.app X)
        (by simp [S₀])
        (by simp [S₀])
    exact ⟨ShortComplex.Splitting.ofIso spInv eIso⟩
  · intro h E₁ f₁ g₁ hfg₁ hS₁
    let S₁ := ShortComplex.mk f₁ g₁ hfg₁
    have hSI : (S₁.map E.inverse).ShortExact := hS₁.map_of_exact E.inverse
    let eY : E.inverse.obj (E.functor.obj Y) ≅ Y := E.unitIso.symm.app Y
    let eX : E.inverse.obj (E.functor.obj X) ≅ X := E.unitIso.symm.app X
    let f' : Y ⟶ E.inverse.obj E₁ := eY.inv ≫ E.inverse.map f₁
    let g' : E.inverse.obj E₁ ⟶ X := E.inverse.map g₁ ≫ eX.hom
    have hfg' : f' ≫ g' = 0 := by
      simp only [f', g', Category.assoc]
      rw [← Category.assoc (E.inverse.map f₁), ← E.inverse.map_comp, hfg₁, E.inverse.map_zero,
        Limits.zero_comp, Limits.comp_zero]
    let eS : S₁.map E.inverse ≅ ShortComplex.mk f' g' hfg' :=
      ShortComplex.isoMk eY (Iso.refl _) eX
        (by simp [S₁, f'])
        (by simp [S₁, g'])
    have hS' : (ShortComplex.mk f' g' hfg').ShortExact :=
      ShortComplex.shortExact_of_iso eS hSI
    obtain ⟨sp₀⟩ := h (E.inverse.obj E₁) f' g' hfg' hS'
    let spI : (S₁.map E.inverse).Splitting := ShortComplex.Splitting.ofIso sp₀ eS.symm
    let spF : ((S₁.map E.inverse).map E.functor).Splitting := spI.map E.functor
    let eCounit : (S₁.map E.inverse).map E.functor ≅ S₁ :=
      ShortComplex.isoMk (E.counitIso.app _) (E.counitIso.app _) (E.counitIso.app _)
        (by simp [S₁])
        (by simp [S₁])
    exact ⟨ShortComplex.Splitting.ofIso spF eCounit⟩

/-- Any `k`-linear equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between wide
subcategories preserves and reflects `IsHomExtOrthogonal`. -/
theorem wideEquiv_isHomExtOrthogonal_iff
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    (X Y : P.FullSubcategory) :
    IsHomExtOrthogonal ((E.functor.obj X).obj) ((E.functor.obj Y).obj) ↔
      IsHomExtOrthogonal X.obj Y.obj := by
  rw [isHomExtOrthogonal_iff, isHomExtOrthogonal_iff, wideEquiv_extZero_iff]
  refine and_congr_left fun _ ↦ ?_
  let eHom := wideEquivHomLinearEquiv E X Y
  constructor
  · intro h f
    exact eHom.injective ((h (eHom f)).trans eHom.map_zero.symm)
  · intro h g
    obtain ⟨f, rfl⟩ := eHom.surjective g
    rw [h f, map_zero]

/-- An object `X` of a wide subcategory `P` is indecomposable in `P.FullSubcategory` if and only if
`X.obj` is indecomposable in `QuiverRep k Q`. -/
theorem indecomposable_wide_iff (X : P.FullSubcategory) :
    Indecomposable X ↔ Indecomposable X.obj := by
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id,
    TauCeti.indecomposable_iff_idempotent_eq_zero_or_id]
  have hZero : IsZero X ↔ IsZero X.obj := by
    rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
    exact ⟨fun h ↦ congrArg (fun m ↦ m.hom) h, fun h ↦ ObjectProperty.hom_ext _ h⟩
  refine and_congr (not_congr hZero) ?_
  constructor
  · intro h e₀ he₀
    rcases h (ObjectProperty.homMk e₀) (ObjectProperty.hom_ext _ he₀) with h0 | h1
    · exact Or.inl (congrArg (fun m ↦ m.hom) h0)
    · exact Or.inr (congrArg (fun m ↦ m.hom) h1)
  · intro h e he
    rcases h e.hom (congrArg (fun m ↦ m.hom) he) with h0 | h1
    · exact Or.inl (ObjectProperty.hom_ext _ h0)
    · exact Or.inr (ObjectProperty.hom_ext _ h1)

/-- Any equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between wide subcategories
preserves and reflects ambient indecomposability. -/
theorem wideEquiv_indecomposable_iff
    (E : P.FullSubcategory ≌ R.FullSubcategory) (X : P.FullSubcategory) :
    Indecomposable ((E.functor.obj X).obj) ↔ Indecomposable X.obj := by
  rw [← indecomposable_wide_iff, ← indecomposable_wide_iff]
  have _ : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have _ : E.inverse.Additive := E.inverse.additive_of_preserves_binary_products
  constructor
  · intro h
    have hInv : Indecomposable (E.inverse.obj (E.functor.obj X)) :=
      E.inverse.indecomposable_obj_of_map_bijective h
        ((Functor.FullyFaithful.ofFullyFaithful E.inverse).map_bijective _ _)
    exact hInv.of_iso (E.unitIso.symm.app X)
  · intro h
    exact E.functor.indecomposable_obj_of_map_bijective h
      ((Functor.FullyFaithful.ofFullyFaithful E.functor).map_bijective _ _)

/-- Any equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between wide subcategories
contained in `fdRep` preserves and reflects `IsExceptional`. -/
theorem wideEquiv_isExceptional_iff
    (hP : P ≤ fdRep k Q) (hR : R ≤ fdRep k Q')
    (E : P.FullSubcategory ≌ R.FullSubcategory) (X : P.FullSubcategory) :
    IsExceptional ((E.functor.obj X).obj) ↔ IsExceptional X.obj := by
  rw [isExceptional_iff, isExceptional_iff, wideEquiv_indecomposable_iff, wideEquiv_extZero_iff]
  have hX : IsFinDim k Q X.obj := (mem_fdRep_iff X.obj).mp (hP X.obj X.property)
  have hEX : IsFinDim k Q' ((E.functor.obj X).obj) :=
    (mem_fdRep_iff _).mp (hR _ (E.functor.obj X).property)
  exact ⟨fun ⟨_, hi, he⟩ ↦ ⟨hX, hi, he⟩, fun ⟨_, hi, he⟩ ↦ ⟨hEX, hi, he⟩⟩

/-- Any `k`-linear equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between wide
subcategories contained in `fdRep` preserves and reflects `IsExceptionalSeq`. -/
theorem wideEquiv_isExceptionalSeq_iff
    (hP : P ≤ fdRep k Q) (hR : R ≤ fdRep k Q')
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    {r : ℕ} (X : Fin r → P.FullSubcategory) :
    IsExceptionalSeq (fun i ↦ (E.functor.obj (X i)).obj) ↔
      IsExceptionalSeq (fun i ↦ (X i).obj) := by
  rw [isExceptionalSeq_iff, isExceptionalSeq_iff]
  refine and_congr (forall_congr' fun i ↦ wideEquiv_isExceptional_iff hP hR E (X i)) ?_
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  simpa only [isHomExtOrthogonal_iff] using wideEquiv_isHomExtOrthogonal_iff E (X i) (X j)

/-- Helper: `finrank k (extSpace X Y) ≤ finrank k (extSpace (E X) (E Y))` along any `k`-linear
equivalence `E : P.FullSubcategory ≌ R.FullSubcategory` between finite-dimensional wide
subcategories, proved unconditionally via the universal extension
`0 ⟶ copyRep Y d ⟶ E_univ ⟶ X ⟶ 0`. -/
private lemma finrank_extSpace_le_of_wideEquiv
    [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    [Finite Q'] [∀ a b : Q', Finite (a ⟶ b)]
    (hP : P ≤ fdRep.{u, v, w, t} k Q) (hR : R ≤ fdRep.{u, v', w', t'} k Q')
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    (X Y : P.FullSubcategory) :
    Module.finrank k (extSpace X.obj Y.obj) ≤
      Module.finrank k (extSpace ((E.functor.obj X).obj) ((E.functor.obj Y).obj)) := by
  classical
  have hX_fd : IsFinDim k Q X.obj := (mem_fdRep_iff X.obj).mp (hP X.obj X.property)
  have hY_fd : IsFinDim k Q Y.obj := (mem_fdRep_iff Y.obj).mp (hP Y.obj Y.property)
  let X' : QuiverRep k Q' := (E.functor.obj X).obj
  let Y' : QuiverRep k Q' := (E.functor.obj Y).obj
  have hX'_fd : IsFinDim k Q' X' := (mem_fdRep_iff X').mp (hR X' (E.functor.obj X).property)
  have hY'_fd : IsFinDim k Q' Y' := (mem_fdRep_iff Y').mp (hR Y' (E.functor.obj Y).property)
  let _ : FiniteDimensional k (extSpace X.obj Y.obj) := finiteDimensional_extSpace hX_fd hY_fd
  let _ : FiniteDimensional k (extSpace X' Y') := finiteDimensional_extSpace hX'_fd hY'_fd
  let d := Module.finrank k (extSpace X.obj Y.obj)
  let b := Module.finBasis k (extSpace X.obj Y.obj)
  let cFam : Fin d → HomArrow X.obj Y.obj :=
    fun r ↦ Classical.choose (Submodule.Quotient.mk_surjective _ (b r))
  let c : HomArrow X.obj (copyRep Y.obj d) := universalCocycleRight cFam
  let S_amb := arrowExtensionComplex X.obj (copyRep Y.obj d) c
  have hS_amb : S_amb.ShortExact := arrowExtensionComplex_shortExact X.obj (copyRep Y.obj d) c
  have hCopy_P : P (copyRep Y.obj d) := by
    let Ys : Fin d → P.FullSubcategory := fun _ ↦ Y
    exact P.prop_of_iso (P.ι.mapBiproduct Ys) (⨁ Ys).property
  have hCopy_fd : IsFinDim k Q (copyRep Y.obj d) := (mem_fdRep_iff _).mp (hP _ hCopy_P)
  have hMid_P : P S_amb.X₂ := P.prop_X₂_of_shortExact hS_amb hCopy_P X.property
  let CopyW : P.FullSubcategory := ⟨copyRep Y.obj d, hCopy_P⟩
  let MidW : P.FullSubcategory := ⟨S_amb.X₂, hMid_P⟩
  let S_W : ShortComplex P.FullSubcategory :=
    ShortComplex.mk (ObjectProperty.homMk (X := CopyW) (Y := MidW) S_amb.f)
      (ObjectProperty.homMk (X := MidW) (Y := X) S_amb.g)
      (ObjectProperty.hom_ext _ S_amb.zero)
  have hS_W : S_W.ShortExact := (ShortExact.shortExact_map_iff P.ι).mp hS_amb
  have _ : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  have hS_R : (S_W.map E.functor).ShortExact := hS_W.map_of_exact E.functor
  let S'_amb : ShortComplex (QuiverRep k Q') := (S_W.map E.functor).map R.ι
  have hS'_amb : S'_amb.ShortExact := (ShortExact.shortExact_map_iff R.ι).mpr hS_R
  let δ : (CopyW.obj ⟶ Y.obj) →ₗ[k] extSpace X.obj Y.obj := extSpaceConnectingLeft hS_amb Y.obj
  let δ' : (S'_amb.X₁ ⟶ Y') →ₗ[k] extSpace X' Y' := extSpaceConnectingLeft hS'_amb Y'
  have hδ_π : ∀ r : Fin d, δ (biproduct.π (fun _ : Fin d ↦ Y.obj) r) = -(b r) := fun r ↦ by
    change extSpaceConnectingLeft (arrowExtensionComplex_shortExact X.obj (copyRep Y.obj d) c)
      Y.obj (biproduct.π (fun _ : Fin d ↦ Y.obj) r) = -(b r)
    rw [extSpaceConnectingLeft_arrowExtensionComplex]
    have hpush : homArrowMapRight X.obj (biproduct.π (fun _ : Fin d ↦ Y.obj) r) c = cFam r :=
      homArrowMapRight_π_universalCocycleRight cFam r
    rw [hpush]
    exact congrArg (-·) (Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b r)))
  have hδ_surj : Function.Surjective δ := by
    intro e
    let coords := b.repr (-e)
    refine ⟨∑ r : Fin d, coords r • biproduct.π (fun _ : Fin d ↦ Y.obj) r, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hδ_π, smul_neg]
    rw [Finset.sum_neg_distrib, b.sum_repr (-e), neg_neg]
  let eHom : (CopyW.obj ⟶ Y.obj) ≃ₗ[k] (S'_amb.X₁ ⟶ Y') := wideEquivHomLinearEquiv E CopyW Y
  have hKer_eq : (LinearMap.ker δ).map eHom.toLinearMap = LinearMap.ker δ' := by
    ext g
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨ψ, hψ⟩ := (extSpace_contravariant_exact_hom_to_ext hS_amb Y.obj φ).mp hφ
      refine (extSpace_contravariant_exact_hom_to_ext hS'_amb Y' (eHom φ)).mpr
        ⟨(E.functor.map (ObjectProperty.homMk (X := MidW) (Y := Y) ψ)).hom, ?_⟩
      change (E.functor.map S_W.f).hom ≫
          (E.functor.map (ObjectProperty.homMk (X := MidW) (Y := Y) ψ)).hom =
        (E.functor.map (ObjectProperty.homMk (X := CopyW) (Y := Y) φ)).hom
      have hcomp : S_W.f ≫ ObjectProperty.homMk (X := MidW) (Y := Y) ψ =
          ObjectProperty.homMk (X := CopyW) (Y := Y) φ := ObjectProperty.hom_ext _ hψ
      have hmap := congrArg (fun m ↦ m.hom) (E.functor.map_comp S_W.f
        (ObjectProperty.homMk (X := MidW) (Y := Y) ψ))
      rw [hcomp] at hmap
      exact hmap.symm
    · intro hg
      obtain ⟨ψ', hψ'⟩ := (extSpace_contravariant_exact_hom_to_ext hS'_amb Y' g).mp hg
      let ψW : MidW ⟶ Y := E.functor.preimage (ObjectProperty.homMk ψ')
      let φW : CopyW ⟶ Y := S_W.f ≫ ψW
      refine ⟨φW.hom, ?_, ?_⟩
      · exact (extSpace_contravariant_exact_hom_to_ext hS_amb Y.obj φW.hom).mpr ⟨ψW.hom, rfl⟩
      · change (E.functor.map φW).hom = g
        have hmap := E.functor.map_comp S_W.f ψW
        have hpre : E.functor.map ψW = ObjectProperty.homMk ψ' :=
          E.functor.map_preimage (ObjectProperty.homMk ψ')
        have := congrArg (fun m ↦ m.hom) (hmap.trans (by rw [hpre]))
        exact this.trans hψ'
  let _ : FiniteDimensional k (CopyW.obj ⟶ Y.obj) := finiteDimensional_hom hCopy_fd hY_fd
  have hCopy'_fd : IsFinDim k Q' S'_amb.X₁ :=
    (mem_fdRep_iff _).mp (hR _ (E.functor.obj CopyW).property)
  let _ : FiniteDimensional k (S'_amb.X₁ ⟶ Y') := finiteDimensional_hom hCopy'_fd hY'_fd
  have hdom_eq : Module.finrank k (CopyW.obj ⟶ Y.obj) = Module.finrank k (S'_amb.X₁ ⟶ Y') :=
    eHom.finrank_eq
  have hker_dim : Module.finrank k (LinearMap.ker δ) = Module.finrank k (LinearMap.ker δ') := by
    rw [← hKer_eq]
    exact (eHom.submoduleMap (LinearMap.ker δ)).finrank_eq
  have hr1 : Module.finrank k (LinearMap.range δ) + Module.finrank k (LinearMap.ker δ) =
      Module.finrank k (CopyW.obj ⟶ Y.obj) :=
    LinearMap.finrank_range_add_finrank_ker δ
  have hr2 : Module.finrank k (LinearMap.range δ') + Module.finrank k (LinearMap.ker δ') =
      Module.finrank k (S'_amb.X₁ ⟶ Y') :=
    LinearMap.finrank_range_add_finrank_ker δ'
  have hrange1 : Module.finrank k (LinearMap.range δ) = d := by
    rw [LinearMap.range_eq_top.mpr hδ_surj, finrank_top]
  have hrange2_le : Module.finrank k (LinearMap.range δ') ≤ Module.finrank k (extSpace X' Y') :=
    Submodule.finrank_le (LinearMap.range δ')
  change d ≤ Module.finrank k (extSpace X' Y')
  omega

/-- **Unconditional `Ext¹`-dimension preservation along `k`-linear wide equivalences**:
If `Q` and `Q'` are finite quivers and `E : P.FullSubcategory ≌ R.FullSubcategory` is a `k`-linear
equivalence between wide subcategories `P ≤ fdRep k Q` and `R ≤ fdRep k Q'`, then
`Module.finrank k (extSpace ((E.functor.obj X).obj) ((E.functor.obj Y).obj)) =
Module.finrank k (extSpace X.obj Y.obj)` for all `X, Y : P.FullSubcategory`. -/
theorem finrank_extSpace_eq_of_wideEquiv
    [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    [Finite Q'] [∀ a b : Q', Finite (a ⟶ b)]
    (hP : P ≤ fdRep.{u, v, w, t} k Q) (hR : R ≤ fdRep.{u, v', w', t'} k Q')
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    (X Y : P.FullSubcategory) :
    Module.finrank k (extSpace ((E.functor.obj X).obj) ((E.functor.obj Y).obj)) =
      Module.finrank k (extSpace X.obj Y.obj) := by
  have _ : E.symm.functor.Linear k := inferInstanceAs (E.inverse.Linear k)
  have hle1 := finrank_extSpace_le_of_wideEquiv hP hR E X Y
  have hle2 := finrank_extSpace_le_of_wideEquiv hR hP E.symm (E.functor.obj X) (E.functor.obj Y)
  have hXiso : ((E.symm.functor.obj (E.functor.obj X)).obj) ≅ X.obj :=
    P.ι.mapIso (E.unitIso.symm.app X)
  have hYiso : ((E.symm.functor.obj (E.functor.obj Y)).obj) ≅ Y.obj :=
    P.ι.mapIso (E.unitIso.symm.app Y)
  have heq : Module.finrank k
      (extSpace ((E.symm.functor.obj (E.functor.obj X)).obj)
        ((E.symm.functor.obj (E.functor.obj Y)).obj)) =
      Module.finrank k (extSpace X.obj Y.obj) :=
    (extSpaceCongr hXiso hYiso).finrank_eq
  omega

/-- **Existence of a `k`-linear isomorphism on `extSpace`** induced by any `k`-linear equivalence
`E : P.FullSubcategory ≌ R.FullSubcategory` between finite-dimensional wide subcategories. -/
theorem nonempty_extSpace_linearEquiv_of_wideEquiv
    [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    [Finite Q'] [∀ a b : Q', Finite (a ⟶ b)]
    (hP : P ≤ fdRep.{u, v, w, t} k Q) (hR : R ≤ fdRep.{u, v', w', t'} k Q')
    (E : P.FullSubcategory ≌ R.FullSubcategory) [E.functor.Linear k]
    (X Y : P.FullSubcategory) :
    Nonempty (extSpace X.obj Y.obj ≃ₗ[k]
      extSpace ((E.functor.obj X).obj) ((E.functor.obj Y).obj)) := by
  let _ : FiniteDimensional k (extSpace X.obj Y.obj) :=
    finiteDimensional_extSpace
      ((mem_fdRep_iff X.obj).mp (hP X.obj X.property))
      ((mem_fdRep_iff Y.obj).mp (hP Y.obj Y.property))
  let _ : FiniteDimensional k (extSpace ((E.functor.obj X).obj) ((E.functor.obj Y).obj)) :=
    finiteDimensional_extSpace
      ((mem_fdRep_iff _).mp (hR _ (E.functor.obj X).property))
      ((mem_fdRep_iff _).mp (hR _ (E.functor.obj Y).property))
  exact ⟨LinearEquiv.ofFinrankEq _ _
    (finrank_extSpace_eq_of_wideEquiv hP hR E X Y).symm⟩

end WideEquivalenceInvariants

/-! ### 2. Universe Normalization (`fdRepUliftEquiv` and `SmallQuiver`) -/

section UniverseNormalization

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- Universe-lifting functor `(fdRep.{u, v, w, u} k Q).FullSubcategory ⥤
(fdRep.{u, v, w, max u t} k Q).FullSubcategory` post-composing with `ModuleCat.uliftFunctor`. -/
noncomputable def fdRepUliftFunctor :
    (fdRep.{u, v, w, u} k Q).FullSubcategory ⥤
      (fdRep.{u, v, w, max u t} k Q).FullSubcategory where
  obj M := ⟨M.obj ⋙ ModuleCat.uliftFunctor.{t, u} k, by
    rw [mem_fdRep_iff, isFinDim_iff]
    intro x
    have _ : FiniteDimensional k (M.obj.obj x) :=
      isFinDim_iff.mp ((mem_fdRep_iff M.obj).mp M.property) x
    change FiniteDimensional k (ULift.{t, u} (M.obj.obj x))
    exact ULift.moduleEquiv.symm.finiteDimensional⟩
  map f := ObjectProperty.homMk (Functor.whiskerRight f.hom (ModuleCat.uliftFunctor.{t, u} k))
  map_id M := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    apply ModuleCat.hom_ext
    ext ⟨v⟩
    rfl))
  map_comp f g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ by
    apply ModuleCat.hom_ext
    ext ⟨v⟩
    rfl))

instance instAdditiveFdRepUliftFunctor :
    (fdRepUliftFunctor.{u, v, w, t} (k := k) (Q := Q)).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
    ModuleCat.hom_ext (LinearMap.ext fun ⟨_⟩ ↦ rfl)))

instance instLinearFdRepUliftFunctor :
    (fdRepUliftFunctor.{u, v, w, t} (k := k) (Q := Q)).Linear k where
  map_smul {_ _ _ _} := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
    ModuleCat.hom_ext (LinearMap.ext fun ⟨_⟩ ↦ rfl)))

/-- `k`-linear categorical equivalence between `(fdRep.{u, v, w, u} k Q).FullSubcategory` and
`(fdRep.{u, v, w, max u t} k Q).FullSubcategory`. -/
noncomputable def fdRepUliftEquiv :
    (fdRep.{u, v, w, u} k Q).FullSubcategory ≌
      (fdRep.{u, v, w, max u t} k Q).FullSubcategory := by
  let F := fdRepUliftFunctor.{u, v, w, t} (k := k) (Q := Q)
  let L := (Functor.whiskeringRight (Paths Q) _ _).obj (ModuleCat.uliftFunctor.{t, u} k)
  have hL : L.FullyFaithful := (ModuleCat.fullyFaithfulUliftFunctor k).whiskeringRight (Paths Q)
  have hFF : F.FullyFaithful :=
    { preimage := fun {X Y} g ↦ ObjectProperty.homMk (hL.preimage g.hom)
      map_preimage := fun {X Y} g ↦ ObjectProperty.hom_ext _ (hL.map_preimage g.hom)
      preimage_map := fun {X Y} f ↦ ObjectProperty.hom_ext _ (hL.preimage_map f.hom) }
  have _ : F.Full := hFF.full
  have _ : F.Faithful := hFF.faithful
  have _ : F.EssSurj :=
    { mem_essImage := fun Y ↦ by
        classical
        have hY : IsFinDim k Q Y.obj := (mem_fdRep_iff Y.obj).mp Y.property
        have hfd : ∀ a : Q, FiniteDimensional k (Y.obj.obj ((Paths.of Q).obj a)) :=
          fun a ↦ isFinDim_iff.mp hY a
        let d : Q → ℕ := fun a ↦ Module.finrank k (Y.obj.obj ((Paths.of Q).obj a))
        let eBasis : ∀ a : Q,
            Y.obj.obj ((Paths.of Q).obj a) ≃ₗ[k] (Fin (d a) → k) :=
          fun a ↦
            let _ := hfd a
            (Module.finBasis k (Y.obj.obj ((Paths.of Q).obj a))).equivFun
        let X₀ : QuiverRep.{u, v, w, u} k Q := Paths.lift
          { obj := fun a ↦ ModuleCat.of k (Fin (d a) → k)
            map := fun {a b} e ↦ ModuleCat.ofHom
              ((eBasis b).toLinearMap.comp
                ((Y.obj.map e.toPath).hom.comp (eBasis a).symm.toLinearMap)) }
        have hX₀ : IsFinDim k Q X₀ := isFinDim_iff.mpr fun a ↦ by
          change Q at a
          change FiniteDimensional k (Fin (d a) → k)
          infer_instance
        let X : (fdRep.{u, v, w, u} k Q).FullSubcategory := ⟨X₀, (mem_fdRep_iff X₀).mpr hX₀⟩
        let isoApp : ∀ a : Q, (F.obj X).obj.obj a ≅ Y.obj.obj a := fun a ↦
          LinearEquiv.toModuleIso (ULift.moduleEquiv.trans (eBasis a).symm)
        have hnat : ∀ {a b : Q} (e : a ⟶ b),
            (F.obj X).obj.map e.toPath ≫ (isoApp b).hom = (isoApp a).hom ≫ Y.obj.map e.toPath := by
          intro a b e
          change (ModuleCat.uliftFunctor.{t, u} k).map (X₀.map e.toPath) ≫ (isoApp b).hom =
            (isoApp a).hom ≫ Y.obj.map e.toPath
          have hmap : X₀.map e.toPath = ModuleCat.ofHom
              ((eBasis b).toLinearMap.comp
                ((Y.obj.map e.toPath).hom.comp (eBasis a).symm.toLinearMap)) :=
            Paths.lift_toPath _ e
          rw [hmap]
          apply ModuleCat.hom_ext
          ext ⟨v⟩
          exact (eBasis b).symm_apply_apply ((Y.obj.map e.toPath).hom ((eBasis a).symm v))
        let eObj : (F.obj X).obj ≅ Y.obj := Paths.liftNatIso isoApp hnat
        exact ⟨X, ⟨ObjectProperty.isoMk _ eObj⟩⟩ }
  have _ : F.IsEquivalence := {}
  exact F.asEquivalence

instance instLinearFdRepUliftEquivFunctor :
    (fdRepUliftEquiv.{u, v, w, t} (k := k) (Q := Q)).functor.Linear k :=
  instLinearFdRepUliftFunctor

/-- A `Type 0` quiver structure on `Fin (Fintype.card Q)` canonically isomorphic to a finite
quiver `Q`. -/
structure SmallQuiver (Q : Type v) [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] where
  /-- Index of the vertex in `Fin (Fintype.card Q)`. -/
  idx : Fin (Fintype.card Q)

instance instDecidableEqSmallQuiver
    {Q' : Type v} [Quiver.{w} Q'] [Fintype Q'] [∀ a b : Q', Fintype (a ⟶ b)] :
    DecidableEq (SmallQuiver Q') :=
  fun a b ↦ decidable_of_iff (a.idx = b.idx) (by cases a; cases b; simp)

section WithFintype
variable [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]

instance instFintypeSmallQuiver : Fintype (SmallQuiver Q) :=
  Fintype.ofEquiv (Fin (Fintype.card Q))
    { toFun := SmallQuiver.mk
      invFun := SmallQuiver.idx
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Vertex bijection between `SmallQuiver Q` and `Q`. -/
noncomputable def smallQuiverVertexEquiv : SmallQuiver Q ≃ Q :=
  { toFun := fun x ↦ (Fintype.equivFin Q).symm x.idx
    invFun := fun v ↦ ⟨Fintype.equivFin Q v⟩
    left_inv := fun ⟨i⟩ ↦ by simp
    right_inv := fun v ↦ by simp }

@[simp]
theorem card_smallQuiver : Fintype.card (SmallQuiver Q) = Fintype.card Q :=
  Fintype.card_congr (smallQuiverVertexEquiv (Q := Q))

/-- `Quiver.{0}` instance on `SmallQuiver Q` with arrow type `Fin (Fintype.card (v₁ ⟶ v₂))`. -/
noncomputable instance instQuiverSmallQuiver : Quiver.{0} (SmallQuiver Q) where
  Hom x y := Fin (Fintype.card (smallQuiverVertexEquiv x ⟶ smallQuiverVertexEquiv y))

noncomputable instance instFintypeSmallQuiverHom (x y : SmallQuiver Q) : Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype (Fin (Fintype.card (smallQuiverVertexEquiv x ⟶
    smallQuiverVertexEquiv y))))

/-- Arrow bijection between `(x ⟶ y)` in `SmallQuiver Q` and
`(smallQuiverVertexEquiv x ⟶ smallQuiverVertexEquiv y)` in `Q`. -/
noncomputable def smallQuiverHomEquiv (x y : SmallQuiver Q) :
    (x ⟶ y) ≃ (smallQuiverVertexEquiv x ⟶ smallQuiverVertexEquiv y) :=
  (Fintype.equivFin (smallQuiverVertexEquiv x ⟶ smallQuiverVertexEquiv y)).symm

/-- Canonical prefunctor `SmallQuiver Q ⥤q Q`. -/
noncomputable def smallQuiverToQuiver : SmallQuiver Q ⥤q Q where
  obj := smallQuiverVertexEquiv
  map {x y} a := smallQuiverHomEquiv x y a

/-- Canonical inverse prefunctor `Q ⥤q SmallQuiver Q`. -/
noncomputable def quiverToSmallQuiver : Q ⥤q SmallQuiver Q where
  obj := smallQuiverVertexEquiv.symm
  map {a b} e :=
    (smallQuiverHomEquiv (smallQuiverVertexEquiv.symm a) (smallQuiverVertexEquiv.symm b)).symm
      (Quiver.homOfEq e (smallQuiverVertexEquiv.apply_symm_apply a).symm
        (smallQuiverVertexEquiv.apply_symm_apply b).symm)

private lemma smallQuiver_homOfEq_aux {x x' y y' : SmallQuiver Q}
    (hx : x' = x) (hy : y' = y)
    (hxQ : smallQuiverVertexEquiv x = smallQuiverVertexEquiv x')
    (hyQ : smallQuiverVertexEquiv y = smallQuiverVertexEquiv y')
    (a : x ⟶ y) :
    (smallQuiverHomEquiv x' y').symm (Quiver.homOfEq (smallQuiverHomEquiv x y a) hxQ hyQ) =
      Quiver.homOfEq a hx.symm hy.symm := by
  subst hx; subst hy; simp

private lemma smallQuiver_comp_to :
    (smallQuiverToQuiver (Q := Q)) ⋙q (quiverToSmallQuiver (Q := Q)) =
      𝟭q (SmallQuiver Q) := by
  refine Prefunctor.ext' (fun x ↦ smallQuiverVertexEquiv.symm_apply_apply x) fun x y a ↦ ?_
  exact smallQuiver_homOfEq_aux
    (smallQuiverVertexEquiv.symm_apply_apply x)
    (smallQuiverVertexEquiv.symm_apply_apply y)
    (smallQuiverVertexEquiv.apply_symm_apply (smallQuiverVertexEquiv x)).symm
    (smallQuiverVertexEquiv.apply_symm_apply (smallQuiverVertexEquiv y)).symm a

private lemma to_comp_smallQuiver :
    (quiverToSmallQuiver (Q := Q)) ⋙q (smallQuiverToQuiver (Q := Q)) = 𝟭q Q := by
  refine Prefunctor.ext' (fun a ↦ smallQuiverVertexEquiv.apply_symm_apply a) fun a b e ↦ ?_
  dsimp only [Prefunctor.comp, Prefunctor.id, smallQuiverToQuiver, quiverToSmallQuiver]
  simp

/-- `SmallQuiver Q` is acyclic iff `Q` is acyclic. -/
theorem isAcyclic_smallQuiver_iff : Quiver.IsAcyclic (SmallQuiver Q) ↔ Quiver.IsAcyclic Q := by
  rw [Quiver.isAcyclic_def, Quiver.isAcyclic_def]
  constructor
  · intro hQ a p
    have hp : (quiverToSmallQuiver (Q := Q)).mapPath p = Quiver.Path.nil :=
      hQ ((quiverToSmallQuiver (Q := Q)).mapPath p)
    have hlen := congrArg Quiver.Path.length hp
    rw [Prefunctor.length_mapPath, Quiver.Path.length_nil] at hlen
    exact Quiver.Path.eq_nil_of_length_zero p hlen
  · intro hQ x p
    have hp : (smallQuiverToQuiver (Q := Q)).mapPath p = Quiver.Path.nil :=
      hQ ((smallQuiverToQuiver (Q := Q)).mapPath p)
    have hlen := congrArg Quiver.Path.length hp
    rw [Prefunctor.length_mapPath, Quiver.Path.length_nil] at hlen
    exact Quiver.Path.eq_nil_of_length_zero p hlen

/-- `k`-linear categorical equivalence `QuiverRep.{u, v, w, t} k Q ≌
QuiverRep.{u, 0, 0, t} k (SmallQuiver Q)` induced by `Cat.freeMap`. -/
noncomputable def smallQuiverRepEquiv :
    QuiverRep.{u, v, w, t} k Q ≌ QuiverRep.{u, 0, 0, t} k (SmallQuiver Q) := by
  let F_path : Paths (SmallQuiver Q) ⥤ Paths Q := Cat.freeMap (smallQuiverToQuiver (Q := Q))
  let G_path : Paths Q ⥤ Paths (SmallQuiver Q) := Cat.freeMap (quiverToSmallQuiver (Q := Q))
  have hFG : F_path ⋙ G_path = 𝟭 (Paths (SmallQuiver Q)) := by
    rw [← Cat.freeMap_comp, smallQuiver_comp_to, Cat.freeMap_id]
  have hGF : G_path ⋙ F_path = 𝟭 (Paths Q) := by
    rw [← Cat.freeMap_comp, to_comp_smallQuiver, Cat.freeMap_id]
  have hFF : F_path.FullyFaithful :=
    { preimage := fun {X Y} g ↦
        eqToHom
          (congrArg (fun H : Paths (SmallQuiver Q) ⥤ Paths (SmallQuiver Q) ↦ H.obj X) hFG).symm
          ≫ G_path.map g ≫
          eqToHom (congrArg (fun H : Paths (SmallQuiver Q) ⥤ Paths (SmallQuiver Q) ↦ H.obj Y) hFG)
      map_preimage := fun {X Y} g ↦ by
        have hg := Functor.congr_hom hGF g
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hg
        simp only [Functor.map_comp, eqToHom_map]
        rw [hg]
        simp
      preimage_map := fun {X Y} f ↦ by
        have hf := Functor.congr_hom hFG f
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hf
        rw [hf]
        simp }
  have _ : F_path.Full := hFF.full
  have _ : F_path.Faithful := hFF.faithful
  have _ : F_path.EssSurj :=
    { mem_essImage := fun Y ↦
        ⟨G_path.obj Y, ⟨eqToIso (congrArg (fun H : Paths Q ⥤ Paths Q ↦ H.obj Y) hGF)⟩⟩ }
  have _ : F_path.IsEquivalence := {}
  exact F_path.asEquivalence.congrLeft.symm

instance instLinearSmallQuiverRepEquivFunctor :
    (smallQuiverRepEquiv.{u, v, w, t} (k := k) (Q := Q)).functor.Linear k where
  map_smul {_ _ _ _} := NatTrans.ext (funext fun _ ↦ rfl)

/-- `smallQuiverRepEquiv.functor` preserves and reflects `fdRep`. -/
theorem mem_fdRep_smallQuiverRepEquiv_iff (M : QuiverRep.{u, v, w, t} k Q) :
    fdRep k (SmallQuiver Q) ((smallQuiverRepEquiv (k := k) (Q := Q)).functor.obj M) ↔
      fdRep k Q M := by
  rw [mem_fdRep_iff, mem_fdRep_iff, isFinDim_iff, isFinDim_iff]
  constructor
  · intro h a
    change Q at a
    let _ : FiniteDimensional k
        (M.obj ((Paths.of Q).obj (smallQuiverVertexEquiv (smallQuiverVertexEquiv.symm a)))) :=
      h ((Paths.of (SmallQuiver Q)).obj (smallQuiverVertexEquiv.symm a))
    have ha : smallQuiverVertexEquiv (smallQuiverVertexEquiv.symm a) = a :=
      smallQuiverVertexEquiv.apply_symm_apply a
    let eIso : M.obj ((Paths.of Q).obj (smallQuiverVertexEquiv (smallQuiverVertexEquiv.symm a))) ≅
        M.obj ((Paths.of Q).obj a) :=
      eqToIso (by rw [ha])
    exact Module.Finite.equiv eIso.toLinearEquiv
  · intro h x
    change SmallQuiver Q at x
    exact h ((Paths.of Q).obj (smallQuiverVertexEquiv x))

/-- `k`-linear equivalence between `(fdRep k Q).FullSubcategory` and
`(fdRep k (SmallQuiver Q)).FullSubcategory`. -/
noncomputable def fdRepSmallQuiverEquiv :
    (fdRep.{u, v, w, t} k Q).FullSubcategory ≌
      (fdRep.{u, 0, 0, t} k (SmallQuiver Q)).FullSubcategory :=
  (smallQuiverRepEquiv (k := k) (Q := Q)).congrFullSubcategory
    (P := fdRep.{u, v, w, t} k Q) (Q := fdRep.{u, 0, 0, t} k (SmallQuiver Q)) (by
      ext M
      exact mem_fdRep_smallQuiverRepEquiv_iff M)

instance instLinearFdRepSmallQuiverEquivFunctor :
    (fdRepSmallQuiverEquiv.{u, v, w, t} (k := k) (Q := Q)).functor.Linear k where
  map_smul {_ _ _ _} := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))

end WithFintype

end UniverseNormalization

end TauCeti.QuiverRep
