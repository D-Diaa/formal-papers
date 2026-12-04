module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.FlatDegree
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree

import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Finite Flat Direct Images, the Projection Formula, and Base Change for Intersection Numbers

Finite locally free direct images along finite, flat, locally finitely presented morphisms, Leray
cohomology and Euler-characteristic comparisons along affine morphisms, degree scaling under finite
flat covers of proper integral curves, the covariant projection formula for curve intersection
numbers, and base-field extension invariance, with concrete witnesses on `ℙ¹_ℚ`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pushforward` and
  `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pushforward_unit`: direct image of a finite
  locally free sheaf (in particular `𝒪_X`) along a finite, flat, locally finitely presented
  morphism is finite locally free.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforward`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforwardUnit`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pushforward_apply_of_fixedRank`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pushforward`, and
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pushforwardUnit`: pushforward
  functors, bundled `f_* 𝒪_X`, and pointwise/constant rank multiplication `d * r` (and `d`).
* `AlgebraicGeometry.Scheme.Hom.nonempty_cohomologyPushforwardLinearEquivOfIsAffineHom`,
  `AlgebraicGeometry.Scheme.Hom.finiteDimensional_cohomology_pushforward_iff_of_isAffineHom`,
  `AlgebraicGeometry.Scheme.Hom.finrank_cohomology_pushforward_of_isAffineHom`, and
  `AlgebraicGeometry.Scheme.Hom.eulerCharBelow_pushforward_of_isAffineHom`: `k`-linear cohomology
  isomorphism, finite-dimensionality equivalence, `finrank` equality, and truncated
  Euler-characteristic invariance along affine `Spec k`-morphisms.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_pullback_of_finrank_eq_projection_formula`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_finrank_eq_projection_formula`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_finrank_eq`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isDominant`: degree scaling
  and covariant projection formulas on proper integral and regular proper curves.
* `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isPullback`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback_of_isPullback`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_comp_of_isIso`: base-field
  extension and `k`-isomorphism invariance of curve intersection numbers.
* `TauCeti.AlgebraicGeometry.projectiveLine.intersectionNumber_id_twistingSheaf_one_rat`,
  `TauCeti.AlgebraicGeometry.projectiveLine.intersectionNumber_baseChange_twistingSheaf_one_rat`,
  `projectiveLine.intersectionNumber_dominant_id_twistingSheaf_one_ne_zero`, and
  `TauCeti.AlgebraicGeometry.projectiveLine.intersectionNumber_const_infinitySection_rat`:
  positive and contrasting non-vacuity witnesses on `projectiveLine ℚ`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

/-! ### Finite locally free direct images along finite flat morphisms -/

section FiniteFlatPushforward

private theorem projective_trans {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    [hB : Module.Projective A B] [hN : Module.Projective B N] : Module.Projective A N := by
  obtain ⟨sN, hsN⟩ := hN
  obtain ⟨sB, hsB⟩ := hB
  let i₂ : (N →₀ B) →ₗ[A] (N →₀ (B →₀ A)) := Finsupp.mapRange.linearMap sB
  let p₂ : (N →₀ (B →₀ A)) →ₗ[A] (N →₀ B) :=
    Finsupp.mapRange.linearMap (Finsupp.linearCombination A id)
  have : Module.Free A (N →₀ (B →₀ A)) := Module.Free.of_equiv (Finsupp.curryLinearEquiv A)
  refine Module.Projective.of_split (i₂.comp (sN.restrictScalars A))
    (((Finsupp.linearCombination B id).restrictScalars A).comp p₂) ?_
  ext x
  have h₂ : p₂ (i₂ (sN x)) = sN x := by ext y; simp [p₂, i₂, hsB _]
  change (Finsupp.linearCombination B id) (p₂ (i₂ (sN x))) = x
  rw [h₂]; exact hsN x

private def pullbackPushforwardChartTildeIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (U : Y.Opens) (hU : IsAffineOpen U) (E : FiniteLocallyFreeSheaf X) :
    (Scheme.Modules.pullback hU.fromSpec).obj ((Scheme.Modules.pushforward f).obj E.obj) ≅
      tilde ((ModuleCat.restrictScalars (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom).obj
        (moduleSpecΓFunctor.obj
          ((FiniteLocallyFreeSheaf.pullback (hU.preimage f).fromSpec).obj E).obj)) := by
  let hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let φ := f.appLE U (f ⁻¹ᵁ U) le_rfl
  have H : IsPullback hV.fromSpec (Spec.map φ) f hU.fromSpec :=
    (IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])).flip
  have : IsIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app E.obj) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app H E.obj
  let EV : FiniteLocallyFreeSheaf (Spec Γ(X, f ⁻¹ᵁ U)) :=
    (FiniteLocallyFreeSheaf.pullback hV.fromSpec).obj E
  let cIso : tilde (moduleSpecΓFunctor.obj EV.obj) ≅ EV.obj :=
    (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, f ⁻¹ᵁ U))).ι.mapIso
      ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv Γ(X, f ⁻¹ᵁ U)).counitIso.app EV)
  exact asIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app E.obj) ≪≫
    eqToIso (congrArg (Scheme.Modules.pushforward (Spec.map φ)).obj
      (FiniteLocallyFreeSheaf.pullback_obj_obj hV.fromSpec E).symm) ≪≫
    (Scheme.Modules.pushforward (Spec.map φ)).mapIso cIso.symm ≪≫
    (tildeRestrictScalarsIsoPushforward φ (moduleSpecΓFunctor.obj EV.obj)).symm

private theorem isFiniteLocallyFree_pullback_fromSpec_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (U : Y.affineOpens)
    (E : FiniteLocallyFreeSheaf X) :
    Scheme.Modules.isFiniteLocallyFree (Spec Γ(Y, U.1))
      ((Scheme.Modules.pullback U.2.fromSpec).obj ((Scheme.Modules.pushforward f).obj E.obj)) := by
  let φ := f.appLE U.1 (f ⁻¹ᵁ U.1) le_rfl
  let EV : FiniteLocallyFreeSheaf (Spec Γ(X, f ⁻¹ᵁ U.1)) :=
    (FiniteLocallyFreeSheaf.pullback (U.2.preimage f).fromSpec).obj E
  let N := moduleSpecΓFunctor.obj EV.obj
  obtain ⟨hNfin, hNproj⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ EV
  let _ : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := φ.hom.toAlgebra
  have hBfin : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := by
    have hf := f.finite_app U.1 U.2; rwa [Scheme.Hom.app_eq_appLE] at hf
  have hBproj : Module.Projective Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := by
    have hp := f.projective_app U; rwa [Scheme.Hom.app_eq_appLE] at hp
  let N_A := (ModuleCat.restrictScalars φ.hom).obj N
  have : IsScalarTower Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) N_A := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite Γ(X, f ⁻¹ᵁ U.1) N_A := hNfin
  have : Module.Projective Γ(X, f ⁻¹ᵁ U.1) N_A := hNproj
  have hNA_fin : Module.Finite Γ(Y, U.1) N_A := .trans Γ(X, f ⁻¹ᵁ U.1) N_A
  have hNA_proj : Module.Projective Γ(Y, U.1) N_A :=
    projective_trans (A := Γ(Y, U.1)) (B := Γ(X, f ⁻¹ᵁ U.1)) (N := N_A)
  exact (Scheme.Modules.isFiniteLocallyFree (Spec Γ(Y, U.1))).prop_of_iso
    (pullbackPushforwardChartTildeIso f U.1 U.2 E).symm
    ((isFiniteLocallyFree_tilde_iff N_A).mpr ⟨hNA_fin, hNA_proj⟩)

namespace AlgebraicGeometry.Scheme.Modules

/-- Direct image along a finite, flat, locally finitely presented morphism preserves finite locally
free sheaves. -/
theorem isFiniteLocallyFree_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (E : FiniteLocallyFreeSheaf X) :
    Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pushforward f).obj E.obj) := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y.affineOpens (fun V ↦ Spec Γ(Y, V.1))
    (fun V ↦ V.2.fromSpec) (fun z ↦ by
      obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
      obtain ⟨p, hp⟩ : z ∈ Set.range hW.fromSpec := by rwa [hW.range_fromSpec]
      exact ⟨⟨W, hW⟩, p, hp⟩) (fun V ↦ V.2.isOpenImmersion_fromSpec)
  exact (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 _).mpr
    (fun V ↦ isFiniteLocallyFree_pullback_fromSpec_pushforward f V E)

/-- For a finite, flat, locally finitely presented morphism `f : X ⟶ Y`, `f_* 𝒪_X` is finite
locally free. -/
theorem isFiniteLocallyFree_pushforward_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] :
    Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)) :=
  isFiniteLocallyFree_pushforward f (𝟙_ (FiniteLocallyFreeSheaf X))

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- The direct-image functor `FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf Y` along a finite,
flat, locally finitely presented morphism `f : X ⟶ Y`. -/
def pushforward : FiniteLocallyFreeSheaf X ⥤ FiniteLocallyFreeSheaf Y :=
  (Scheme.Modules.isFiniteLocallyFree Y).lift
    ((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ Scheme.Modules.pushforward f)
    (Scheme.Modules.isFiniteLocallyFree_pushforward f)

/-- Definitional unfolding of `FiniteLocallyFreeSheaf.pushforward f` as the subcategory lift of
`Scheme.Modules.pushforward f`. -/
lemma pushforward_def : pushforward f = (Scheme.Modules.isFiniteLocallyFree Y).lift
    ((Scheme.Modules.isFiniteLocallyFree X).ι ⋙ Scheme.Modules.pushforward f)
    (Scheme.Modules.isFiniteLocallyFree_pushforward f) := (rfl)

/-- The underlying `𝒪_Y`-module of `(pushforward f).obj E` is `(Scheme.Modules.pushforward f).obj
E.obj`. -/
@[simp, grind =] lemma pushforward_obj_obj (E : FiniteLocallyFreeSheaf X) :
    ((pushforward f).obj E).obj = (Scheme.Modules.pushforward f).obj E.obj := (rfl)

/-- The underlying `𝒪_Y`-module morphism of `(pushforward f).map φ` is
`(Scheme.Modules.pushforward f).map φ.hom` (conjugated by `eqToHom`). -/
@[simp, grind =] lemma pushforward_map_hom {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    ((pushforward f).map φ).hom =
      eqToHom (pushforward_obj_obj f E) ≫ (Scheme.Modules.pushforward f).map φ.hom ≫
        eqToHom (pushforward_obj_obj f F).symm :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- The direct image `f_* 𝒪_X` along a finite, flat, locally finitely presented morphism `f`,
bundled as a finite locally free sheaf. -/
def pushforwardUnit : FiniteLocallyFreeSheaf Y :=
  (pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))

/-- Definitional unfolding of `pushforwardUnit f` as `(pushforward f).obj (𝟙_ _)`. -/
lemma pushforwardUnit_def :
    pushforwardUnit f = (pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)) := (rfl)

/-- The underlying `𝒪_Y`-module of `pushforwardUnit f` is `(Scheme.Modules.pushforward f).obj
(𝟙_ X.Modules)`. -/
@[simp, grind =] lemma pushforwardUnit_obj :
    (pushforwardUnit f).obj = (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) := (rfl)

/-- At each `y : Y`, the rank of `f_* E` for a constant-rank `r` bundle `E` along a finite, flat,
locally finitely presented morphism `f : X ⟶ Y` equals `f.finrank y * r`. -/
theorem rank_pushforward_apply_of_fixedRank {r : ℕ} (E : FixedRank X r) (y : Y) :
    ((pushforward f).obj E.obj).rank y = f.finrank y * r := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  obtain ⟨p, rfl⟩ : y ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  rw [← rank_pullback_apply hU.fromSpec]
  let hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let φ := f.appLE U (f ⁻¹ᵁ U) le_rfl
  have H : IsPullback (Spec.map φ) hV.fromSpec hU.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hfin : IsFinite (Spec.map φ) := MorphismProperty.of_isPullback H.flip ‹_›
  have hflat : Flat (Spec.map φ) := MorphismProperty.of_isPullback H.flip ‹_›
  let EV : FiniteLocallyFreeSheaf (Spec Γ(X, f ⁻¹ᵁ U)) := (pullback hV.fromSpec).obj E.obj
  let N := moduleSpecΓFunctor.obj EV.obj
  obtain ⟨hNfin, hNproj⟩ := finite_projective_moduleSpecΓ EV
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := φ.hom.toAlgebra
  have hBfin : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (IsFinite.SpecMap_iff φ).mp hfin
  have hBflat : Module.Flat Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := Flat.SpecMap_iff.mp hflat
  have hBproj : Module.Projective Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by
    have hp := f.projective_app ⟨U, hU⟩; rwa [Scheme.Hom.app_eq_appLE] at hp
  let N_A := (ModuleCat.restrictScalars φ.hom).obj N
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) N_A := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite Γ(X, f ⁻¹ᵁ U) N_A := hNfin
  have : Module.Projective Γ(X, f ⁻¹ᵁ U) N_A := hNproj
  have hNA_fin : Module.Finite Γ(Y, U) N_A := .trans Γ(X, f ⁻¹ᵁ U) N_A
  have hNA_proj : Module.Projective Γ(Y, U) N_A :=
    projective_trans (A := Γ(Y, U)) (B := Γ(X, f ⁻¹ᵁ U)) (N := N_A)
  let M_fp : (TauCeti.finiteProjectiveModules Γ(Y, U)).FullSubcategory :=
    ⟨N_A, TauCeti.finiteProjectiveModules_iff.mpr ⟨hNA_fin, hNA_proj⟩⟩
  have heq : ((pullback hU.fromSpec).obj ((pushforward f).obj E.obj)).rank p =
      ((finiteProjectiveEquiv Γ(Y, U)).functor.obj M_fp).rank p :=
    DFunLike.congr_fun (rank_eq_of_iso (eqToIso (pullback_obj_obj _ _) ≪≫
      pullbackPushforwardChartTildeIso f U hU E.obj)) p
  rw [heq, rank_finiteProjectiveEquiv_functor_obj_apply]
  change Module.rankAtStalk (R := Γ(Y, U)) N_A p = _
  have hN_rank (q : PrimeSpectrum Γ(X, f ⁻¹ᵁ U)) :
      Module.rankAtStalk (R := Γ(X, f ⁻¹ᵁ U)) N_A q = r := by
    let q' : Spec Γ(X, f ⁻¹ᵁ U) := q
    exact (rank_apply_eq_rankAtStalk EV q').symm.trans
      ((rank_pullback_apply hV.fromSpec E.obj q').trans (FixedRank.rank_apply E (hV.fromSpec q')))
  rw [TauCeti.Module.rankAtStalk_eq_mul_of_rankAtStalk_eq (A := Γ(X, f ⁻¹ᵁ U)) hN_rank p, mul_comm]
  congr 1
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ H.flip,
    Scheme.Hom.finrank_SpecMap_eq_finrank hBfin hBflat,
    ← RingHom.algebraMap_toAlgebra φ.hom, RingHom.finrank_algebraMap]

namespace FixedRank

/-- Pushforward of constant-rank `r` finite locally free sheaves along a finite, flat, locally
finitely presented morphism `f : X ⟶ Y` of constant rank `d`, landing in rank `d * r`. -/
def pushforward {d r : ℕ} (hf : ∀ y : Y, f.finrank y = d) :
    FixedRank X r ⥤ FixedRank Y (d * r) :=
  (isConstantRank Y (d * r)).lift
    ((isConstantRank X r).ι ⋙ FiniteLocallyFreeSheaf.pushforward f)
    fun E ↦ (isConstantRank_iff _ _).mpr fun y ↦ by
      rw [Functor.comp_obj, ObjectProperty.ι_obj, rank_pushforward_apply_of_fixedRank, hf y]

/-- Definitional unfolding of `FixedRank.pushforward f hf` as the constant-rank subcategory lift of
`FiniteLocallyFreeSheaf.pushforward f`. -/
lemma pushforward_def {d r : ℕ} (hf : ∀ y : Y, f.finrank y = d) :
    pushforward f (r := r) hf = (isConstantRank Y (d * r)).lift
      ((isConstantRank X r).ι ⋙ FiniteLocallyFreeSheaf.pushforward f)
      (fun E ↦ (isConstantRank_iff _ _).mpr fun y ↦ by
        rw [Functor.comp_obj, ObjectProperty.ι_obj, rank_pushforward_apply_of_fixedRank, hf y]) :=
  (rfl)

/-- The underlying `FiniteLocallyFreeSheaf` of `(FixedRank.pushforward f hf).obj E` is
`(FiniteLocallyFreeSheaf.pushforward f).obj E.obj`. -/
@[simp, grind =] lemma pushforward_obj_obj {d r : ℕ} (hf : ∀ y : Y, f.finrank y = d)
    (E : FixedRank X r) :
    ((pushforward f hf).obj E).obj = (FiniteLocallyFreeSheaf.pushforward f).obj E.obj := (rfl)

/-- The underlying morphism of `(FixedRank.pushforward f hf).map φ` is
`(FiniteLocallyFreeSheaf.pushforward f).map φ.hom` (conjugated by `eqToHom`). -/
@[simp, grind =] lemma pushforward_map_hom {d r : ℕ} (hf : ∀ y : Y, f.finrank y = d)
    {E F : FixedRank X r}
    (φ : E ⟶ F) :
    ((pushforward f hf).map φ).hom =
      eqToHom (pushforward_obj_obj f hf E) ≫
        (FiniteLocallyFreeSheaf.pushforward f).map φ.hom ≫
        eqToHom (pushforward_obj_obj f hf F).symm :=
  ((Category.id_comp _).trans (congrArg _ (Category.comp_id _))).symm

/-- For a finite, flat, locally finitely presented morphism `f : X ⟶ Y` of constant rank `d` at
every point of `Y`, the direct image `f_* 𝒪_X` has constant rank `d` on `Y`. -/
def pushforwardUnit {d : ℕ} (hf : ∀ y : Y, f.finrank y = d) : FixedRank Y d :=
  ⟨FiniteLocallyFreeSheaf.pushforwardUnit f, (isConstantRank_iff _ _).mpr fun y ↦ by
    let O1 : FixedRank X 1 := (InvertibleSheaf.toFixedRankOne X).obj (InvertibleSheaf.trivial X)
    have h1 := rank_pushforward_apply_of_fixedRank f O1 y
    rw [hf y, mul_one] at h1
    have heq := rank_eq_of_iso (E := FiniteLocallyFreeSheaf.pushforwardUnit f)
      (F := (FiniteLocallyFreeSheaf.pushforward f).obj O1.obj)
      (eqToIso (pushforwardUnit_obj f) ≪≫
        (Scheme.Modules.pushforward f).mapIso (InvertibleSheaf.trivialObjIsoUnit X).symm ≪≫
        eqToIso (by
          rw [FiniteLocallyFreeSheaf.pushforward_obj_obj, InvertibleSheaf.toFixedRankOne_obj_obj,
            ObjectProperty.ιOfLE_obj_obj]))
    exact (DFunLike.congr_fun heq y).trans h1⟩

/-- The underlying `FiniteLocallyFreeSheaf` of `FixedRank.pushforwardUnit f hf` is
`FiniteLocallyFreeSheaf.pushforwardUnit f`. -/
lemma pushforwardUnit_def {d : ℕ} (hf : ∀ y : Y, f.finrank y = d) :
    (pushforwardUnit f hf).obj = FiniteLocallyFreeSheaf.pushforwardUnit f := (rfl)

/-- The underlying `𝒪_Y`-module of `FixedRank.pushforwardUnit f hf` is
`(Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)`. -/
@[simp, grind =] lemma pushforwardUnit_obj_obj {d : ℕ} (hf : ∀ y : Y, f.finrank y = d) :
    (pushforwardUnit f hf).obj.obj = (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) := (rfl)

end FixedRank

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end FiniteFlatPushforward

/-! ### Cohomology and Euler characteristic along affine morphisms -/

namespace AlgebraicGeometry.Scheme.Hom

section AffineCohomology

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [Scheme.Over Y (Spec (.of k))] (f : X ⟶ Y) [CompactSpace Y]
  [IsAffineHom (pullback.diagonal (terminal.from Y))] [IsAffineHom f]
  [Scheme.Hom.IsOver f (Spec (.of k))] (M : X.Modules) [M.IsQuasicoherent]

/-- Along an affine `Spec k`-morphism `f : X ⟶ Y` into a quasi-compact `Y` with affine diagonal,
`H^q(Y, f_* M) ≃ₗ[k] H^q(X, M)` is nonempty for every quasi-coherent `𝒪_X`-module `M`. -/
theorem nonempty_cohomologyPushforwardLinearEquivOfIsAffineHom (q : ℕ) :
    Nonempty (Scheme.Modules.Cohomology ((Scheme.Modules.pushforward f).obj M) q ≃ₗ[k]
      Scheme.Modules.Cohomology M q) := by
  let 𝒰 := Y.affineCover.finiteSubcover
  exact ⟨f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom
    (fun i : 𝒰.I₀ ↦ (𝒰.f i).opensRange) (fun i ↦ isAffineOpen_opensRange (𝒰.f i))
    𝒰.iSup_opensRange k M q⟩

/-- Along an affine `Spec k`-morphism `f : X ⟶ Y` into a quasi-compact `Y` with affine diagonal,
`H^q(Y, f_* M)` is finite-dimensional over `k` iff `H^q(X, M)` is, for quasi-coherent `M`. -/
@[simp] theorem finiteDimensional_cohomology_pushforward_iff_of_isAffineHom (q : ℕ) :
    FiniteDimensional k (Scheme.Modules.Cohomology ((Scheme.Modules.pushforward f).obj M) q) ↔
      FiniteDimensional k (Scheme.Modules.Cohomology M q) := by
  obtain ⟨e⟩ := f.nonempty_cohomologyPushforwardLinearEquivOfIsAffineHom k M q
  exact Module.Finite.equiv_iff e

/-- Along an affine `Spec k`-morphism `f : X ⟶ Y` into a quasi-compact `Y` with affine diagonal,
`dim_k H^q(Y, f_* M) = dim_k H^q(X, M)` for every quasi-coherent `𝒪_X`-module `M`. -/
@[simp] theorem finrank_cohomology_pushforward_of_isAffineHom (q : ℕ) :
    Module.finrank k (Scheme.Modules.Cohomology ((Scheme.Modules.pushforward f).obj M) q) =
      Module.finrank k (Scheme.Modules.Cohomology M q) := by
  obtain ⟨e⟩ := f.nonempty_cohomologyPushforwardLinearEquivOfIsAffineHom k M q
  exact e.finrank_eq

/-- Along an affine `Spec k`-morphism `f : X ⟶ Y` into a quasi-compact `Y` with affine diagonal,
`χ_{k,<n}(Y, f_* M) = χ_{k,<n}(X, M)` for every quasi-coherent `M` and truncation `n : ℕ`. -/
@[simp, grind =] theorem eulerCharBelow_pushforward_of_isAffineHom (n : ℕ) :
    Scheme.Modules.eulerCharBelow k Y ((Scheme.Modules.pushforward f).obj M) n =
      Scheme.Modules.eulerCharBelow k X M n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_succ, ih,
      f.finrank_cohomology_pushforward_of_isAffineHom k M n]

end AffineCohomology

end AlgebraicGeometry.Scheme.Hom

/-! ### Degree scaling and the covariant projection formula on curves -/

namespace TauCeti.AlgebraicGeometry

section DegreeScaling

variable (k : Type u) [Field k] {C C' : Scheme.{u}} [Scheme.Over C (Spec (.of k))]
  [Scheme.Over C' (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (C ↘ Spec (.of k))] [IsIntegral C]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 0)]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 1)]

/-- Under a finite, flat, locally finitely presented `Spec k`-morphism `f : C' ⟶ C` of constant
rank `d` at every point of an integral scheme `C` proper over `k` of relative dimension at most
one (with finite-dimensional `H⁰` and `H¹` of `𝒪_C` and `𝒪_{C'}`), the Euler-characteristic degree
of the pullback of any invertible sheaf `L` on `C` scales by `d`: `deg_k(f^* L) = d · deg_k(L)`. -/
theorem InvertibleSheaf.eulerDegree_pullback_of_finrank_eq_projection_formula (f : C' ⟶ C)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {d : ℕ}
    (hf : ∀ y : C, f.finrank y = d) (L : InvertibleSheaf C) :
    ((InvertibleSheaf.pullback f).obj L).eulerDegree k = d * L.eulerDegree k := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : IsSeparated (terminal.from C) := by
    rw [← terminal.comp_from (C ↘ Spec (.of k))]; infer_instance
  let E : FiniteLocallyFreeSheaf.FixedRank C d :=
    FiniteLocallyFreeSheaf.FixedRank.pushforwardUnit f hf
  let eUnit : E.obj.obj ≅ (Scheme.Modules.pushforward f).obj (InvertibleSheaf.trivial C').obj :=
    eqToIso (FiniteLocallyFreeSheaf.FixedRank.pushforwardUnit_obj_obj f hf) ≪≫
      (Scheme.Modules.pushforward f).mapIso (InvertibleSheaf.trivialObjIsoUnit C').symm
  have hE0 : FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k eUnit 0).mpr
      ((f.finiteDimensional_cohomology_pushforward_iff_of_isAffineHom k
        (InvertibleSheaf.trivial C').obj 0).mpr inferInstance)
  have hE1 : FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k eUnit 1).mpr
      ((f.finiteDimensional_cohomology_pushforward_iff_of_isAffineHom k
        (InvertibleSheaf.trivial C').obj 1).mpr inferInstance)
  have htwist := FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_twist k E L
  rw [FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def,
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def] at htwist
  let eProj : (E.twist L).obj.obj ≅
      (Scheme.Modules.pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj :=
    eqToIso (FiniteLocallyFreeSheaf.FixedRank.twist_obj_obj E L) ≪≫
      whiskerRightIso (eqToIso (FiniteLocallyFreeSheaf.FixedRank.pushforwardUnit_obj_obj f hf))
        L.obj ≪≫
      (β_ _ _) ≪≫
      FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f
        ((InvertibleSheaf.toFiniteLocallyFree C).obj L) ≪≫
      eqToIso (by
        simp only [FiniteLocallyFreeSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]; rfl)
  have : ((InvertibleSheaf.pullback f).obj L).obj.IsQuasicoherent :=
    inferInstanceAs
      (((InvertibleSheaf.toFiniteLocallyFree C').obj ((InvertibleSheaf.pullback f).obj L)).obj
        |>.IsQuasicoherent)
  have hchiE : Scheme.Modules.eulerCharBelow k C E.obj.obj 2 =
      Scheme.Modules.eulerCharBelow k C' (InvertibleSheaf.trivial C').obj 2 :=
    (Scheme.Modules.eulerCharBelow_congr k eUnit 2).trans
      (f.eulerCharBelow_pushforward_of_isAffineHom k (InvertibleSheaf.trivial C').obj 2)
  have hchiEL : Scheme.Modules.eulerCharBelow k C (E.twist L).obj.obj 2 =
      Scheme.Modules.eulerCharBelow k C' ((InvertibleSheaf.pullback f).obj L).obj 2 :=
    (Scheme.Modules.eulerCharBelow_congr k eProj 2).trans
      (f.eulerCharBelow_pushforward_of_isAffineHom k ((InvertibleSheaf.pullback f).obj L).obj 2)
  rw [hchiEL, hchiE] at htwist
  rw [InvertibleSheaf.eulerDegree_def]; linarith

/-- Under a finite, flat, locally finitely presented `Spec k`-morphism `f : C' ⟶ C` of constant
rank `d` on an integral scheme `C` proper over `k` of relative dimension at most one (with
finite-dimensional `H⁰` and `H¹` of `𝒪_C` and `𝒪_{C'}`), `deg_k(f^* a) = d · deg_k(a)`. -/
theorem LineBundleClass.eulerDegree_pullback_of_finrank_eq_projection_formula (f : C' ⟶ C)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {d : ℕ}
    (hf : ∀ y : C, f.finrank y = d) (a : LineBundleClass C) :
    LineBundleClass.eulerDegree k (LineBundleClass.pullback f a) =
      d * LineBundleClass.eulerDegree k a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    InvertibleSheaf.eulerDegree_pullback_of_finrank_eq_projection_formula k f hf L]

/-- **Covariant projection formula for curve intersection numbers (constant-rank finite flat
case).** Let `C` be an integral scheme proper over `k` of relative dimension at most one, let `C'`
be a `k`-scheme with `H⁰` and `H¹` of `𝒪_C` and `𝒪_{C'}` finite-dimensional over `k`, and let
`f : C' ⟶ C` be a finite, flat, locally finitely presented `Spec k`-morphism of constant rank `d`
on `C`. For every morphism `ι : C ⟶ X` and every line-bundle class `a ∈ Pic(X)`,
`(a · (f ≫ ι))_k = d · (a · ι)_k`. -/
theorem LineBundleClass.intersectionNumber_comp_of_finrank_eq {X : Scheme.{u}} (f : C' ⟶ C)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] {d : ℕ}
    (hf : ∀ y : C, f.finrank y = d) (ι : C ⟶ X) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber k (f ≫ ι) a =
      d * LineBundleClass.intersectionNumber k ι a := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp,
      LineBundleClass.eulerDegree_pullback_of_finrank_eq_projection_formula k f hf]

end DegreeScaling

section DominantCurveProjection

private theorem isFinite_flat_locallyOfFinitePresentation_of_isDominant (k : Type u) [Field k]
    {C C' : Scheme.{u}} [Scheme.Over C (Spec (.of k))] [Scheme.Over C' (Spec (.of k))]
    [@Scheme.IsCurveOver C k _ _] [@Scheme.IsCurveOver C' k _ _]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (f : C' ⟶ C) [Scheme.Hom.IsOver f (Spec (.of k))] [IsDominant f] :
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f := by
  have hcomp : f ≫ (C ↘ Spec (.of k)) = C' ↘ Spec (.of k) :=
    (Scheme.Hom.isOver_iff (Spec (.of k))).mp inferInstance
  have hprop : IsProper f := by
    have : IsProper (f ≫ (C ↘ Spec (.of k))) := by rw [hcomp]; infer_instance
    exact IsProper.of_comp f (C ↘ Spec (.of k))
  have hlfp : LocallyOfFinitePresentation f :=
    locallyOfFinitePresentation_of_comp f (C ↘ Spec (.of k)) (hfg := by rw [hcomp]; infer_instance)
  have : ∀ y : C, ValuationRing (C.presheaf.stalk y) := Scheme.IsCurveOver.valuationRing_stalk k C
  have hflat : Flat f := f.flat_of_isDominant_of_valuationRing
  have hNoethC' : IsNoetherian C' := Scheme.IsCurveOver.isNoetherian k C'
  have hCdim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := C)
  have hC'dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := C')
  have hgen (x : C') (hx : f x = genericPoint C) : x = genericPoint C' := by
    by_contra hne
    have hx1 : Order.coheight x = 1 :=
      (Scheme.coheight_eq_one_iff_ne_genericPoint hC'dim.le).mpr hne
    have hx_cl : IsClosed ({x} : Set C') :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        (Scheme.IsCurveOver.coheight_le_one (k := k)) hx1
    have hfy_cl : IsClosed ({f x} : Set C) := by
      rw [← Set.image_singleton]; exact f.isClosedMap _ hx_cl
    rw [hx] at hfy_cl
    have hall (z : C) : z = genericPoint C := (genericPoint_specializes z).mem_closed hfy_cl rfl
    have hle : ⨆ z : C, (Order.coheight z : WithBot ℕ∞) ≤ 0 := iSup_le fun z ↦ by
      rw [hall z, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint]; rfl
    rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight, hCdim] at hle
    exact absurd hle (by decide)
  have hlqf : LocallyQuasiFinite f := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦ ?_
    by_cases hy : y = genericPoint C
    · subst hy
      exact Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ (hgen x₁ hx₁).trans (hgen x₂ hx₂).symm
    · have hy1 : Order.coheight y = 1 :=
        (Scheme.coheight_eq_one_iff_ne_genericPoint hCdim.le).mpr hy
      have hy_cl : IsClosed ({y} : Set C) :=
        TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
          (Scheme.IsCurveOver.coheight_le_one (k := k)) hy1
      let U : C'.Opens := ⟨(f ⁻¹' {y})ᶜ, (hy_cl.preimage f.continuous).isOpen_compl⟩
      have hU : Nonempty U :=
        ⟨⟨genericPoint C', fun h ↦ hy (h.symm.trans f.genericPoint_eq_of_isDominant)⟩⟩
      refine ((CodimensionOnePoint.finite_setOfPred_notMem U).image Subtype.val).subset fun x hx ↦
        ?_
      have hxne : x ≠ genericPoint C' := fun h ↦ by
        subst h; exact hy (hx.symm.trans f.genericPoint_eq_of_isDominant)
      have hx1 : Order.coheight x = 1 :=
        (Scheme.coheight_eq_one_iff_ne_genericPoint hC'dim.le).mpr hxne
      exact ⟨⟨x, hx1⟩, fun hU' ↦ hU' hx, rfl⟩
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f, hflat, hlfp⟩

/-- **Covariant projection formula for dominant morphisms of curves.** Let `C'` and `C` be curves
over `k` such that the codimension-one stalks of `C` are discrete valuation rings, let `f : C' ⟶ C`
be a dominant `k`-morphism, and let `ι : C ⟶ X` be any morphism to a scheme `X`. Then for every
line-bundle class `a ∈ Pic(X)`, `(a · (f ≫ ι))_k = [k(C') : f^* k(C)] · (a · ι)_k`. -/
theorem LineBundleClass.intersectionNumber_comp_of_isDominant (k : Type u) [Field k]
    {X C C' : Scheme.{u}} [Scheme.Over C (Spec (.of k))] [Scheme.Over C' (Spec (.of k))]
    [@Scheme.IsCurveOver C k _ _] [@Scheme.IsCurveOver C' k _ _]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    (f : C' ⟶ C) [Scheme.Hom.IsOver f (Spec (.of k))] [IsDominant f]
    (ι : C ⟶ X) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber k (f ≫ ι) a =
      (Module.finrank f.functionFieldMap.hom.fieldRange C'.functionField : ℤ) *
        LineBundleClass.intersectionNumber k ι a := by
  obtain ⟨hfin, hflat, hlfp⟩ := isFinite_flat_locallyOfFinitePresentation_of_isDominant k f
  have hrelC : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := C)).le
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : IsSeparated (terminal.from C) := by
    rw [← terminal.comp_from (C ↘ Spec (.of k))]; infer_instance
  let OC : FiniteLocallyFreeSheaf C :=
    (InvertibleSheaf.toFiniteLocallyFree C).obj (InvertibleSheaf.trivial C)
  have hC0 : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k OC.obj 0
  have hC1 : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k OC.obj 1
  let E0 := (FiniteLocallyFreeSheaf.pushforward f).obj
    ((InvertibleSheaf.toFiniteLocallyFree C').obj (InvertibleSheaf.trivial C'))
  let eE0 : E0.obj ≅ (Scheme.Modules.pushforward f).obj (InvertibleSheaf.trivial C').obj :=
    eqToIso (by rw [FiniteLocallyFreeSheaf.pushforward_obj_obj, ObjectProperty.ιOfLE_obj_obj])
  have hC'0 : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 0) :=
    (f.finiteDimensional_cohomology_pushforward_iff_of_isAffineHom k
      (InvertibleSheaf.trivial C').obj 0).mp
      ((Scheme.Modules.finiteDimensional_cohomology_congr k eE0 0).mp
        (Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k E0.obj 0))
  have hC'1 : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C').obj 1) :=
    (f.finiteDimensional_cohomology_pushforward_iff_of_isAffineHom k
      (InvertibleSheaf.trivial C').obj 1).mp
      ((Scheme.Modules.finiteDimensional_cohomology_congr k eE0 1).mp
        (Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k E0.obj 1))
  exact LineBundleClass.intersectionNumber_comp_of_finrank_eq k f
    (fun y ↦ f.finrank_eq_finrank_fieldRange_functionFieldMap y) ι a

end DominantCurveProjection

/-! ### Invariance of intersection numbers under base-field extension -/

section BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {C C_K X X_K : Scheme.{u}} [Scheme.Over C (Spec (.of k))] [Scheme.Over C_K (Spec (.of K))]
  {p : C_K ⟶ C}

/-- **Base-field extension invariance of intersection numbers.** If `C` is a quasi-compact
`k`-scheme with affine diagonal and `p : C_K ⟶ C` is the projection of a Cartesian base-change
square along `Spec K ⟶ Spec k` for a field extension `K / k`, then for every morphism `ι : C ⟶ X`
and every line-bundle class `a ∈ Pic(X)`, `(a · (p ≫ ι))_K = (a · ι)_k`. -/
theorem LineBundleClass.intersectionNumber_comp_of_isPullback
    (H : IsPullback p (C_K ↘ Spec (.of K)) (C ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [CompactSpace C] [IsAffineHom (pullback.diagonal (terminal.from C))]
    (ι : C ⟶ X) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber K (p ≫ ι) a = LineBundleClass.intersectionNumber k ι a := by
  have : QuasiSeparatedSpace C := (quasiSeparatedSpace_iff_quasiSeparated C).mpr ⟨inferInstance⟩
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp, LineBundleClass.eulerDegree_pullback H]

/-- **Base-field extension invariance with pulled-back target.** Under a Cartesian base-change
square `C_K ⟶ C` over `Spec K ⟶ Spec k` on a quasi-compact `k`-scheme `C` with affine diagonal, if
`q : X_K ⟶ X` and `ι_K : C_K ⟶ X_K` satisfy `ι_K ≫ q = p ≫ ι`, then
`(q^* a · ι_K)_K = (a · ι)_k` for every `a ∈ Pic(X)`. -/
theorem LineBundleClass.intersectionNumber_pullback_of_isPullback
    (H : IsPullback p (C_K ↘ Spec (.of K)) (C ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [CompactSpace C] [IsAffineHom (pullback.diagonal (terminal.from C))]
    (ι : C ⟶ X) (q : X_K ⟶ X) (ι_K : C_K ⟶ X_K) (w : ι_K ≫ q = p ≫ ι)
    (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber K ι_K (LineBundleClass.pullback q a) =
      LineBundleClass.intersectionNumber k ι a := by
  rw [LineBundleClass.intersectionNumber_pullback, w,
    LineBundleClass.intersectionNumber_comp_of_isPullback H]

/-- **Isomorphism invariance of curve intersection numbers.** Precomposing `ι : C ⟶ X` with an
isomorphism `e : C' ⟶ C` over `Spec k` leaves `(a · ι)_k` unchanged when `C` is quasi-compact with
affine diagonal. -/
theorem LineBundleClass.intersectionNumber_comp_of_isIso {C' : Scheme.{u}}
    [Scheme.Over C' (Spec (.of k))] [CompactSpace C]
    [IsAffineHom (pullback.diagonal (terminal.from C))]
    (e : C' ⟶ C) [IsIso e] (he : e ≫ (C ↘ Spec (.of k)) = C' ↘ Spec (.of k))
    (ι : C ⟶ X) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber k (e ≫ ι) a = LineBundleClass.intersectionNumber k ι a := by
  have : QuasiSeparatedSpace C := (quasiSeparatedSpace_iff_quasiSeparated C).mpr ⟨inferInstance⟩
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp, LineBundleClass.eulerDegree_pullback_of_isIso e he]

end BaseChange

/-! ### Non-vacuity witnesses on the rational projective line -/

namespace projectiveLine

/-- Positive witness on `projectiveLine ℚ`: intersecting `[𝒪(1)]` with `𝟙 (projectiveLine ℚ)`
yields `1`. -/
theorem intersectionNumber_id_twistingSheaf_one_rat :
    LineBundleClass.intersectionNumber ℚ (𝟙 (projectiveLine ℚ))
      (LineBundleClass.mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_id,
    LineBundleClass.eulerDegree_mk, eulerDegree_twistingSheaf]

/-- Base-extension witness on `projectiveLine ℚ`: for any field extension `K / ℚ`, intersecting
`[𝒪_{ℙ¹_ℚ}(1)]` with `baseChangeProjection ℚ K : projectiveLine K ⟶ projectiveLine ℚ` over `K`
equals `1` (hence is nonzero). -/
theorem intersectionNumber_baseChange_twistingSheaf_one_rat (K : Type) [Field K] [Algebra ℚ K] :
    LineBundleClass.intersectionNumber K (baseChangeProjection ℚ K)
      (LineBundleClass.mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩) = 1 := by
  have : CompactSpace (projectiveLine ℚ) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveLine ℚ ↘ Spec (.of ℚ))
  have : IsSeparated (terminal.from (projectiveLine ℚ)) := by
    rw [← terminal.comp_from (projectiveLine ℚ ↘ Spec (.of ℚ))]; infer_instance
  have h := LineBundleClass.intersectionNumber_comp_of_isPullback
    (isPullback_baseChangeProjection ℚ K) (𝟙 (projectiveLine ℚ))
    (LineBundleClass.mk ⟨Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩)
  rwa [Category.comp_id, intersectionNumber_id_twistingSheaf_one_rat] at h

/-- Active dominant-cover witness on `projectiveLine ℚ`: `[𝒪(1)]` paired along the dominant
`ℚ`-endomorphism `𝟙 (projectiveLine ℚ)` has nonzero intersection number `1 ≠ 0` under the
dominant curve projection formula. -/
theorem intersectionNumber_dominant_id_twistingSheaf_one_ne_zero :
    LineBundleClass.intersectionNumber ℚ (𝟙 (projectiveLine ℚ) ≫ 𝟙 (projectiveLine ℚ))
      (LineBundleClass.mk ⟨Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩) ≠ 0 := by
  let idP1 : projectiveLine ℚ ⟶ projectiveLine ℚ := 𝟙 (projectiveLine ℚ)
  change LineBundleClass.intersectionNumber ℚ (idP1 ≫ idP1) _ ≠ 0
  rw [LineBundleClass.intersectionNumber_comp_of_isDominant ℚ idP1 idP1,
    intersectionNumber_id_twistingSheaf_one_rat, mul_one,
    ← Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap idP1
      (genericPoint (projectiveLine ℚ))]
  have hpos : 1 ≤ Scheme.Hom.finrank idP1 (genericPoint (projectiveLine ℚ)) := by
    simpa [idP1] using Scheme.Hom.one_le_finrank_map idP1 (genericPoint (projectiveLine ℚ))
  omega

/-- Contrasting constant-morphism witness on `projectiveLine ℚ`: any line-bundle class `a` on
`projectiveLine ℚ` has intersection number `0` along the constant map factoring through the
infinity section `Spec ℚ ⟶ projectiveLine ℚ`, in contrast to `1` for `[𝒪(1)]` along `𝟙`. -/
theorem intersectionNumber_const_infinitySection_rat (a : LineBundleClass (projectiveLine ℚ)) :
    LineBundleClass.intersectionNumber ℚ
      ((projectiveLine ℚ ↘ Spec (.of ℚ)) ≫ infinitySection ℚ) a = 0 :=
  LineBundleClass.intersectionNumber_eq_zero_of_eq_comp ℚ _ (projectiveLine ℚ ↘ Spec (.of ℚ))
    (infinitySection ℚ) rfl IsLocalRing.specializes_closedPoint a

end projectiveLine

end TauCeti.AlgebraicGeometry

end
