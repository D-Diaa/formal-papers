module

public import PaperLib.AlgebraicGeometry.TangentPositivity.SnapperPositivity

import Mathlib.Topology.JacobsonSpace
import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Picard.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

/-!
# Serre's Cohomological Criterion for Ampleness and Integral Reduction

This module proves Serre's cohomological ampleness criterion and its reduction to integral closed
subschemes, together with shared projection-formula and closed-subscheme infrastructure used by
the Nakai–Moishezon criterion:

* `AlgebraicGeometry.isAmple_of_serre_vanishing_one`: on a quasi-compact quasi-separated scheme
  locally of finite type over a field `k`, an invertible sheaf `L` is ample if every coherent sheaf
  `F` admits some `m ≥ 1` with `H¹(X, F ⊗ L^{⊗ m}) = 0`.
* `AlgebraicGeometry.isAmple_of_isAffine`: on an affine scheme locally of finite type over `k`,
  every invertible sheaf is ample.
* `AlgebraicGeometry.serre_vanishing_of_forall_closedIntegral` and
  `AlgebraicGeometry.isAmple_of_forall_closedIntegral`: on a proper `k`-scheme `X`, ampleness
  (and Serre vanishing) of `L` can be verified after restriction to every integral closed
  subscheme `closedPointClosure η`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### 1. Projection Formula, Trivializations, and Closed Subscheme Helpers -/

section Helpers

private lemma isFinitePresentation_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

private def trivOne (X : Scheme.{u}) (U : X.Opens) : Γ((InvertibleSheaf.trivial X).obj, U) :=
  (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))

private lemma nonvanishingLocus_trivOne {X : Scheme.{u}} (U : X.Opens) :
    (InvertibleSheaf.trivial X).obj.nonvanishingLocus (trivOne X U) = U :=
  (Scheme.Modules.nonvanishingLocus_hom_app
    (InvertibleSheaf.trivialObjIsoUnit X).symm (1 : Γ(X, U))).trans
    ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U))).trans X.basicOpen_one)

/-- Projection formula for pushforward against an invertible sheaf:
`f_* G ⊗ L ≅ f_* (G ⊗ f^* L)`. -/
def pushforwardTensorIso {Z X : Scheme.{u}} (f : Z ⟶ X)
    (G : Z.Modules) (L : InvertibleSheaf X) :
    (Scheme.Modules.pushforward f).obj G ⊗ L.obj ≅
      (Scheme.Modules.pushforward f).obj (G ⊗ ((InvertibleSheaf.pullback f).obj L).obj) := by
  let E : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hpullE : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj =
      ((InvertibleSheaf.pullback f).obj L).obj :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj f E).trans
      (InvertibleSheaf.pullback_obj_obj f L).symm
  exact (β_ ((Scheme.Modules.pushforward f).obj G) L.obj) ≪≫
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f E).app G ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (whiskerRightIso (eqToIso hpullE) G ≪≫ (β_ ((InvertibleSheaf.pullback f).obj L).obj G))

/-- Projection formula for the pushforward of `𝒪_Z`: `f_* 𝒪_Z ⊗ L ≅ f_* (f^* L)`. -/
def pushforwardUnitTensorIso {Z X : Scheme.{u}} (f : Z ⟶ X)
    (L : InvertibleSheaf X) :
    (Scheme.Modules.pushforward f).obj (𝟙_ Z.Modules) ⊗ L.obj ≅
      (Scheme.Modules.pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj :=
  pushforwardTensorIso f (𝟙_ Z.Modules) L ≪≫
    (Scheme.Modules.pushforward f).mapIso (λ_ ((InvertibleSheaf.pullback f).obj L).obj)

/-- Pushforward of the structure sheaf along a scheme isomorphism is isomorphic to `𝒪_X`. -/
def pushforwardUnitIsoOfIsIso {Z X : Scheme.{u}} (f : Z ⟶ X) [IsIso f] :
    (Scheme.Modules.pushforward f).obj (𝟙_ Z.Modules) ≅ 𝟙_ X.Modules := by
  let u : 𝟙_ X.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ Z.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have _ : IsIso u := Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (ConcreteCategory.isIso_iff_bijective (f.app U)).mp inferInstance
  exact (asIso u).symm

@[simp]
theorem pushforwardUnitIsoOfIsIso_inv {Z X : Scheme.{u}} (f : Z ⟶ X) [IsIso f] :
    (pushforwardUnitIsoOfIsIso f).inv =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  rfl

/-- Every invertible sheaf has nontrivial stalks at all points. -/
theorem nontrivial_stalk_invertible {Z : Scheme.{u}} (L : InvertibleSheaf Z) (z : Z) :
    Nontrivial (L.obj.presheaf.stalk z) := by
  obtain ⟨V, t, hzV⟩ := Scheme.Modules.exists_mem_trivialization L.obj z
  let e : Γ(L.obj, V) := Scheme.Modules.trivializationGenerator L.obj t
  have hspan : Submodule.span (Z.presheaf.stalk z) {L.obj.presheaf.germ V z hzV e} = ⊤ :=
    Scheme.Modules.span_germ_trivializationGenerator L.obj z t hzV
  have hnt : Nontrivial (Z.presheaf.stalk z) := inferInstance
  have hbij := Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top L.obj z hspan
  refine ⟨⟨L.obj.presheaf.germ V z hzV e, 0, fun h0 ↦ ?_⟩⟩
  have h10 : (1 : Z.presheaf.stalk z) = 0 := hbij.1 (by
    change (1 : Z.presheaf.stalk z) • L.obj.presheaf.germ V z hzV e =
      (0 : Z.presheaf.stalk z) • L.obj.presheaf.germ V z hzV e
    rw [one_smul, zero_smul, h0])
  exact one_ne_zero h10

/-- Around any point `y : X`, an invertible sheaf `L` admits an affine open neighborhood `V` and
a section `e ∈ Γ(L, V)` whose nonvanishing locus is `V`. -/
theorem exists_affine_trivializing_section {X : Scheme.{u}} (L : InvertibleSheaf X) (y : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : y ∈ V) (e : Γ(L.obj, V)),
      L.obj.nonvanishingLocus e = V := by
  obtain ⟨U, t, hyU⟩ := Scheme.Modules.exists_mem_trivialization L.obj y
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hyU U.isOpen
  have hVU' : V ≤ U := hVU
  let eU : Γ(L.obj, U) := Scheme.Modules.trivializationGenerator L.obj t
  let eV : Γ(L.obj, V) := L.obj.presheaf.map (homOfLE hVU').op eU
  refine ⟨V, hV, hyV, eV, ?_⟩
  dsimp only [eV, eU]
  rw [Scheme.Modules.nonvanishingLocus_map,
    Scheme.Modules.nonvanishingLocus_trivializationGenerator]
  exact inf_eq_left.mpr hVU'

/-- For any closed immersion `i : Z ⟶ X` and point `η : Z`, `closedPointClosure η` is canonically
isomorphic over `X` to `closedPointClosure (i η)`. -/
theorem isIso_closedPointClosure_pullback {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (η : Z) :
    ∃ e : closedPointClosure η ≅ closedPointClosure (i η),
      e.hom ≫ closedPointClosureι (i η) = closedPointClosureι η ≫ i := by
  let I₂ := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({i η} : Set X), isClosed_closure⟩
  have hrange : Set.range (closedPointClosureι η ≫ i).base = closure ({i η} : Set X) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    have h1 : Set.range (closedPointClosureι η).base = closure ({η} : Set Z) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        have hsp := (genericPoint_specializes w).map (closedPointClosureι η).continuous
        rw [closedPointClosureι_genericPoint η] at hsp
        exact specializes_iff_mem_closure.mp hsp
      · exact (closedPointClosureι η).isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint (closedPointClosure η),
            closedPointClosureι_genericPoint η⟩)
    rw [h1]
    refine Set.Subset.antisymm ?_ ?_
    · exact (image_closure_subset_closure_image i.continuous).trans (by simp)
    · exact (i.isClosedEmbedding.isClosedMap _ isClosed_closure).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨η, subset_closure rfl, rfl⟩)
  have hrange2 : Set.range (closedPointClosureι (i η)).base = closure ({i η} : Set X) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      have hsp := (genericPoint_specializes w).map (closedPointClosureι (i η)).continuous
      rw [closedPointClosureι_genericPoint (i η)] at hsp
      exact specializes_iff_mem_closure.mp hsp
    · exact (closedPointClosureι (i η)).isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint (closedPointClosure (i η)),
          closedPointClosureι_genericPoint (i η)⟩)
  have hker_eq : (closedPointClosureι η ≫ i).ker = (closedPointClosureι (i η)).ker := by
    have _ : IsReduced (closedPointClosure η) := inferInstance
    have _ : IsReduced (closedPointClosure (i η)) := inferInstance
    have hle1 : (closedPointClosureι η ≫ i).ker ≤ I₂ := by
      rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
      intro x hx
      change x ∈ ((closedPointClosureι η ≫ i).ker.support : Set X)
      rw [Scheme.Hom.support_ker, hrange]
      exact subset_closure hx
    have hle2 : (closedPointClosureι (i η)).ker ≤ I₂ := by
      rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
      intro x hx
      change x ∈ ((closedPointClosureι (i η)).ker.support : Set X)
      rw [Scheme.Hom.support_ker, hrange2]
      exact subset_closure hx
    have hge1 : I₂ ≤ (closedPointClosureι η ≫ i).ker :=
      Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
        (closedPointClosureι η ≫ i) hrange.subset
    have hge2 : I₂ ≤ (closedPointClosureι (i η)).ker :=
      Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset
        (closedPointClosureι (i η)) hrange2.subset
    exact le_antisymm (hle1.trans hge2) (hle2.trans hge1)
  have _ : IsIso (IsClosedImmersion.lift (closedPointClosureι (i η))
      (closedPointClosureι η ≫ i) hker_eq.symm.le) :=
    IsClosedImmersion.isIso_lift (closedPointClosureι (i η))
      (closedPointClosureι η ≫ i) hker_eq.symm
  exact ⟨asIso (IsClosedImmersion.lift (closedPointClosureι (i η))
    (closedPointClosureι η ≫ i) hker_eq.symm.le),
    IsClosedImmersion.lift_fac _ _ _⟩

private lemma subsingleton_of_isIntegral_dim_zero (k : Type u) [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    [IsIntegral Z] (hdim : topologicalKrullDim Z = (0 : WithBot ℕ∞)) :
    Subsingleton Z := by
  have hpt (z : Z) : z = genericPoint Z := by
    have hform := coheight_add_height_eq_topologicalKrullDim k z
    rw [hdim] at hform
    have hcoh : Order.coheight z = 0 := by
      cases h1 : Order.coheight z with
      | top =>
        rw [h1] at hform
        cases h2 : Order.height z with
        | top =>
          rw [h2] at hform
          have h3 : (⊤ : ℕ∞) = 0 := by exact_mod_cast hform
          exact absurd h3 ENat.top_ne_zero
        | coe n =>
          rw [h2] at hform
          have h3 : (⊤ : ℕ∞) + (n : ℕ∞) = 0 := by exact_mod_cast hform
          rw [top_add] at h3
          exact absurd h3 ENat.top_ne_zero
      | coe m =>
        rw [h1] at hform
        cases h2 : Order.height z with
        | top =>
          rw [h2] at hform
          have h3 : (m : ℕ∞) + ⊤ = 0 := by exact_mod_cast hform
          rw [add_top] at h3
          exact absurd h3 ENat.top_ne_zero
        | coe n =>
          rw [h2] at hform
          have hmn : m + n = 0 := by exact_mod_cast hform
          exact_mod_cast (by omega : m = 0)
    exact TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax
      (Order.coheight_eq_zero.mp hcoh)
  exact ⟨fun x y ↦ (hpt x).trans (hpt y).symm⟩

/-- An integral scheme locally of finite type over a field `k` of Krull dimension `0` is affine. -/
theorem isAffine_of_isIntegral_dim_zero (k : Type u) [Field k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    [IsIntegral Z] (hdim : topologicalKrullDim Z = (0 : WithBot ℕ∞)) :
    IsAffine Z := by
  have _ : Subsingleton Z := subsingleton_of_isIntegral_dim_zero k hdim
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Z)) isOpen_univ
  have hU_top : U = ⊤ := top_unique fun z _ ↦ Subsingleton.elim z (genericPoint Z) ▸ hxU
  have _ : IsAffine (⊤ : Z.Opens).toScheme := hU_top ▸ hU
  exact IsAffine.of_isIso Z.topIso.inv

/-- A point whose reduced closure has Krull dimension `0` in a scheme locally of finite type over
`k` is closed. -/
theorem isClosed_singleton_of_dim_zero (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (x : X) (hdim : topologicalKrullDim (closedPointClosure x) = (0 : WithBot ℕ∞)) :
    IsClosed ({x} : Set X) := by
  let Z := closedPointClosure x
  let i := closedPointClosureι x
  have _ : LocallyOfFiniteType (Z ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (i ≫ (X ↘ Spec (.of k)))
    infer_instance
  have _ : Subsingleton Z := subsingleton_of_isIntegral_dim_zero k hdim
  have hrange : Set.range i.base = {x} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      rw [Subsingleton.elim w (genericPoint Z), closedPointClosureι_genericPoint x]
      rfl
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact ⟨genericPoint Z, closedPointClosureι_genericPoint x⟩
  rw [← hrange]
  exact i.isClosedEmbedding.isClosed_range

end Helpers

/-! ### 2. Serre's Cohomological Criterion for Ampleness -/

section SerreCriterion

variable (k : Type u) [Field k]

private lemma epi_idealSheaf_to_disjoint_subscheme {X : Scheme.{u}}
    (I₁ I₂ : X.IdealSheafData)
    (hdisj : Disjoint (I₁.support : Set X) (I₂.support : Set X)) :
    Epi (I₁.sheafι ≫ SheafOfModules.unitToPushforwardObjUnit I₂.subschemeι.toRingCatSheafHom :
      I₁.sheaf ⟶ (Scheme.Modules.pushforward I₂.subschemeι).obj (𝟙_ I₂.subscheme.Modules)) := by
  let p : I₁.sheaf ⟶ (Scheme.Modules.pushforward I₂.subschemeι).obj (𝟙_ I₂.subscheme.Modules) :=
    I₁.sheafι ≫ SheafOfModules.unitToPushforwardObjUnit I₂.subschemeι.toRingCatSheafHom
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens p fun U hU ↦ ?_
  let Ua : X.affineOpens := ⟨U, hU⟩
  have hcomax : I₁.ideal Ua + I₂.ideal Ua = ⊤ := by
    by_contra hne
    obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal _ hne
    have _ : M.IsPrime := hMmax.isPrime
    let q : Spec Γ(X, U) := ⟨M, inferInstance⟩
    let x : X := hU.fromSpec q
    have hxU : x ∈ U := by
      rw [← SetLike.mem_coe, ← hU.range_fromSpec]
      exact Set.mem_range_self q
    have hmem (I : X.IdealSheafData) (hle : I.ideal Ua ≤ M) : x ∈ (I.support : Set X) := by
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := Ua) hxU,
        Scheme.mem_zeroLocus_iff]
      intro f hf hmem_b
      have hq_b : q ∈ PrimeSpectrum.basicOpen f := by
        rw [← hU.fromSpec_preimage_basicOpen]
        exact hmem_b
      exact hq_b (hle hf)
    exact Set.disjoint_left.mp hdisj
      (hmem I₁ (le_sup_left.trans hMle)) (hmem I₂ (le_sup_right.trans hMle))
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Submodule.mem_sup.mp (hcomax.symm ▸ Submodule.mem_top : (1 : Γ(X, U)) ∈ _)
  intro y
  obtain ⟨r, hr⟩ := I₂.subschemeι_app_surjective Ua y
  have hra_mem : r * a ∈ I₁.sections U := by
    rw [I₁.sections_eq_ideal Ua]
    exact Ideal.mul_mem_left _ r ha
  let t : Γ(I₁.sheaf, U) := I₁.sectionMk (r * a) hra_mem
  refine ⟨t, ?_⟩
  have hrb_mem : r * b ∈ I₂.sections U := by
    rw [I₂.sections_eq_ideal Ua]
    exact Ideal.mul_mem_left _ r hb
  have hu := (I₂.subschemeι_app_eq_zero_iff (U := U) (s := r * b)).mpr hrb_mem
  have hsum : r * a + r * b = r := by rw [← mul_add, hab, mul_one]
  let u₂ : 𝟙_ X.Modules ⟶
      (Scheme.Modules.pushforward I₂.subschemeι).obj (𝟙_ I₂.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit I₂.subschemeι.toRingCatSheafHom
  have hpt : p.app U t = u₂.app U (r * a) := by
    change u₂.app U (I₁.sheafι.app U t) = _
    rw [I₁.sheafι_app_sectionMk]
  rw [hpt]
  have hadd : u₂.app U (r * a) + u₂.app U (r * b) = u₂.app U r := by
    let ra : Γ(𝟙_ X.Modules, U) := r * a
    let rb : Γ(𝟙_ X.Modules, U) := r * b
    have hsum' : ra + rb = r := hsum
    exact (map_add (u₂.app U).hom ra rb).symm.trans (congrArg (u₂.app U) hsum')
  have hzero : u₂.app U (r * b) = 0 := hu
  rw [hzero, add_zero] at hadd
  exact hadd.trans hr

/-- **Serre's cohomological criterion for ampleness**: on a quasi-compact scheme `X` locally of
finite type over a field `k`, if every coherent sheaf `F` admits some positive twist `m ≥ 1` with
`H¹(X, F ⊗ L^{⊗ m}) = 0`, then `L` is ample. -/
theorem isAmple_of_serre_vanishing_one
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [CompactSpace X]
    (L : InvertibleSheaf X)
    (hvan : ∀ (F : X.Modules) [F.IsCoherent],
      ∃ m : ℕ, 1 ≤ m ∧ Subsingleton (Cohomology (F ⊗ (L.zpow (m : ℤ)).obj) 1)) :
    L.IsAmple := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  have _ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  rw [InvertibleSheaf.isAmple_iff]
  refine ⟨inferInstance, fun y ↦ ?_⟩
  obtain ⟨V, hV, hyV, eV, heV⟩ := exists_affine_trivializing_section L y
  -- Pick a closed point `z ∈ V ∩ closure {y}` via `JacobsonSpace X`.
  have hS_ne : ((V : Set X) ∩ closure ({y} : Set X)).Nonempty :=
    ⟨y, hyV, subset_closure rfl⟩
  have hS_lc : IsLocallyClosed ((V : Set X) ∩ closure ({y} : Set X)) :=
    V.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed
  obtain ⟨z, ⟨hzV, hz_cl⟩, hz_closed⟩ := nonempty_inter_closedPoints hS_ne hS_lc
  have hyz : y ⤳ z := specializes_iff_mem_closure.mpr hz_cl
  -- Build the short exact sequence `0 → K → I₁ → Q → 0` for `Z₁ = Vᶜ` and `Zz = {z}`.
  let Z₁ : Closeds X := ⟨(V : Set X)ᶜ, V.isOpen.isClosed_compl⟩
  let Zz : Closeds X := ⟨{z}, hz_closed⟩
  let I₁ : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z₁
  let Iz : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zz
  have hI₁_supp : (I₁.support : Set X) = (V : Set X)ᶜ := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hIz_supp : (Iz.support : Set X) = {z} := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hdisj : Disjoint (I₁.support : Set X) (Iz.support : Set X) := by
    rw [hI₁_supp, hIz_supp, Set.disjoint_singleton_right]
    exact fun h ↦ h hzV
  let Q : X.Modules := (Scheme.Modules.pushforward Iz.subschemeι).obj (𝟙_ Iz.subscheme.Modules)
  let uz : 𝟙_ X.Modules ⟶ Q :=
    SheafOfModules.unitToPushforwardObjUnit Iz.subschemeι.toRingCatSheafHom
  let p : I₁.sheaf ⟶ Q := I₁.sheafι ≫ uz
  have _ : Epi p := epi_idealSheaf_to_disjoint_subscheme I₁ Iz hdisj
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel p))
      inferInstance inferInstance
  have _ : IsNoetherian I₁.subscheme := isNoetherian_of_finiteType I₁.subschemeι
  have _ : IsLocallyNoetherian I₁.subscheme := inferInstance
  have _ : IsNoetherian Iz.subscheme := isNoetherian_of_finiteType Iz.subschemeι
  have _ : IsLocallyNoetherian Iz.subscheme := inferInstance
  have _ : ((Scheme.Modules.pushforward I₁.subschemeι).obj
      (𝟙_ I₁.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I₁.subschemeι (𝟙_ I₁.subscheme.Modules)
  have _ : I₁.sheaf.IsCoherent := by
    let u₁ : 𝟙_ X.Modules ⟶
        (Scheme.Modules.pushforward I₁.subschemeι).obj (𝟙_ I₁.subscheme.Modules) :=
      SheafOfModules.unitToPushforwardObjUnit I₁.subschemeι.toRingCatSheafHom
    have _ : (kernel u₁).IsCoherent := inferInstance
    let eI₁ : kernel u₁ ≅ I₁.sheaf :=
      IsLimit.conePointUniqueUpToIso (kernelIsKernel u₁) I₁.isLimitKernelForkSheafι
    exact Scheme.Modules.IsCoherent.of_iso eI₁
  have _ : Q.IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite Iz.subschemeι (𝟙_ Iz.subscheme.Modules)
  have _ : S.X₁.IsCoherent := inferInstanceAs (kernel p).IsCoherent
  -- Choose `m ≥ 1` with `H¹(X, K ⊗ L^m) = 0`.
  obtain ⟨m, hm, hsub_zpow⟩ := hvan S.X₁
  let Lm : InvertibleSheaf X := L.tensorPowLeft (InvertibleSheaf.trivial X) m
  have hLm_mk : LineBundleClass.mk Lm = LineBundleClass.mk L ^ m := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one]
  have hLm_zpow : LineBundleClass.mk Lm = LineBundleClass.mk (L.zpow (m : ℤ)) := by
    rw [hLm_mk, InvertibleSheaf.mk_zpow, zpow_natCast]
  obtain ⟨eLm⟩ := LineBundleClass.mk_eq_mk_iff.mp hLm_zpow
  have hsub_Lm : Subsingleton (Cohomology (S.X₁ ⊗ Lm.obj) 1) := by
    let eK : S.X₁ ⊗ Lm.obj ≅ S.X₁ ⊗ (L.zpow (m : ℤ)).obj := whiskerLeftIso S.X₁ eLm
    exact (((cohomologyFunctor X 1).mapIso eK).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
      ).mpr hsub_zpow
  -- Tensor `S` with `Lm.obj` and lift a nonzero global section of `Q ⊗ Lm.obj`.
  let Sm : ShortComplex X.Modules := S.map (MonoidalCategory.tensorRight Lm.obj)
  have hSm : Sm.ShortExact := Scheme.Modules.shortExact_map_tensorRight Lm.obj hS
  have hsurj : Function.Surjective (Sm.g.app ⊤) :=
    Scheme.Modules.sections_surjective hSm hsub_Lm
  let eProjZ : Q ⊗ Lm.obj ≅
      (Scheme.Modules.pushforward Iz.subschemeι).obj
        ((InvertibleSheaf.pullback Iz.subschemeι).obj Lm).obj :=
    pushforwardUnitTensorIso Iz.subschemeι Lm
  have hz_range : z ∈ Set.range Iz.subschemeι.base := by
    rw [Scheme.IdealSheafData.range_subschemeι, hIz_supp]
    rfl
  obtain ⟨z', hz'⟩ := hz_range
  let em : Γ(Lm.obj, V) :=
    L.tensorPowLeftSection (InvertibleSheaf.trivial X) m V eV (trivOne X V)
  have hem : Lm.obj.nonvanishingLocus em = V := by
    rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos L
      (InvertibleSheaf.trivial X) hm V eV (trivOne X V), heV, nonvanishingLocus_trivOne, inf_idem]
  have hQ_nt : Nontrivial Γ(Q ⊗ Lm.obj, ⊤) := by
    let Mz : InvertibleSheaf Iz.subscheme := (InvertibleSheaf.pullback Iz.subschemeι).obj Lm
    have _ : Subsingleton Iz.subscheme := ⟨fun a b ↦ Iz.subschemeι.isClosedEmbedding.injective (by
      have ha : Iz.subschemeι.base a ∈ ({z} : Set X) := by
        rw [← hIz_supp, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨a, rfl⟩
      have hb : Iz.subschemeι.base b ∈ ({z} : Set X) := by
        rw [← hIz_supp, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨b, rfl⟩
      exact ha.trans hb.symm)⟩
    obtain ⟨Wz, tz, hz'W⟩ := Scheme.Modules.exists_mem_trivialization Mz.obj z'
    have hWz_top : Wz = ⊤ := top_unique fun w _ ↦ Subsingleton.elim w z' ▸ hz'W
    let gTop : Γ(Mz.obj, ⊤) :=
      Mz.obj.presheaf.map (eqToHom hWz_top.symm).op
        (Scheme.Modules.trivializationGenerator Mz.obj tz)
    have hgTop_ne : gTop ≠ 0 := by
      intro h0
      have hnv : Mz.obj.nonvanishingLocus gTop = ⊤ := by
        dsimp only [gTop]
        rw [Scheme.Modules.nonvanishingLocus_map,
          Scheme.Modules.nonvanishingLocus_trivializationGenerator, hWz_top, inf_idem]
      rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hnv
      have hmem : z' ∈ (⊥ : Iz.subscheme.Opens) := hnv ▸ Opens.mem_top z'
      exact hmem
    have htop_eq : Iz.subschemeι ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := Scheme.Hom.preimage_top Iz.subschemeι
    let gPush : Γ((Scheme.Modules.pushforward Iz.subschemeι).obj Mz.obj, ⊤) :=
      Mz.obj.presheaf.map (eqToHom htop_eq).op gTop
    have hgPush_ne : gPush ≠ 0 := by
      intro h0
      apply hgTop_ne
      have h0' : Mz.obj.presheaf.map (eqToHom htop_eq).op gTop = 0 := h0
      have hinv := congrArg (Mz.obj.presheaf.map (eqToHom htop_eq.symm).op) h0'
      rw [map_zero, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id,
        ConcreteCategory.id_apply] at hinv
      exact hinv
    refine ⟨⟨eProjZ.inv.app ⊤ gPush, 0, fun h0 ↦ hgPush_ne ?_⟩⟩
    have h1 := congrArg (eProjZ.hom.app ⊤) h0
    rw [map_zero] at h1
    change (eProjZ.inv ≫ eProjZ.hom).app ⊤ gPush = 0 at h1
    rw [Iso.inv_hom_id] at h1
    exact h1
  obtain ⟨qTop, hqTop_ne⟩ := exists_ne (0 : Γ(Q ⊗ Lm.obj, ⊤))
  obtain ⟨t, ht⟩ := hsurj qTop
  let incl : I₁.sheaf ⊗ Lm.obj ⟶ Lm.obj := (I₁.sheafι ▷ Lm.obj) ≫ (λ_ Lm.obj).hom
  let s : Γ(Lm.obj, ⊤) := incl.app ⊤ t
  -- Claim 1: `z ∈ Lm.obj.nonvanishingLocus s`.
  have hz_s : z ∈ Lm.obj.nonvanishingLocus s := by
    by_contra hz_not
    let sV : Γ(Lm.obj, V) := Lm.obj.presheaf.map V.leTop.op s
    obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hem.ge sV
    have hf_not : z ∉ X.basicOpen f := by
      intro hzb
      apply hz_not
      have hnv_V : Lm.obj.nonvanishingLocus sV = V ⊓ Lm.obj.nonvanishingLocus s := by
        dsimp only [sV]
        rw [Scheme.Modules.nonvanishingLocus_map]
      have hmem_sV : z ∈ Lm.obj.nonvanishingLocus sV := by
        rw [← hf, Scheme.Modules.nonvanishingLocus_smul, hem]
        exact ⟨hzb, hzV⟩
      exact (hnv_V ▸ hmem_sV).2
    have hf_mem : f ∈ Iz.sections V := by
      rw [Iz.sections_eq_ideal ⟨V, hV⟩, Scheme.IdealSheafData.vanishingIdeal_ideal]
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro q hq
      have hqz : hV.fromSpec q = z := hq
      have hnb : q ∉ PrimeSpectrum.basicOpen f := by
        rw [← hV.fromSpec_preimage_basicOpen]
        change hV.fromSpec q ∉ X.basicOpen f
        rwa [hqz]
      simpa [PrimeSpectrum.mem_basicOpen] using hnb
    have hsmul_zero : ∀ w : Γ(Q ⊗ Lm.obj, V), f • w = 0 := by
      intro w
      have hfz : Iz.subschemeι.app V f = 0 := (Iz.subschemeι_app_eq_zero_iff).mpr hf_mem
      let y : Γ(((InvertibleSheaf.pullback Iz.subschemeι).obj Lm).obj, Iz.subschemeι ⁻¹ᵁ V) :=
        eProjZ.hom.app V w
      have hpush : f • eProjZ.hom.app V w = 0 := by
        change (Iz.subschemeι.app V f) • y = 0
        rw [hfz, zero_smul]
      have h1 := congrArg (eProjZ.inv.app V) hpush
      rw [Scheme.Modules.Hom.app_smul, map_zero] at h1
      change f • (eProjZ.hom ≫ eProjZ.inv).app V w = 0 at h1
      rw [Iso.hom_inv_id] at h1
      exact h1
    let ψz : Lm.obj ⟶ Q ⊗ Lm.obj := (λ_ Lm.obj).inv ≫ (uz ▷ Lm.obj)
    have hψz_s : ψz.app ⊤ s = qTop := by
      have hcomp : incl ≫ ψz = Sm.g := by
        dsimp only [incl, ψz, Sm, S, p]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        exact (MonoidalCategory.comp_whiskerRight I₁.sheafι uz Lm.obj).symm
      have h1 := congrArg (fun η : I₁.sheaf ⊗ Lm.obj ⟶ Q ⊗ Lm.obj ↦ η.app ⊤ t) hcomp
      exact h1.trans ht
    have hqV : (Q ⊗ Lm.obj).presheaf.map V.leTop.op qTop = 0 := by
      have hnat : (Q ⊗ Lm.obj).presheaf.map V.leTop.op (ψz.app ⊤ s) =
          ψz.app V (Lm.obj.presheaf.map V.leTop.op s) :=
        (ψz.mapPresheaf.naturality_apply V.leTop.op s).symm
      rw [← hψz_s, hnat]
      change ψz.app V sV = 0
      rw [← hf, Scheme.Modules.Hom.app_smul]
      exact hsmul_zero _
    let Wz : X.Opens := ⟨({z} : Set X)ᶜ, hz_closed.isOpen_compl⟩
    have hqW : (Q ⊗ Lm.obj).presheaf.map Wz.leTop.op qTop = 0 := by
      have hpre : Iz.subschemeι ⁻¹ᵁ Wz = ⊥ := by
        ext w
        change w ∈ Iz.subschemeι ⁻¹ᵁ Wz ↔ False
        rw [iff_false]
        intro hw
        have hmem : Iz.subschemeι.base w ∈ ({z} : Set X) := by
          rw [← hIz_supp, ← Scheme.IdealSheafData.range_subschemeι]
          exact ⟨w, rfl⟩
        exact hw hmem
      have hsubW : Subsingleton Γ((Scheme.Modules.pushforward Iz.subschemeι).obj
          ((InvertibleSheaf.pullback Iz.subschemeι).obj Lm).obj, Wz) := by
        let Mz : InvertibleSheaf Iz.subscheme := (InvertibleSheaf.pullback Iz.subschemeι).obj Lm
        refine ⟨fun a b ↦ ?_⟩
        apply TopCat.Presheaf.section_ext
          (⟨Mz.obj.presheaf, Mz.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Iz.subscheme)
          (Iz.subschemeι ⁻¹ᵁ Wz)
        intro w hw
        have : w ∈ (⊥ : Iz.subscheme.Opens) := hpre ▸ hw
        exact this.elim
      have _ : Subsingleton Γ(Q ⊗ Lm.obj, Wz) := by
        refine ⟨fun a b ↦ ?_⟩
        apply (ConcreteCategory.bijective_of_isIso (eProjZ.hom.app Wz)).1
        exact Subsingleton.elim _ _
      exact Subsingleton.elim _ _
    apply hqTop_ne
    apply TopCat.Presheaf.section_ext
      (⟨(Q ⊗ Lm.obj).presheaf, (Q ⊗ Lm.obj).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    intro x _
    by_cases hxV : x ∈ V
    · rw [← TopCat.Presheaf.germ_res_apply (Q ⊗ Lm.obj).presheaf V.leTop x hxV,
        ← TopCat.Presheaf.germ_res_apply (Q ⊗ Lm.obj).presheaf V.leTop x hxV,
        hqV, map_zero, map_zero, map_zero]
    · have hxW : x ∈ Wz := fun hxz ↦ hxV (hxz.symm ▸ hzV)
      rw [← TopCat.Presheaf.germ_res_apply (Q ⊗ Lm.obj).presheaf Wz.leTop x hxW,
        ← TopCat.Presheaf.germ_res_apply (Q ⊗ Lm.obj).presheaf Wz.leTop x hxW,
        hqW, map_zero, map_zero, map_zero]
  -- Claim 2: `Lm.obj.nonvanishingLocus s ≤ V`.
  have hs_le_V : Lm.obj.nonvanishingLocus s ≤ V := by
    intro x hxs
    by_contra hxV
    have hxI₁ : x ∈ Set.range I₁.subschemeι.base := by
      rw [Scheme.IdealSheafData.range_subschemeι, hI₁_supp]
      exact hxV
    obtain ⟨x₁, hx₁⟩ := hxI₁
    let Q₁ : X.Modules :=
      (Scheme.Modules.pushforward I₁.subschemeι).obj (𝟙_ I₁.subscheme.Modules)
    let u₁ : 𝟙_ X.Modules ⟶ Q₁ :=
      SheafOfModules.unitToPushforwardObjUnit I₁.subschemeι.toRingCatSheafHom
    have _ : Epi u₁ := I₁.epi_toPushforwardSubscheme
    let ψ₁ : Lm.obj ⟶ Q₁ ⊗ Lm.obj := (λ_ Lm.obj).inv ≫ (u₁ ▷ Lm.obj)
    have hψ₁_epi : Epi ψ₁ := by
      have _ : Epi (u₁ ▷ Lm.obj) :=
        (Scheme.Modules.shortExact_map_tensorRight Lm.obj
          I₁.shortExact_toPushforwardSubscheme).epi_g
      infer_instance
    have hψ₁_s : ψ₁.app ⊤ s = 0 := by
      have hcomp : incl ≫ ψ₁ = 0 := by
        dsimp only [incl, ψ₁]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        exact (MonoidalCategory.comp_whiskerRight I₁.sheafι u₁ Lm.obj).symm.trans (by
          rw [I₁.sheafι_toPushforwardSubscheme]
          exact (MonoidalCategory.tensorRight Lm.obj).map_zero _ _)
      have h1 := congrArg (fun η : I₁.sheaf ⊗ Lm.obj ⟶ Q₁ ⊗ Lm.obj ↦ η.app ⊤ t) hcomp
      change ψ₁.app ⊤ s = 0 at h1
      exact h1
    let U₀ : X.Opens := Lm.obj.nonvanishingLocus s
    have hψ₁_zero_le : ∀ (W : X.Opens) (_ : W ≤ U₀) (w : Γ(Lm.obj, W)), ψ₁.app W w = 0 := by
      intro W hW w
      have hW_nv : W ≤ Lm.obj.nonvanishingLocus (Lm.obj.presheaf.map W.leTop.op s) := by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact le_inf le_rfl hW
      obtain ⟨r, rfl⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hW_nv w
      have hnat : ψ₁.app W (Lm.obj.presheaf.map W.leTop.op s) =
          (Q₁ ⊗ Lm.obj).presheaf.map W.leTop.op (ψ₁.app ⊤ s) :=
        ψ₁.mapPresheaf.naturality_apply W.leTop.op s
      rw [Scheme.Modules.Hom.app_smul, hnat, hψ₁_s, map_zero, smul_zero]
    have hstalk_zero :
        ((moduleStalkFunctor X x).map ψ₁ :
          Lm.obj.presheaf.stalk x ⟶ (Q₁ ⊗ Lm.obj).presheaf.stalk x) = 0 := by
      apply ConcreteCategory.hom_ext
      intro g
      obtain ⟨W, hxW, w, rfl⟩ := Lm.obj.presheaf.exists_germ_eq g
      let W' : X.Opens := W ⊓ U₀
      have hxW' : x ∈ W' := ⟨hxW, hxs⟩
      rw [← TopCat.Presheaf.germ_res_apply Lm.obj.presheaf (homOfLE inf_le_left) x hxW']
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ψ₁.mapPresheaf
        (Lm.obj.presheaf.germ W' x hxW' _) = 0
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      change (Q₁ ⊗ Lm.obj).presheaf.germ W' x hxW' (ψ₁.app W' _) = 0
      rw [hψ₁_zero_le W' inf_le_right, map_zero]
    have hstalk_epi : Epi ((moduleStalkFunctor X x).map ψ₁) :=
      (moduleStalkFunctor X x).map_epi ψ₁
    have hsub_stalk : Subsingleton ((moduleStalkFunctor X x).obj (Q₁ ⊗ Lm.obj)) := by
      refine ⟨fun a b ↦ ?_⟩
      have hsurj_stalk : Function.Surjective ((moduleStalkFunctor X x).map ψ₁) :=
        (AddCommGrpCat.epi_iff_surjective _).mp hstalk_epi
      obtain ⟨a', rfl⟩ := hsurj_stalk a
      obtain ⟨b', rfl⟩ := hsurj_stalk b
      have hz' (u : Lm.obj.presheaf.stalk x) : ((moduleStalkFunctor X x).map ψ₁) u = 0 :=
        ConcreteCategory.congr_hom hstalk_zero u
      rw [hz' a', hz' b']
    let eProj₁ : Q₁ ⊗ Lm.obj ≅
        (Scheme.Modules.pushforward I₁.subschemeι).obj
          ((InvertibleSheaf.pullback I₁.subschemeι).obj Lm).obj :=
      pushforwardUnitTensorIso I₁.subschemeι Lm
    have _ : Subsingleton
        (((Scheme.Modules.pushforward I₁.subschemeι).obj
          ((InvertibleSheaf.pullback I₁.subschemeι).obj Lm).obj).presheaf.stalk x) :=
      (((moduleStalkFunctor X x).mapIso eProj₁).addCommGroupIsoToAddEquiv.symm.toEquiv).subsingleton
    have hnt_pull : Nontrivial
        (((InvertibleSheaf.pullback I₁.subschemeι).obj Lm).obj.presheaf.stalk x₁) :=
      nontrivial_stalk_invertible _ x₁
    have _ : Nontrivial
        (((Scheme.Modules.pushforward I₁.subschemeι).obj
          ((InvertibleSheaf.pullback I₁.subschemeι).obj Lm).obj).presheaf.stalk x) := by
      have hmem_supp : x ∈ supportSet ((Scheme.Modules.pushforward I₁.subschemeι).obj
          ((InvertibleSheaf.pullback I₁.subschemeι).obj Lm).obj) := by
        rw [supportSet_pushforward_closedImmersion]
        exact ⟨x₁, hnt_pull, hx₁⟩
      exact hmem_supp
    exact false_of_nontrivial_of_subsingleton
      (((Scheme.Modules.pushforward I₁.subschemeι).obj
        ((InvertibleSheaf.pullback I₁.subschemeι).obj Lm).obj).presheaf.stalk x)
  -- Claim 3: `Lm.obj.nonvanishingLocus s` is affine (`= X.basicOpen f`) and contains `y`.
  have hy_s : y ∈ Lm.obj.nonvanishingLocus s :=
    hyz.mem_open (Lm.obj.nonvanishingLocus s).isOpen hz_s
  have haff_s : IsAffineOpen (Lm.obj.nonvanishingLocus s) := by
    let sV : Γ(Lm.obj, V) := Lm.obj.presheaf.map V.leTop.op s
    obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hem.ge sV
    have heq : Lm.obj.nonvanishingLocus s = X.basicOpen f := by
      have h1 : V ⊓ Lm.obj.nonvanishingLocus s = Lm.obj.nonvanishingLocus s :=
        inf_eq_right.mpr hs_le_V
      rw [← h1, ← Scheme.Modules.nonvanishingLocus_map V.leTop s]
      change Lm.obj.nonvanishingLocus sV = _
      rw [← hf, Scheme.Modules.nonvanishingLocus_smul, hem]
      exact inf_eq_left.mpr (X.basicOpen_le f)
    rw [heq]
    exact hV.basicOpen f
  exact ⟨m, hm, Lm, hLm_mk, s, hy_s, haff_s⟩

/-- On an affine scheme locally of finite type over a field `k`, every invertible sheaf is ample. -/
theorem isAmple_of_isAffine {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsAffine X]
    (L : InvertibleSheaf X) : L.IsAmple := by
  refine isAmple_of_serre_vanishing_one k L fun F _ ↦ ⟨1, le_rfl, ?_⟩
  have _ : (F ⊗ (L.zpow (1 : ℤ)).obj).IsQuasicoherent := inferInstance
  exact Scheme.Modules.subsingleton_cohomology_succ_of_isAffine _ 0

end SerreCriterion

/-! ### 3. Reduction of Ampleness to Integral Closed Subschemes -/

section IntegralReduction

variable (k : Type u) [Field k]

private lemma epi_unit_app_of_isClosedImmersion {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : X.Modules) [M.IsQuasicoherent] :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
  let η : M ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens η fun U hU ↦ ?_
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ : Algebra Γ(X, U) Γ(Z, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
  let e := i.pullbackSectionsEquiv M hU hV
  have h1 : ∀ s : Γ(M, U), e.symm (η.app U s) = (1 : Γ(Z, i ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] s := fun s ↦ by
    have hps : η.app U s = i.pullbackSections M U s := (i.pullbackSections_apply M U s).symm
    rw [hps]
    exact i.pullbackSectionsEquiv_symm_pullbackSections M hU hV s
  intro t
  obtain ⟨w, rfl⟩ := e.surjective t
  have hmk_surj : Function.Surjective
      (TensorProduct.mk Γ(X, U) Γ(Z, i ⁻¹ᵁ U) Γ(M, U) 1) := by
    intro z
    refine TensorProduct.inductionOn z (fun b m ↦ ?_) (fun z₁ z₂ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦
      ⟨m₁ + m₂, by rw [map_add, h₁, h₂]⟩)
    obtain ⟨a, rfl⟩ := i.app_surjective U hU b
    refine ⟨a • m, ?_⟩
    change (1 : Γ(Z, i ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] (a • m) = ((i.app U) a) ⊗ₜ[Γ(X, U)] m
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  obtain ⟨s, hs⟩ := hmk_surj w
  refine ⟨s, e.symm.injective ?_⟩
  rw [h1 s, LinearEquiv.symm_apply_apply]
  exact hs

private lemma nontrivial_stalk_pushforward_pullback_closedPointClosure {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (η : X)
    (hη : Nontrivial (M.presheaf.stalk η)) :
    Nontrivial (((Scheme.Modules.pushforward (closedPointClosureι η)).obj
      ((Scheme.Modules.pullback (closedPointClosureι η)).obj M)).presheaf.stalk η) := by
  let i := closedPointClosureι η
  let Q := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)
  let π : M ⟶ Q := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  have _ : Q.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward ((Scheme.Modules.pullback i).obj M) i
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  let R := Γ(X, U)
  let A := X.presheaf.stalk η
  let N := M.presheaf.stalk η
  let p := hU.primeIdealOf ⟨η, hηU⟩
  let _ : Algebra R A := X.presheaf.algebra_section_stalk ⟨η, hηU⟩
  let _ : Module R N := M.moduleSectionStalk ⟨η, hηU⟩
  have _ : IsScalarTower R A N := M.isScalarTower_sectionStalk ⟨η, hηU⟩
  let _ : Module R (Q.presheaf.stalk η) := Q.moduleSectionStalk ⟨η, hηU⟩
  have _ : IsLocalization.AtPrime A p.asIdeal := hU.isLocalization_stalk ⟨η, hηU⟩
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hMfin : Module.Finite R Γ(M, U) := Scheme.Modules.finite_sections_of_isAffineOpen M U hU
  have hlocM : IsLocalizedModule p.asIdeal.primeCompl (M.germₗ ⟨η, hηU⟩) :=
    M.isLocalizedModule_germₗ ⟨η, hηU⟩ hU
  have hlocQ : IsLocalizedModule p.asIdeal.primeCompl (Q.germₗ ⟨η, hηU⟩) :=
    Q.isLocalizedModule_germₗ ⟨η, hηU⟩ hU
  rw [← not_subsingleton_iff_nontrivial]
  intro hQsub
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ : Algebra R Γ(closedPointClosure η, i ⁻¹ᵁ U) := (i.app U).hom.toAlgebra
  have hker : RingHom.ker (i.app U).hom = p.asIdeal := by
    let Iη := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set X), isClosed_closure⟩
    have hrange : Set.range i.base = closure ({η} : Set X) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        have hsp := (genericPoint_specializes w).map i.continuous
        rw [closedPointClosureι_genericPoint η] at hsp
        exact specializes_iff_mem_closure.mp hsp
      · exact i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint (closedPointClosure η),
            closedPointClosureι_genericPoint η⟩)
    have hker_eq : i.ker = Iη := by
      have _ : IsReduced (closedPointClosure η) := inferInstance
      have hle : i.ker ≤ Iη := by
        rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
        intro x hx
        change x ∈ (i.ker.support : Set X)
        rw [Scheme.Hom.support_ker, hrange]
        exact subset_closure hx
      have hge : Iη ≤ i.ker :=
        Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset i hrange.subset
      exact le_antisymm hle hge
    have h1 : RingHom.ker (i.app U).hom = i.ker.ideal ⟨U, hU⟩ :=
      (Scheme.Hom.ker_apply i ⟨U, hU⟩).symm
    have h2 : Iη.ideal ⟨U, hU⟩ = p.asIdeal :=
      Scheme.IdealSheafData.vanishingIdeal_closure_singleton_ideal η ⟨U, hU⟩ hηU
    rw [h1, hker_eq, h2]
  let hquot_equiv : (R ⧸ p.asIdeal) ≃+* Γ(closedPointClosure η, i ⁻¹ᵁ U) :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective (i.app_surjective U hU))
  have hsmul_mem : ∀ m : Γ(M, U), ∃ s ∈ p.asIdeal.primeCompl,
      s • m ∈ p.asIdeal • (⊤ : Submodule R Γ(M, U)) := by
    intro m
    have h0 : Q.germₗ ⟨η, hηU⟩ (π.app U m) = 0 := Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := hlocQ.exists_of_eq (h0.trans (map_zero _).symm)
    rw [smul_zero] at hs
    refine ⟨s.1, s.2, ?_⟩
    have hs_eq : π.app U (s.1 • m) = 0 := by
      have hsm : π.app U (s.1 • m) = s.1 • π.app U m := (π.val.app (op U)).hom.map_smul s.1 m
      exact hsm.trans hs
    have hs' : (1 : Γ(closedPointClosure η, i ⁻¹ᵁ U)) ⊗ₜ[R] (s.1 • m) = 0 := by
      have h1 : i.pullbackSections M U (s.1 • m) = 0 :=
        (i.pullbackSections_apply M U (s.1 • m)).trans hs_eq
      rw [← i.pullbackSectionsEquiv_symm_pullbackSections M hU hV (s.1 • m), h1, map_zero]
      rfl
    let eR : (R ⧸ p.asIdeal) ≃ₗ[R] Γ(closedPointClosure η, i ⁻¹ᵁ U) :=
      { hquot_equiv with
        map_smul' := fun r q ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
          change hquot_equiv (Ideal.Quotient.mk p.asIdeal (r * a)) =
            (i.app U r) * hquot_equiv (Ideal.Quotient.mk p.asIdeal a)
          rw [map_mul, map_mul]
          rfl }
    let P : Submodule R Γ(M, U) := p.asIdeal • (⊤ : Submodule R Γ(M, U))
    let toEnd : R →ₗ[R] (Γ(M, U) →ₗ[R] (Γ(M, U) ⧸ P)) :=
      { toFun := fun r ↦ r • P.mkQ
        map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ P.mkQ
        map_smul' := fun r₁ r₂ ↦ mul_smul r₁ r₂ P.mkQ }
    have hker_le : p.asIdeal ≤ LinearMap.ker toEnd := by
      intro r hr
      rw [LinearMap.mem_ker]
      ext x
      change r • P.mkQ x = 0
      rw [← _root_.map_smul]
      exact (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
    let B : (R ⧸ p.asIdeal) →ₗ[R] (Γ(M, U) →ₗ[R] (Γ(M, U) ⧸ P)) :=
      Submodule.liftQ p.asIdeal toEnd hker_le
    have hzero_q : P.mkQ (s.1 • m) = 0 := by
      have h1 : eR.symm (1 : Γ(closedPointClosure η, i ⁻¹ᵁ U)) =
          Ideal.Quotient.mk p.asIdeal 1 :=
        eR.symm_apply_eq.mpr (map_one hquot_equiv).symm
      have hev := congrArg (TensorProduct.lift (B.comp eR.symm.toLinearMap)) hs'
      rw [TensorProduct.lift.tmul, map_zero] at hev
      change B (eR.symm 1) (s.1 • m) = 0 at hev
      rw [h1] at hev
      change Submodule.liftQ p.asIdeal toEnd hker_le (Submodule.Quotient.mk 1) (s.1 • m) = 0 at hev
      rw [Submodule.liftQ_apply] at hev
      simpa only [toEnd, LinearMap.coe_mk, AddHom.coe_mk, one_smul] using hev
    exact (Submodule.Quotient.mk_eq_zero P).mp hzero_q
  obtain ⟨Gset, hGset⟩ := Module.Finite.fg_top (R := R) (M := Γ(M, U))
  choose sg hsg_mem hsg_smul using hsmul_mem
  let sProd : R := ∏ g ∈ Gset, sg g
  have hsProd_mem : sProd ∈ p.asIdeal.primeCompl :=
    p.asIdeal.primeCompl.prod_mem fun g _ ↦ hsg_mem g
  have hNAfin : Module.Finite A N := by
    let _ := Classical.decEq N
    refine ⟨⟨Gset.image (M.germₗ ⟨η, hηU⟩), eq_top_iff.mpr fun n _ ↦ ?_⟩⟩
    obtain ⟨⟨m, t⟩, hm⟩ := hlocM.surj n
    obtain ⟨u, hu⟩ := IsLocalization.map_units A t
    have hsm : m ∈ Submodule.span R (Gset : Set Γ(M, U)) := hGset.symm ▸ Submodule.mem_top
    have hgm : M.germₗ ⟨η, hηU⟩ m ∈
        Submodule.span A (Gset.image (M.germₗ ⟨η, hηU⟩) : Set N) := by
      refine Submodule.span_induction ?_
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun r _ _ ha ↦ ?_) hsm
      · intro b hb
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      · rw [LinearMap.map_smul, ← algebraMap_smul A r]
        exact Submodule.smul_mem _ _ ha
    have hn_eq : n = (u⁻¹ : Aˣ) • M.germₗ ⟨η, hηU⟩ m := by
      have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨η, hηU⟩ m := by rw [algebraMap_smul]; exact hm
      rw [← hu] at h1
      calc n = u⁻¹ • (u • n) := by rw [inv_smul_smul]
        _ = u⁻¹ • M.germₗ ⟨η, hηU⟩ m := congrArg (u⁻¹ • ·) ((Units.smul_def u n).trans h1)
    rw [hn_eq]
    exact Submodule.smul_mem _ _ hgm
  have htop_le : (⊤ : Submodule A N) ≤ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := by
    intro n _
    obtain ⟨⟨m, t⟩, hm⟩ := hlocM.surj n
    have hsm : m ∈ Submodule.span R (Gset : Set Γ(M, U)) := hGset.symm ▸ Submodule.mem_top
    have hsProd_m : sProd • m ∈ p.asIdeal • (⊤ : Submodule R Γ(M, U)) := by
      refine Submodule.span_induction ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ by rw [smul_comm]; exact Submodule.smul_mem _ r hx) hsm
      intro g hg
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sg hg
      change (∏ j ∈ Gset, sg j) • g ∈ _
      rw [hc, mul_comm, mul_smul]
      exact Submodule.smul_mem _ c (hsg_smul g)
    have hpush : (algebraMap R A sProd) • M.germₗ ⟨η, hηU⟩ m ∈
        IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := by
      rw [algebraMap_smul, ← LinearMap.map_smul]
      refine Submodule.smul_induction_on hsProd_m (fun r hr x _ ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      rw [LinearMap.map_smul, ← algebraMap_smul A r]
      have hrA : algebraMap R A r ∈ IsLocalRing.maximalIdeal A := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rintro ⟨u, hu⟩
        obtain ⟨⟨a, t'⟩, hat⟩ := IsLocalization.surj p.asIdeal.primeCompl (u⁻¹ : Aˣ).val
        have h1 : algebraMap R A t'.1 = algebraMap R A (r * a) := by
          calc algebraMap R A t'.1 = (u : A) * ((u⁻¹ : Aˣ) * algebraMap R A t'.1) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
            _ = (u : A) * algebraMap R A a := congrArg ((u : A) * ·) hat
            _ = algebraMap R A (r * a) := by rw [hu, map_mul]
        obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.asIdeal.primeCompl A).mp h1
        have hmem : (c : R) * (t' : R) ∈ p.asIdeal := by
          rw [hc, ← mul_assoc]
          exact p.asIdeal.mul_mem_right a (p.asIdeal.mul_mem_left c.1 hr)
        exact (p.asIdeal.primeCompl.mul_mem c.2 t'.2) hmem
      exact Submodule.smul_mem_smul hrA Submodule.mem_top
    obtain ⟨u₁, hu₁⟩ := IsLocalization.map_units A (⟨sProd, hsProd_mem⟩ : p.asIdeal.primeCompl)
    obtain ⟨u₂, hu₂⟩ := IsLocalization.map_units A t
    have hn_eq : n = ((u₂⁻¹ * u₁⁻¹ : Aˣ) : A) • ((algebraMap R A sProd) • M.germₗ ⟨η, hηU⟩ m) := by
      have h1 : (algebraMap R A t.1) • n = M.germₗ ⟨η, hηU⟩ m := by rw [algebraMap_smul]; exact hm
      rw [← hu₁]
      rw [← hu₂] at h1
      calc n = u₂⁻¹ • (u₂ • n) := by rw [inv_smul_smul]
        _ = u₂⁻¹ • M.germₗ ⟨η, hηU⟩ m := congrArg (u₂⁻¹ • ·) ((Units.smul_def u₂ n).trans h1)
        _ = u₂⁻¹ • (u₁⁻¹ • (u₁ • M.germₗ ⟨η, hηU⟩ m)) := by rw [inv_smul_smul]
        _ = ((u₂⁻¹ * u₁⁻¹ : Aˣ) : A) • ((u₁ : A) • M.germₗ ⟨η, hηU⟩ m) := by
            rw [← mul_smul]; rfl
    rw [hn_eq]
    exact Submodule.smul_mem _ _ hpush
  have hbot : (⊤ : Submodule A N) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) (⊤ : Submodule A N)
      (Module.Finite.fg_top (R := A) (M := N)) htop_le
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
  have hsubN : Subsingleton N := (subsingleton_iff_forall_eq 0).mpr fun n ↦
    (Submodule.mem_bot A).mp (hbot ▸ Submodule.mem_top)
  exact not_subsingleton_iff_nontrivial.mpr hη hsubN

/-- If `L` is ample on every integral closed subscheme `closedPointClosure η` of a proper
`k`-scheme `X`, then Serre vanishing holds for every coherent sheaf `F` on `X`. -/
theorem serre_vanishing_of_forall_closedIntegral
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X)
    (hZ : ∀ η : X, ((InvertibleSheaf.pullback (closedPointClosureι η)).obj L).IsAmple) :
    ∀ (F : X.Modules) [F.IsCoherent],
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (F ⊗ (L.zpow m).obj) q) := by
  have _ : IsNoetherian (Spec (.of k)) := inferInstance
  have _ : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have hdim_ne : topologicalKrullDim X ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have hmain : ∀ (d : ℕ) (F : X.Modules) [F.IsCoherent],
      supportDim F ≤ (d : WithBot ℕ∞) →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (F ⊗ (L.zpow m).obj) q) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih_dim =>
      intro F _ hFdim
      obtain ⟨T, hT_dim, hT_cov⟩ := exists_finset_topDim_supportSet F d hFdim
      have hmin_of_dim (M : X.Modules) [M.IsCoherent] (hMdim : supportDim M ≤ (d : WithBot ℕ∞))
          (η : X) (hηT : η ∈ T) :
          Module.length (X.presheaf.stalk η) (M.presheaf.stalk η) ≠ ⊤ := by
        by_cases hηM : η ∈ supportSet M
        · refine length_stalk_ne_top_of_minimal_support M η fun y hyM hyη ↦ ?_
          by_contra hne
          have hcl_sub : closure ({η} : Set X) ⊆ closure ({y} : Set X) :=
            isClosed_closure.closure_subset_iff.mpr
              (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hyη))
          have hy_not : y ∉ closure ({η} : Set X) := fun hmem ↦
            hne (hyη.antisymm (specializes_iff_mem_closure.mpr hmem)).eq
          have hcl_subM : closure ({y} : Set X) ⊆ supportSet M :=
            (isClosed_supportSet M).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hyM)
          let Zy := closedPointClosure y
          let iy := closedPointClosureι y
          let Sη : Set Zy := iy.base ⁻¹' closure ({η} : Set X)
          have hSη_closed : IsClosed Sη := isClosed_closure.preimage iy.continuous
          have hgen_not : genericPoint Zy ∉ Sη := by
            change iy.base (genericPoint Zy) ∉ closure ({η} : Set X)
            rwa [closedPointClosureι_genericPoint y]
          have hSη_dim : topologicalKrullDim Sη = topologicalKrullDim (closure ({η} : Set X)) := by
            have hrange : iy.base '' Sη = closure ({η} : Set X) := by
              rw [Set.image_preimage_eq_iff]
              have hy_mem : y ∈ Set.range iy.base :=
                ⟨genericPoint Zy, closedPointClosureι_genericPoint y⟩
              exact hcl_sub.trans
                (iy.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
                  (Set.singleton_subset_iff.mpr hy_mem))
            let e : Sη ≃ₜ closure ({η} : Set X) :=
              ((iy.isClosedEmbedding.isEmbedding.comp
                Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
                (Homeomorph.setCongr (by
                  simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
                    using hrange))
            exact e.isHomeomorph.topologicalKrullDim_eq
          have _ : LocallyOfFiniteType (Zy ↘ Spec (.of k)) := by
            change LocallyOfFiniteType (iy ≫ (X ↘ Spec (.of k)))
            infer_instance
          have hlt := topologicalKrullDim_lt_of_isClosed_ssubset_isIntegral (k := k)
            hSη_closed hgen_not
          rw [hSη_dim, topologicalKrullDim_closedPointClosure y, hT_dim η hηT] at hlt
          have hle :=
            ((Topology.IsEmbedding.inclusion hcl_subM).isInducing.topologicalKrullDim_le).trans
              hMdim
          exact not_lt_of_ge hle hlt
        · rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial] at hηM
          push Not at hηM
          rw [Module.length_eq_zero_iff.mpr hηM]
          exact ENat.zero_ne_top
      suffices h : ∀ (N : ℕ) (M : X.Modules) [M.IsCoherent],
          supportDim M ≤ (d : WithBot ℕ∞) →
          (∀ η ∈ supportSet M, topologicalKrullDim (closure ({η} : Set X)) = (d : WithBot ℕ∞) →
            η ∈ T) →
          (∑ η ∈ T, stalkLength M η) = N →
          ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
            Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) from
        h (∑ η ∈ T, stalkLength F η) F hFdim hT_cov rfl
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro M _ hMdim hMcov hN
        by_cases hN0 : N = 0
        · have hall0 : ∀ η ∈ T, stalkLength M η = 0 := fun η hηT ↦ by
            have hle := Finset.single_le_sum (f := fun x ↦ stalkLength M x)
              (fun _ _ ↦ Nat.zero_le _) hηT
            omega
          have hMlt : supportDim M < (d : WithBot ℕ∞) := by
            rcases (supportSet M).eq_empty_or_nonempty with hemp | hne
            · have _ : IsEmpty (IrreducibleCloseds (supportSet M)) :=
                ⟨fun C ↦ by
                  obtain ⟨⟨x, hx⟩, _⟩ := C.isIrreducible.nonempty
                  rw [hemp] at hx; exact hx⟩
              change Order.krullDim (IrreducibleCloseds (supportSet M)) < (d : WithBot ℕ∞)
              rw [Order.krullDim_eq_bot]
              exact WithBot.bot_lt_coe _
            · have hpt_lt : ∀ ξ ∈ supportSet M,
                  topologicalKrullDim (closure ({ξ} : Set X)) < (d : WithBot ℕ∞) := by
                intro ξ hξM
                have hsub : closure ({ξ} : Set X) ⊆ supportSet M :=
                  (isClosed_supportSet M).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξM)
                have hle : topologicalKrullDim (closure ({ξ} : Set X)) ≤ (d : WithBot ℕ∞) :=
                  ((Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le).trans
                    hMdim
                refine lt_of_le_of_ne hle fun heq ↦ ?_
                have hξT : ξ ∈ T := hMcov ξ hξM heq
                have h0 : stalkLength M ξ = 0 := hall0 ξ hξT
                have hpos := (stalkLength_pos_iff_nontrivial_of_ne_top M ξ
                  (hmin_of_dim M hMdim ξ hξT)).mpr hξM
                omega
              have _ : NoetherianSpace (supportSet M) := inferInstance
              have _ : QuasiSober (supportSet M) :=
                (isClosed_supportSet M).isClosedEmbedding_subtypeVal.quasiSober
              have _ : Finite (irreducibleComponents (supportSet M)) :=
                (NoetherianSpace.finite_irreducibleComponents (α := supportSet M)).to_subtype
              obtain ⟨x₀, hx₀⟩ := hne
              have _ : Nonempty (irreducibleComponents (supportSet M)) :=
                ⟨⟨irreducibleComponent ⟨x₀, hx₀⟩, irreducibleComponent_mem_irreducibleComponents _⟩⟩
              change topologicalKrullDim (supportSet M) < (d : WithBot ℕ∞)
              rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
              obtain ⟨C, hCeq⟩ := exists_eq_ciSup_of_finite
                (f := fun C : irreducibleComponents (supportSet M) ↦ topologicalKrullDim C.1)
              rw [← hCeq]
              let ξ : supportSet M := C.2.1.genericPoint
              have hC_cl : Subtype.val '' C.1 = closure ({ξ.1} : Set X) := by
                have h1 : closure ({ξ} : Set (supportSet M)) = C.1 :=
                  C.2.1.isGenericPoint_genericPoint
                    (isClosed_of_mem_irreducibleComponents C.1 C.2)
                rw [← h1]
                have h2 := (isClosed_supportSet M).isClosedEmbedding_subtypeVal.closure_image_eq
                  ({ξ} : Set _)
                simpa only [Set.image_singleton] using h2.symm
              have hdimC :
                  topologicalKrullDim C.1 = topologicalKrullDim (closure ({ξ.1} : Set X)) := by
                let e : C.1 ≃ₜ closure ({ξ.1} : Set X) :=
                  (Topology.IsEmbedding.subtypeVal.comp
                    Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
                    (Homeomorph.setCongr (by
                      simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
                        using hC_cl))
                exact e.isHomeomorph.topologicalKrullDim_eq
              rw [hdimC]
              exact hpt_lt ξ.1 ξ.2
          cases d with
          | zero =>
            have hM_zero : IsZero M :=
              isZero_of_supportSet_eq_empty (supportSet_eq_empty_of_supportDim_lt_zero hMlt)
            refine ⟨0, fun m _ q _ ↦ ?_⟩
            have hML_zero : IsZero (M ⊗ (L.zpow m).obj) :=
              (MonoidalCategory.tensorRight (L.zpow m).obj).map_isZero hM_zero
            have hH_zero : IsZero ((cohomologyFunctor X q).obj (M ⊗ (L.zpow m).obj)) :=
              (cohomologyFunctor X q).map_isZero hML_zero
            refine ⟨fun a b ↦ ?_⟩
            have h1 : (𝟙 ((cohomologyFunctor X q).obj (M ⊗ (L.zpow m).obj))) = 0 :=
              hH_zero.eq_of_src _ _
            have ha : a = 0 := ConcreteCategory.congr_hom h1 a
            have hb : b = 0 := ConcreteCategory.congr_hom h1 b
            exact ha.trans hb.symm
          | succ d' =>
            have hM_le : supportDim M ≤ (d' : WithBot ℕ∞) := by
              cases hval : supportDim M with
              | bot => exact bot_le
              | coe e =>
                rw [hval] at hMlt
                cases e with
                | top =>
                  have h1 : (⊤ : ℕ∞) < ((d' + 1 : ℕ) : ℕ∞) := by exact_mod_cast hMlt
                  exact (not_lt_of_ge le_top h1).elim
                | coe s =>
                  have hs : s < d' + 1 := by exact_mod_cast hMlt
                  exact_mod_cast Nat.le_of_lt_succ hs
            exact ih_dim d' (Nat.lt_succ_self d') M hM_le
        · have hex : ∃ η ∈ T, 0 < stalkLength M η := by
            by_contra h
            push Not at h
            have hsum0 : ∑ η ∈ T, stalkLength M η = 0 :=
              Finset.sum_eq_zero fun η hη ↦ Nat.eq_zero_of_le_zero (h η hη)
            exact hN0 (hN.symm.trans hsum0)
          obtain ⟨η, hηT, hη_pos⟩ := hex
          have hη_nt : Nontrivial (M.presheaf.stalk η) :=
            (stalkLength_pos_iff_nontrivial_of_ne_top M η (hmin_of_dim M hMdim η hηT)).mp hη_pos
          let Z := closedPointClosure η
          let i := closedPointClosureι η
          have _ : IsNoetherian Z := isNoetherian_of_finiteType i
          have _ : IsLocallyNoetherian Z := inferInstance
          let G : Z.Modules := (Scheme.Modules.pullback i).obj M
          have _ : G.IsCoherent := inferInstance
          let Q : X.Modules := (Scheme.Modules.pushforward i).obj G
          have _ : Q.IsCoherent := Scheme.Modules.isCoherent_pushforward_of_isFinite i G
          let ψ : M ⟶ Q := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
          have _ : Epi ψ := epi_unit_app_of_isClosedImmersion i M
          let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
          have hS : S.ShortExact :=
            ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel ψ))
              inferInstance inferInstance
          have _ : S.X₁.IsCoherent := inferInstanceAs (kernel ψ).IsCoherent
          have hK_sub : supportSet S.X₁ ⊆ supportSet M := supportSet_subset_of_mono (kernel.ι ψ)
          have hK_dim : supportDim S.X₁ ≤ (d : WithBot ℕ∞) :=
            (supportDim_le_of_subset hK_sub).trans hMdim
          have hK_cov : ∀ η' ∈ supportSet S.X₁,
              topologicalKrullDim (closure ({η'} : Set X)) = (d : WithBot ℕ∞) → η' ∈ T :=
            fun η' hη' hdim' ↦ hMcov η' (hK_sub hη') hdim'
          have hQ_pos : 0 < stalkLength Q η := by
            have hQ_nt : Nontrivial (Q.presheaf.stalk η) :=
              nontrivial_stalk_pushforward_pullback_closedPointClosure M η hη_nt
            have hQ_sub : supportSet Q ⊆ supportSet M := supportSet_subset_of_epi ψ
            exact (stalkLength_pos_iff_nontrivial_of_ne_top Q η
              (hmin_of_dim Q ((supportDim_le_of_subset hQ_sub).trans hMdim) η hηT)).mpr hQ_nt
          have hK_lt : ∑ η' ∈ T, stalkLength S.X₁ η' < N := by
            rw [← hN]
            have hsum_eq :
                (∑ η' ∈ T, stalkLength S.X₁ η') + (∑ η' ∈ T, stalkLength Q η') =
                  ∑ η' ∈ T, stalkLength M η' := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun η' hη'T ↦
                (stalkLength_shortExact hS η' (hmin_of_dim M hMdim η' hη'T)).symm
            have hQ_sum_pos : 0 < ∑ η' ∈ T, stalkLength Q η' :=
              lt_of_lt_of_le hQ_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hηT)
            omega
          obtain ⟨m₁, hm₁⟩ := ih (∑ η' ∈ T, stalkLength S.X₁ η') hK_lt S.X₁ hK_dim hK_cov rfl
          have _ : IsProper (Z ↘ Spec (.of k)) := by
            change IsProper (i ≫ (X ↘ Spec (.of k)))
            infer_instance
          obtain ⟨m₂, hm₂⟩ := serre_vanishing_of_isAmple (R := k)
            ((InvertibleSheaf.pullback i).obj L) (hZ η) G
          refine ⟨max m₁ m₂, fun m hm q hq ↦ ?_⟩
          have hSm : (S.map (MonoidalCategory.tensorRight (L.zpow m).obj)).ShortExact :=
            Scheme.Modules.shortExact_map_tensorRight (L.zpow m).obj hS
          have hsubK : Subsingleton (Cohomology (S.X₁ ⊗ (L.zpow m).obj) q) :=
            hm₁ m (le_of_max_le_left hm) q hq
          have hsubQ : Subsingleton (Cohomology (Q ⊗ (L.zpow m).obj) q) := by
            have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj (L.zpow m)) =
                LineBundleClass.mk (((InvertibleSheaf.pullback i).obj L).zpow m) := by
              rw [← LineBundleClass.pullback_mk, InvertibleSheaf.mk_zpow, InvertibleSheaf.mk_zpow,
                ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply,
                ← LineBundleClass.pullbackHom_apply, map_zpow]
            obtain ⟨eL⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
            let eQ : Q ⊗ (L.zpow m).obj ≅
                (Scheme.Modules.pushforward i).obj
                  (G ⊗ (((InvertibleSheaf.pullback i).obj L).zpow m).obj) :=
              pushforwardTensorIso i G (L.zpow m) ≪≫
                (Scheme.Modules.pushforward i).mapIso (whiskerLeftIso G eL)
            have _ : Subsingleton
                (Cohomology (G ⊗ (((InvertibleSheaf.pullback i).obj L).zpow m).obj) q) :=
              hm₂ m (le_of_max_le_right hm) q hq
            have hsubPush : Subsingleton
                (Cohomology ((Scheme.Modules.pushforward i).obj
                  (G ⊗ (((InvertibleSheaf.pullback i).obj L).zpow m).obj)) q) :=
              (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i k
                (G ⊗ (((InvertibleSheaf.pullback i).obj L).zpow m).obj) q).toEquiv.subsingleton
            exact (((cohomologyFunctor X q).mapIso eQ).addCommGroupIsoToAddEquiv.toEquiv
              ).subsingleton_congr.mpr hsubPush
          exact Scheme.Modules.subsingleton_cohomology_X₂ hSm q hsubK hsubQ
  intro F _
  cases hdim : topologicalKrullDim X with
  | bot =>
    refine hmain 0 F ?_
    calc
      supportDim F ≤ topologicalKrullDim X :=
        (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
      _ = ⊥ := hdim
      _ ≤ (0 : WithBot ℕ∞) := bot_le
  | coe e =>
    cases e with
    | top => exact (hdim_ne hdim).elim
    | coe d =>
      refine hmain d F ?_
      calc
        supportDim F ≤ topologicalKrullDim X :=
          (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
        _ = (d : WithBot ℕ∞) := hdim

/-- **Reduction of ampleness to integral closed subschemes**: on a proper `k`-scheme `X`, an
invertible sheaf `L` is ample if its pullback to every integral closed subscheme
`closedPointClosure η` is ample. -/
theorem isAmple_of_forall_closedIntegral
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X)
    (hZ : ∀ η : X, ((InvertibleSheaf.pullback (closedPointClosureι η)).obj L).IsAmple) :
    L.IsAmple := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  refine isAmple_of_serre_vanishing_one k L fun F _ ↦ ?_
  obtain ⟨m₀, hm₀⟩ := serre_vanishing_of_forall_closedIntegral k L hZ F
  let m : ℕ := Int.toNat (max m₀ 1)
  have hm_ge : m₀ ≤ (m : ℤ) := by dsimp only [m]; omega
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  exact ⟨m, hm_pos, hm₀ (m : ℤ) hm_ge 1 Nat.one_pos⟩

end IntegralReduction

end AlgebraicGeometry
