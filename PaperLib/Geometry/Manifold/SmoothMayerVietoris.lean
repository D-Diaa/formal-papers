/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Singular.SubcomplexSmallChains
public import PaperLib.Geometry.Manifold.SmoothSingularHomotopy
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham

import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Geometry.Manifold.DeRham.DegreeZero

/-!
# Mayer–Vietoris Sequences for Smooth Singular Cochains and De Rham Integration

This module establishes the smooth singular Mayer–Vietoris pushout square for two open subsets
`U, V : TopologicalSpace.Opens M` of a manifold `M`, and deduces the Mayer–Vietoris inductive step
for comparing singular cohomology, smooth singular cohomology, and de Rham cohomology:

1. **Smooth singular Mayer–Vietoris pushout square
   (`SmoothSingular.isPushout_smoothSingular_inter_smallSubcomplex`)**:
   Inside `U ⊔ V`, the smooth singular subcomplexes of `U ⊓ V`, `U`, `V`, and the subcomplex
   `SmoothSingular.smallSubcomplex I U V` of smooth singular simplices on `U ⊔ V` subordinate to
   `{U, V}` form a pushout square of simplicial sets whose top map is a monomorphism.
2. **Smooth singular vs. singular cochain quasi-isomorphism step
   (`SmoothSingular.quasiIso_cochainComplexMap_smoothSingular_ι_sup`)**:
   Whenever the inclusions of smooth singular subcomplexes into singular simplicial sets induce
   cochain quasi-isomorphisms on `U`, `V`, and `U ⊓ V`, the same holds on `U ⊔ V`.
3. **De Rham vs. smooth singular integration and finiteness steps
   (`SmoothSingular.quasiIso_deRhamIntegration_sup`,
   `SmoothSingular.finite_deRhamCohomology_sup`)**:
   Whenever `TauCeti.deRhamIntegration` is a quasi-isomorphism on `U`, `V`, and `U ⊓ V`, it is a
   quasi-isomorphism on `U ⊔ V`; and whenever de Rham cohomology is finite-dimensional over `ℝ` in
   every degree on `U`, `V`, and `U ⊓ V`, it is finite-dimensional over `ℝ` in every degree on
   `U ⊔ V`.

## Main declarations

* `SmoothSingular.smallSubcomplex`
* `SmoothSingular.smoothSingularToSmallSubcomplex`
* `SmoothSingular.isPushout_smoothSingular_inter_smallSubcomplex`
* `SmoothSingular.shortExact_smoothSingularMayerVietorisCochainShortComplex`
* `SmoothSingular.quasiIso_cochainComplexMap_smoothSingular_ι_sup`
* `SmoothSingular.quasiIso_deRhamIntegration_sup`
* `SmoothSingular.finite_deRhamCohomology_sup`
-/

public section

noncomputable section

open CategoryTheory Convexity Limits Opposite Set Simplicial TopologicalSpace Topology
open scoped ContDiff Manifold

universe w v u

namespace SmoothSingular

/-! ### 1. The smooth singular Mayer–Vietoris pushout square -/

section Pushout

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

private lemma isOpen_leftOpenSubset (U V : Opens M) :
    IsOpen ((Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M)) :=
  U.isOpen.preimage continuous_subtype_val

private lemma isOpen_rightOpenSubset (U V : Opens M) :
    IsOpen ((Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)) :=
  V.isOpen.preimage continuous_subtype_val

private lemma iUnion_openPair (U V : Opens M) :
    (⋃ i : Fin 2, ![(Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M),
      (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)] i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_preimage, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact x.2

/-- The subcomplex of smooth singular simplices on `U ⊔ V` whose images are contained in `U` or
in `V`. -/
abbrev smallSubcomplex (U V : Opens M) :
    (TopCat.toSSet.obj (TopCat.of ↥(U ⊔ V))).Subcomplex :=
  TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V) ⊓
    (TopCat.of ↥(U ⊔ V)).smallSingularSubcomplex
      ![(Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M),
        (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)]

private def openInclTop {K W : Opens M} (h : K ≤ W) : TopCat.of K ⟶ TopCat.of W :=
  TopCat.ofHom ⟨Opens.inclusion h, continuous_inclusion h⟩

private lemma mono_ofHom_opens_inclusion {K W : Opens M} (h : K ≤ W)
    (hc : Continuous (Opens.inclusion h)) :
    Mono (TopCat.ofHom ⟨Opens.inclusion h, hc⟩) :=
  (TopCat.mono_iff_injective _).mpr fun _ _ hab ↦
    Subtype.ext (by simpa using congrArg Subtype.val hab)

private lemma mono_openInclTop {K W : Opens M} (h : K ≤ W) : Mono (openInclTop h) :=
  mono_ofHom_opens_inclusion h (continuous_inclusion h)

private lemma mem_range_smoothIncl_iff (U V K : Opens M) (hKW : K ≤ U ⊔ V)
    {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (TopCat.of ↥(U ⊔ V))).obj n) :
    σ ∈ (SSet.Subcomplex.range
        ((TauCeti.smoothSingularSubcomplex I K).ι ≫
          TopCat.toSSet.map (openInclTop hKW))).obj n ↔
      σ ∈ (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).obj n ∧
        Set.range ((TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n σ) ⊆
          (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (K : Set M) := by
  constructor
  · rintro ⟨⟨τ, hτ⟩, hσ⟩
    have hτ' : (TopCat.toSSet.map (openInclTop hKW)).app n τ = σ := hσ
    have hsm : σ ∈ (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).obj n := by
      have hle := TauCeti.smoothSingularSubcomplex_le_preimage (I := I) (J := I)
        (M := K) (N := ↥(U ⊔ V)) (φ := Opens.inclusion hKW) (contMDiff_inclusion hKW)
      have hmem := hle n hτ
      change (TopCat.toSSet.map (openInclTop hKW)).app n τ ∈
        (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).obj n at hmem
      rwa [hτ'] at hmem
    refine ⟨hsm, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [← hτ', TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    exact ((TopCat.of K).toSSetObjEquiv n τ z).2
  · rintro ⟨hσ, hrng⟩
    let g : C(StdSimplex ℝ (Fin (n.unop.len + 1)), K) :=
      ⟨fun z ↦ ⟨(((TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n σ z) : M), hrng ⟨z, rfl⟩⟩,
        (continuous_subtype_val.comp ((TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n σ).continuous
          ).subtype_mk _⟩
    let τ : (TopCat.toSSet.obj (TopCat.of K)).obj n := ((TopCat.of K).toSSetObjEquiv n).symm g
    have hτ_sm : τ ∈ (TauCeti.smoothSingularSubcomplex I K).obj n := by
      rw [TauCeti.mem_smoothSingularSubcomplex_iff] at hσ ⊢
      have hσ_M : TauCeti.ContMDiffOnSubset I ∞
          (Subtype.val ∘ ((TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n σ ∘
            TauCeti.fullSimplexEquivStdSimplex n.unop.len)) :=
        (contMDiffOnSubset_opens_iff (U ⊔ V) _).mpr hσ
      refine (contMDiffOnSubset_opens_iff K _).mp ?_
      have heq : (Subtype.val ∘ ((TopCat.of K).toSSetObjEquiv n τ ∘
            TauCeti.fullSimplexEquivStdSimplex n.unop.len)) =
          Subtype.val ∘ ((TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n σ ∘
            TauCeti.fullSimplexEquivStdSimplex n.unop.len) := by
        simp only [τ, Equiv.apply_symm_apply]
        rfl
      rw [heq]
      exact hσ_M
    refine ⟨⟨τ, hτ_sm⟩, ?_⟩
    apply ((TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n).injective
    change (TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n ((TopCat.toSSet.map (openInclTop hKW)).app n τ) =
      (TopCat.of ↥(U ⊔ V)).toSSetObjEquiv n σ
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
    ext z
    simp [τ, openInclTop, g, Opens.inclusion]

/-- The inclusion of the smooth singular subcomplex of an open subset `K ≤ U` (or `K ≤ V`) into
`SmoothSingular.smallSubcomplex I U V`. -/
def smoothSingularToSmallSubcomplex (U V K : Opens M) (hKU : K ≤ U ⊔ V)
    (hsub : (K : Set M) ⊆ (U : Set M) ∨ (K : Set M) ⊆ (V : Set M)) :
    (TauCeti.smoothSingularSubcomplex I K : SSet.{u}) ⟶
      (smallSubcomplex I U V : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((TauCeti.smoothSingularSubcomplex I K).ι ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨Opens.inclusion hKU, continuous_inclusion hKU⟩)) (by
      rintro n _ ⟨σ, rfl⟩
      have hmem := (mem_range_smoothIncl_iff I U V K hKU _).mp ⟨σ, rfl⟩
      refine ⟨hmem.1, ?_⟩
      rw [TopCat.mem_smallSingularSubcomplex_iff]
      rcases hsub with h | h
      · exact ⟨0, hmem.2.trans fun _ hx ↦ h hx⟩
      · exact ⟨1, hmem.2.trans fun _ hx ↦ h hx⟩)

/-- Postcomposing `smoothSingularToSmallSubcomplex` with the subcomplex inclusion of
`smallSubcomplex` recovers the natural inclusion into `TopCat.toSSet.obj (TopCat.of ↥(U ⊔ V))`. -/
@[reassoc (attr := simp)]
lemma smoothSingularToSmallSubcomplex_ι (U V K : Opens M) (hKU : K ≤ U ⊔ V)
    (hsub : (K : Set M) ⊆ (U : Set M) ∨ (K : Set M) ⊆ (V : Set M)) :
    smoothSingularToSmallSubcomplex I U V K hKU hsub ≫ (smallSubcomplex I U V).ι =
      (TauCeti.smoothSingularSubcomplex I K).ι ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨Opens.inclusion hKU, continuous_inclusion hKU⟩) :=
  SSet.Subcomplex.lift_ι _ _

/-- Postcomposing `smoothSingularToSmallSubcomplex` with the inclusion into
`TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)` yields `TauCeti.smoothSingularSubcomplexMap`. -/
@[reassoc (attr := simp)]
lemma smoothSingularToSmallSubcomplex_comp_homOfLE (U V K : Opens M) (hKU : K ≤ U ⊔ V)
    (hsub : (K : Set M) ⊆ (U : Set M) ∨ (K : Set M) ⊆ (V : Set M)) :
    smoothSingularToSmallSubcomplex I U V K hKU hsub ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TauCeti.smoothSingularSubcomplexMap (Opens.inclusion hKU) (contMDiff_inclusion hKU) := by
  rw [← cancel_mono (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).ι, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, smoothSingularToSmallSubcomplex_ι,
    TauCeti.smoothSingularSubcomplexMap_ι]

/-- **Smooth singular Mayer–Vietoris pushout square.** For open subsets `U, V : Opens M`, the smooth
singular subcomplexes of `U ⊓ V`, `U`, `V` and the subcomplex `SmoothSingular.smallSubcomplex` of
smooth singular simplices on `U ⊔ V` subordinate to `{U, V}` form a pushout square of simplicial
sets. -/
theorem isPushout_smoothSingular_inter_smallSubcomplex (U V : Opens M) :
    IsPushout
      (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion _))
      (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _))
      (smoothSingularToSmallSubcomplex I U V U le_sup_left (Or.inl Subset.rfl))
      (smoothSingularToSmallSubcomplex I U V V le_sup_right (Or.inr Subset.rfl)) := by
  let fI := (TauCeti.smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
    TopCat.toSSet.map (openInclTop (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V))
  let fU := (TauCeti.smoothSingularSubcomplex I U).ι ≫
    TopCat.toSSet.map (openInclTop (le_sup_left : U ≤ U ⊔ V))
  let fV := (TauCeti.smoothSingularSubcomplex I V).ι ≫
    TopCat.toSSet.map (openInclTop (le_sup_right : V ≤ U ⊔ V))
  let A := SSet.Subcomplex.range fI
  let B := SSet.Subcomplex.range fU
  let C := SSet.Subcomplex.range fV
  let D := smallSubcomplex I U V
  have h_inf : B ⊓ C = A := by
    ext n σ
    change (σ ∈ B.obj n ∧ σ ∈ C.obj n) ↔ σ ∈ A.obj n
    rw [mem_range_smoothIncl_iff I U V U le_sup_left,
      mem_range_smoothIncl_iff I U V V le_sup_right,
      mem_range_smoothIncl_iff I U V (U ⊓ V) (inf_le_left.trans le_sup_left)]
    constructor
    · rintro ⟨⟨hsm, hU⟩, ⟨_, hV⟩⟩
      exact ⟨hsm, fun _ hx ↦ ⟨hU hx, hV hx⟩⟩
    · rintro ⟨hsm, hUV⟩
      exact ⟨⟨hsm, fun _ hx ↦ (hUV hx).1⟩, ⟨hsm, fun _ hx ↦ (hUV hx).2⟩⟩
  have h_sup : B ⊔ C = D := by
    ext n σ
    change (σ ∈ B.obj n ∨ σ ∈ C.obj n) ↔
      σ ∈ (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).obj n ∧
        σ ∈ ((TopCat.of ↥(U ⊔ V)).smallSingularSubcomplex
          ![(Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M),
            (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)]).obj n
    rw [mem_range_smoothIncl_iff I U V U le_sup_left,
      mem_range_smoothIncl_iff I U V V le_sup_right,
      TopCat.mem_smallSingularSubcomplex_iff]
    simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have sq : SSet.Subcomplex.BicartSq A B C D := ⟨h_sup, h_inf⟩
  have : Mono (openInclTop (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)) := mono_openInclTop _
  have : Mono (openInclTop (le_sup_left : U ≤ U ⊔ V)) := mono_openInclTop _
  have : Mono (openInclTop (le_sup_right : V ≤ U ⊔ V)) := mono_openInclTop _
  have hi : Mono fI := inferInstance
  have hu : Mono fU := inferInstance
  have hv : Mono fV := inferInstance
  refine sq.isPushout.of_iso'
    (asIso (SSet.Subcomplex.toRange fI))
    (asIso (SSet.Subcomplex.toRange fU))
    (asIso (SSet.Subcomplex.toRange fV)) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono B.ι]
    change fI = TauCeti.smoothSingularSubcomplexMap (Opens.inclusion inf_le_left)
      (contMDiff_inclusion _) ≫ fU
    rw [← Category.assoc, TauCeti.smoothSingularSubcomplexMap_ι, Category.assoc,
      ← Functor.map_comp]
    rfl
  · rw [← cancel_mono C.ι]
    change fI = TauCeti.smoothSingularSubcomplexMap (Opens.inclusion inf_le_right)
      (contMDiff_inclusion _) ≫ fV
    rw [← Category.assoc, TauCeti.smoothSingularSubcomplexMap_ι, Category.assoc,
      ← Functor.map_comp]
    rfl
  · rw [← cancel_mono D.ι]
    exact (smoothSingularToSmallSubcomplex_ι I U V U le_sup_left (Or.inl Subset.rfl)).symm
  · rw [← cancel_mono D.ι]
    exact (smoothSingularToSmallSubcomplex_ι I U V V le_sup_right (Or.inr Subset.rfl)).symm

private lemma mono_smoothSingularSubcomplexMap_inf_left (U V : Opens M) :
    Mono (TauCeti.smoothSingularSubcomplexMap
      (I := I) (J := I) (M := ↥(U ⊓ V)) (N := U)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion (n := ∞) _)) := by
  let hφ : ContMDiff I I ∞ (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) :=
    contMDiff_inclusion (n := ∞) _
  have : Mono (TopCat.ofHom (⟨Opens.inclusion (inf_le_left : U ⊓ V ≤ U), hφ.continuous⟩ :
      C(↥(U ⊓ V), U))) :=
    mono_ofHom_opens_inclusion (M := M) (inf_le_left : U ⊓ V ≤ U) _
  exact mono_of_mono_fac (TauCeti.smoothSingularSubcomplexMap_ι hφ)

/-- **Short exact cochain sequence for smooth singular Mayer–Vietoris.** Applying the linear Yoneda
functor to the smooth singular Mayer–Vietoris pushout square yields a short exact sequence of
cochain complexes. -/
theorem shortExact_smoothSingularMayerVietorisCochainShortComplex
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C) (U V : Opens M) :
    (SSet.mayerVietorisCochainShortComplex R k A
      (isPushout_smoothSingular_inter_smallSubcomplex I U V).toCommSq).ShortExact := by
  have := mono_smoothSingularSubcomplexMap_inf_left I U V
  exact SSet.shortExact_mayerVietorisCochainShortComplex R k A
    (isPushout_smoothSingular_inter_smallSubcomplex I U V)

end Pushout

/-! ### 2. Cochain quasi-isomorphism step for singular vs. smooth singular -/

section SingularComparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

private lemma quasiIso_comp
    {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    {K L M' : HomologicalComplex C c} {f : K ⟶ L} {g : L ⟶ M'}
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (f ≫ g) := by
  rw [quasiIso_iff] at hf hg ⊢
  intro n
  have _ : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp (hf n)
  have _ : IsIso (HomologicalComplex.homologyMap g n) :=
    (quasiIsoAt_iff_isIso_homologyMap g n).mp (hg n)
  rw [quasiIsoAt_iff_isIso_homologyMap, HomologicalComplex.homologyMap_comp]
  exact IsIso.comp_isIso

private lemma isIso_cochainComplexMap_of_iso
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C)
    {X Y : SSet.{u}} (e : X ≅ Y) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) e.hom) := by
  have _ : IsIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) e.hom) :=
    ⟨⟨SSet.cochainComplexMap e.inv,
      by rw [← SSet.cochainComplexMap_comp, e.inv_hom_id, SSet.cochainComplexMap_id],
      by rw [← SSet.cochainComplexMap_comp, e.hom_inv_id, SSet.cochainComplexMap_id]⟩⟩
  exact inferInstance

private lemma quasiIso_biprod_map
    {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    {K₁ K₂ L₁ L₂ : HomologicalComplex C c} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (biprod.map f g) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmap : biprod.map f g = biprod.lift (biprod.fst ≫ f) (biprod.snd ≫ g) := by
    apply biprod.hom_ext <;> simp
  have hid : biprod.lift (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) biprod.snd = 𝟙 (K₁ ⊞ K₂) := by
    apply biprod.hom_ext <;> simp
  have hsq : HomologicalComplex.homologyMap (biprod.map f g) n ≫
      (HomologicalComplex.homologyBiprodIso L₁ L₂ n).hom =
      (HomologicalComplex.homologyBiprodIso K₁ K₂ n).hom ≫
        biprod.map (HomologicalComplex.homologyMap f n) (HomologicalComplex.homologyMap g n) := by
    rw [hmap, HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    have hl : biprod.lift
          (HomologicalComplex.homologyMap (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) n ≫
            HomologicalComplex.homologyMap f n)
          (HomologicalComplex.homologyMap (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) n ≫
            HomologicalComplex.homologyMap g n) =
        biprod.lift
          (HomologicalComplex.homologyMap (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) n)
          (HomologicalComplex.homologyMap (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) n) ≫
          biprod.map (HomologicalComplex.homologyMap f n) (HomologicalComplex.homologyMap g n) := by
      apply biprod.hom_ext <;> simp
    rw [hl, ← HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom,
      hid, HomologicalComplex.homologyMap_id, Category.id_comp]
  have _ : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp ((quasiIso_iff f).mp hf n)
  have _ : IsIso (HomologicalComplex.homologyMap g n) :=
    (quasiIsoAt_iff_isIso_homologyMap g n).mp ((quasiIso_iff g).mp hg n)
  have _ : IsIso (biprod.map (HomologicalComplex.homologyMap f n)
      (HomologicalComplex.homologyMap g n)) :=
    ⟨⟨biprod.map (inv (HomologicalComplex.homologyMap f n))
        (inv (HomologicalComplex.homologyMap g n)),
      by apply biprod.hom_ext <;> simp, by apply biprod.hom_ext <;> simp⟩⟩
  have hcomp : IsIso (HomologicalComplex.homologyMap (biprod.map f g) n ≫
      (HomologicalComplex.homologyBiprodIso L₁ L₂ n).hom) := by
    rw [hsq]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap (biprod.map f g) n)
    (HomologicalComplex.homologyBiprodIso L₁ L₂ n).hom

private lemma quasiIso_of_comp_left_quasiIso
    {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    {K L M' : HomologicalComplex C c} {f : K ⟶ L} {g : L ⟶ M'}
    (hg : QuasiIso g) (hfg : QuasiIso (f ≫ g)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have _ : IsIso (HomologicalComplex.homologyMap g n) :=
    (quasiIsoAt_iff_isIso_homologyMap g n).mp ((quasiIso_iff g).mp hg n)
  have hfg_iso : IsIso (HomologicalComplex.homologyMap (f ≫ g) n) :=
    (quasiIsoAt_iff_isIso_homologyMap (f ≫ g) n).mp ((quasiIso_iff (f ≫ g)).mp hfg n)
  rw [HomologicalComplex.homologyMap_comp] at hfg_iso
  exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap f n)
    (HomologicalComplex.homologyMap g n)

private def openHomeoLeft (U V : Opens M) :
    TopCat.of U ≅ TopCat.of ↥((Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M)) :=
  TopCat.isoOfHomeo
    { toFun := fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨(y.1 : M), y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

private def openHomeoRight (U V : Opens M) :
    TopCat.of V ≅ TopCat.of ↥((Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)) :=
  TopCat.isoOfHomeo
    { toFun := fun x ↦ ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨(y.1 : M), y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

private def openHomeoInter (U V : Opens M) :
    TopCat.of ↥(U ⊓ V) ≅
      TopCat.of ↥(((Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M)) ∩
        ((Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M))) :=
  TopCat.isoOfHomeo
    { toFun := fun x ↦ ⟨⟨x.1, Or.inl x.2.1⟩, x.2.1, x.2.2⟩
      invFun := fun y ↦ ⟨(y.1 : M), y.2.1, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- **Smooth vs. singular cochain quasi-isomorphism step.** If the inclusion of the smooth singular
subcomplex induces a quasi-isomorphism on cochains on `U`, `V`, and `U ⊓ V`, then it also induces
a quasi-isomorphism on cochains on `U ⊔ V`. -/
theorem quasiIso_cochainComplexMap_smoothSingular_ι_sup
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (A : C) (U V : Opens M)
    (hU : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (TauCeti.smoothSingularSubcomplex I U).ι))
    (hV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (TauCeti.smoothSingularSubcomplex I V).ι))
    (hUV : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (TauCeti.smoothSingularSubcomplex I ↥(U ⊓ V)).ι)) :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).ι) := by
  let XW := TopCat.of ↥(U ⊔ V)
  let uW : Set XW := (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M)
  let vW : Set XW := (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)
  let Ssmall : (TopCat.toSSet.obj XW).Subcomplex := XW.smallSingularSubcomplex ![uW, vW]
  let sq₁ := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex uW vW
  let sq₂ := isPushout_smoothSingular_inter_smallSubcomplex I U V
  let φ₁ : (TauCeti.smoothSingularSubcomplex I ↥(U ⊓ V) : SSet.{u}) ⟶
      TopCat.toSSet.obj (TopCat.of ↥(uW ∩ vW)) :=
    (TauCeti.smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
      TopCat.toSSet.map (openHomeoInter U V).hom
  let φ₂ : (TauCeti.smoothSingularSubcomplex I U : SSet.{u}) ⟶
      TopCat.toSSet.obj (TopCat.of ↥uW) :=
    (TauCeti.smoothSingularSubcomplex I U).ι ≫ TopCat.toSSet.map (openHomeoLeft U V).hom
  let φ₃ : (TauCeti.smoothSingularSubcomplex I V : SSet.{u}) ⟶
      TopCat.toSSet.obj (TopCat.of ↥vW) :=
    (TauCeti.smoothSingularSubcomplex I V).ι ≫ TopCat.toSSet.map (openHomeoRight U V).hom
  let φ₄ : (smallSubcomplex I U V : SSet.{u}) ⟶ (Ssmall : SSet.{u}) :=
    SSet.Subcomplex.homOfLE inf_le_right
  have ht : φ₁ ≫ TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := vW)))) =
      TauCeti.smoothSingularSubcomplexMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion _) ≫ φ₂ := by
    rw [Category.assoc, ← Functor.map_comp,
      TauCeti.smoothSingularSubcomplexMap_ι_assoc, ← Functor.map_comp]
    rfl
  have hl : φ₁ ≫ TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := uW)))) =
      TauCeti.smoothSingularSubcomplexMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _) ≫ φ₃ := by
    rw [Category.assoc, ← Functor.map_comp,
      TauCeti.smoothSingularSubcomplexMap_ι_assoc, ← Functor.map_comp]
    rfl
  have hr : φ₂ ≫ TopCat.toSmallSingularSubcomplex ![uW, vW]
      (Matrix.cons_val_zero uW ![vW]).superset =
      smoothSingularToSmallSubcomplex I U V U le_sup_left (Or.inl Subset.rfl) ≫ φ₄ := by
    rw [← cancel_mono Ssmall.ι, Category.assoc, TopCat.toSmallSingularSubcomplex_ι,
      Category.assoc, ← Functor.map_comp]
    conv_rhs => rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
    rw [smoothSingularToSmallSubcomplex_ι]
    congr 2
  have hb : φ₃ ≫ TopCat.toSmallSingularSubcomplex ![uW, vW]
      ((Matrix.cons_val_one uW ![vW]).trans (Matrix.cons_val_zero vW ![])).superset =
      smoothSingularToSmallSubcomplex I U V V le_sup_right (Or.inr Subset.rfl) ≫ φ₄ := by
    rw [← cancel_mono Ssmall.ι, Category.assoc, TopCat.toSmallSingularSubcomplex_ι,
      Category.assoc, ← Functor.map_comp]
    conv_rhs => rw [Category.assoc, SSet.Subcomplex.homOfLE_ι]
    rw [smoothSingularToSmallSubcomplex_ι]
    congr 2
  let Φ : SSet.mayerVietorisCochainShortComplex R k A sq₁.toCommSq ⟶
      SSet.mayerVietorisCochainShortComplex R k A sq₂.toCommSq :=
    { τ₁ := SSet.cochainComplexMap φ₄
      τ₂ := biprod.map (SSet.cochainComplexMap φ₂) (SSet.cochainComplexMap φ₃)
      τ₃ := SSet.cochainComplexMap φ₁
      comm₁₂ := by
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
            biprod.lift_fst_assoc, ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
            hr]
        · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
            biprod.lift_snd_assoc, ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp,
            hb]
      comm₂₃ := by
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, ← Category.assoc, biprod.inl_desc,
            ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, ht]
        · rw [biprod.inr_map_assoc, biprod.inr_desc, Preadditive.comp_neg, ← Category.assoc,
            biprod.inr_desc, Preadditive.neg_comp, ← SSet.cochainComplexMap_comp,
            ← SSet.cochainComplexMap_comp, hl] }
  have hS₁ : (SSet.mayerVietorisCochainShortComplex R k A sq₁.toCommSq).ShortExact :=
    SSet.shortExact_mayerVietorisCochainShortComplex R k A sq₁
  have hS₂ := shortExact_smoothSingularMayerVietorisCochainShortComplex I R k A U V
  have hφ₂ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) φ₂) := by
    rw [SSet.cochainComplexMap_comp]
    exact quasiIso_comp
      (isIso_cochainComplexMap_of_iso R k A (TopCat.toSSet.mapIso (openHomeoLeft U V))) hU
  have hφ₃ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) φ₃) := by
    rw [SSet.cochainComplexMap_comp]
    exact quasiIso_comp
      (isIso_cochainComplexMap_of_iso R k A (TopCat.toSSet.mapIso (openHomeoRight U V))) hV
  have hφ₁ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) φ₁) := by
    rw [SSet.cochainComplexMap_comp]
    exact quasiIso_comp
      (isIso_cochainComplexMap_of_iso R k A (TopCat.toSSet.mapIso (openHomeoInter U V))) hUV
  have hτ₂ : QuasiIso Φ.τ₂ := quasiIso_biprod_map hφ₂ hφ₃
  have hτ₃ : QuasiIso Φ.τ₃ := hφ₁
  have hτ₁ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) φ₄) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₁ Φ hS₁ hS₂ hτ₂ hτ₃
  have hsmall : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) Ssmall.ι) :=
    TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι R k A
      ![uW, vW] (fun i ↦ by fin_cases i <;> [exact isOpen_leftOpenSubset U V;
        exact isOpen_rightOpenSubset U V]) (iUnion_openPair U V)
  have h_inf_left : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A)
      (SSet.Subcomplex.homOfLE (inf_le_left : smallSubcomplex I U V ≤
        TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)))) :=
    SSet.Subcomplex.quasiIso_cochainComplexMap_inf_smallSingularSubcomplex_homOfLE R k A
      (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)) ![uW, vW]
      (fun i ↦ by fin_cases i <;> [exact isOpen_leftOpenSubset U V;
        exact isOpen_rightOpenSubset U V])
      (iUnion_openPair U V)
  have hcomm : SSet.cochainComplexMap (R := R) (k := k) (M := A)
        (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)).ι ≫
        SSet.cochainComplexMap (R := R) (k := k) (M := A) (SSet.Subcomplex.homOfLE inf_le_left) =
      SSet.cochainComplexMap (R := R) (k := k) (M := A) Ssmall.ι ≫
        SSet.cochainComplexMap (R := R) (k := k) (M := A) φ₄ := by
    rw [← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp]
    simp only [φ₄, SSet.Subcomplex.homOfLE_ι]
  have hcomp : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := A) Ssmall.ι ≫
      SSet.cochainComplexMap (R := R) (k := k) (M := A) φ₄) :=
    quasiIso_comp hsmall hτ₁
  rw [← hcomm] at hcomp
  exact quasiIso_of_comp_left_quasiIso h_inf_left hcomp

end SingularComparison

/-! ### 3. De Rham integration and finiteness steps -/

section DeRhamComparison

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **De Rham integration quasi-isomorphism step.** If `TauCeti.deRhamIntegration` is a
quasi-isomorphism on `U`, `V`, and `U ⊓ V`, then it is a quasi-isomorphism on `U ⊔ V`. -/
theorem quasiIso_deRhamIntegration_sup (U V : Opens M)
    (hU : QuasiIso (TauCeti.deRhamIntegration I U))
    (hV : QuasiIso (TauCeti.deRhamIntegration I V))
    (hUV : QuasiIso (TauCeti.deRhamIntegration I ↥(U ⊓ V))) :
    QuasiIso (TauCeti.deRhamIntegration I ↥(U ⊔ V)) := by
  let R₀ := ModuleCat.of ℝ ℝ
  let sq := isPushout_smoothSingular_inter_smallSubcomplex I U V
  let fMV : TauCeti.deRhamComplex I ↥(U ⊔ V) ⟶
      TauCeti.deRhamComplex I U ⊞ TauCeti.deRhamComplex I V :=
    biprod.lift
      (TauCeti.deRhamComplex.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
        (contMDiff_inclusion _))
      (TauCeti.deRhamComplex.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
        (contMDiff_inclusion _))
  let gMV : TauCeti.deRhamComplex I U ⊞ TauCeti.deRhamComplex I V ⟶
      TauCeti.deRhamComplex I ↥(U ⊓ V) :=
    biprod.desc
      (TauCeti.deRhamComplex.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion _))
      (-TauCeti.deRhamComplex.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _))
  have hzeroMV : fMV ≫ gMV = 0 := by
    dsimp only [fMV, gMV]
    rw [← TauCeti.mayerVietorisShortComplex_f (I := I) U V,
      ← TauCeti.mayerVietorisShortComplex_g (I := I) U V]
    exact (TauCeti.mayerVietorisShortComplex I U V).zero
  let S₁ : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) := ShortComplex.mk fMV gMV hzeroMV
  let S₂ := SSet.mayerVietorisCochainShortComplex R₀ ℝ R₀ sq.toCommSq
  let ψ₁ : TauCeti.deRhamComplex I ↥(U ⊔ V) ⟶
      ((smallSubcomplex I U V : SSet).chainComplex R₀).linearYonedaObj ℝ R₀ :=
    TauCeti.deRhamIntegration I ↥(U ⊔ V) ≫
      SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (SSet.Subcomplex.homOfLE (inf_le_left : smallSubcomplex I U V ≤
          TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)))
  let Φ : S₁ ⟶ S₂ :=
    { τ₁ := ψ₁
      τ₂ := biprod.map (TauCeti.deRhamIntegration I U) (TauCeti.deRhamIntegration I V)
      τ₃ := TauCeti.deRhamIntegration I ↥(U ⊓ V)
      comm₁₂ := by
        apply biprod.hom_ext
        · dsimp only [S₁, fMV, ψ₁]
          rw [Category.assoc, biprod.lift_fst, Category.assoc,
            ← SSet.cochainComplexMap_comp, smoothSingularToSmallSubcomplex_comp_homOfLE,
            Category.assoc, biprod.map_fst, ← Category.assoc, biprod.lift_fst]
          exact (TauCeti.deRhamIntegration_naturality I ↥U
            (contMDiff_inclusion (le_sup_left : U ≤ U ⊔ V))).symm
        · dsimp only [S₁, fMV, ψ₁]
          rw [Category.assoc, biprod.lift_snd, Category.assoc,
            ← SSet.cochainComplexMap_comp, smoothSingularToSmallSubcomplex_comp_homOfLE,
            Category.assoc, biprod.map_snd, ← Category.assoc, biprod.lift_snd]
          exact (TauCeti.deRhamIntegration_naturality I ↥V
            (contMDiff_inclusion (le_sup_right : V ≤ U ⊔ V))).symm
      comm₂₃ := by
        apply biprod.hom_ext'
        · dsimp only [S₁, gMV]
          rw [biprod.inl_map_assoc, biprod.inl_desc, ← Category.assoc, biprod.inl_desc]
          exact (TauCeti.deRhamIntegration_naturality I ↥(U ⊓ V)
            (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))).symm
        · dsimp only [S₁, gMV]
          rw [biprod.inr_map_assoc, biprod.inr_desc, Preadditive.comp_neg,
            ← Category.assoc, biprod.inr_desc, Preadditive.neg_comp]
          congr 1
          exact (TauCeti.deRhamIntegration_naturality I ↥(U ⊓ V)
            (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V))).symm }
  let eS₁ : TauCeti.mayerVietorisShortComplex I U V ≅ S₁ :=
    ShortComplex.isoMk
      (Iso.refl (TauCeti.deRhamComplex I ↥(U ⊔ V)))
      (Iso.refl (TauCeti.deRhamComplex I U ⊞ TauCeti.deRhamComplex I V))
      (Iso.refl (TauCeti.deRhamComplex I ↥(U ⊓ V)))
      (by
        change 𝟙 _ ≫ fMV = (TauCeti.mayerVietorisShortComplex I U V).f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, TauCeti.mayerVietorisShortComplex_f (I := I) U V])
      (by
        change 𝟙 _ ≫ gMV = (TauCeti.mayerVietorisShortComplex I U V).g ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, TauCeti.mayerVietorisShortComplex_g (I := I) U V])
  have hS₁ : S₁.ShortExact :=
    ShortComplex.shortExact_of_iso eS₁ (TauCeti.mayerVietorisShortComplex_shortExact (I := I) U V)
  have hS₂ : S₂.ShortExact :=
    shortExact_smoothSingularMayerVietorisCochainShortComplex I R₀ ℝ R₀ U V
  have hτ₁ : QuasiIso ψ₁ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₁ Φ hS₁ hS₂ (quasiIso_biprod_map hU hV) hUV
  have h_inf_left : QuasiIso (SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
      (SSet.Subcomplex.homOfLE (inf_le_left : smallSubcomplex I U V ≤
        TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V)))) :=
    SSet.Subcomplex.quasiIso_cochainComplexMap_inf_smallSingularSubcomplex_homOfLE R₀ ℝ R₀
      (TauCeti.smoothSingularSubcomplex I ↥(U ⊔ V))
      ![(Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (U : Set M),
        (Subtype.val : ↥(U ⊔ V) → M) ⁻¹' (V : Set M)]
      (fun i ↦ by fin_cases i <;> [exact isOpen_leftOpenSubset U V;
        exact isOpen_rightOpenSubset U V])
      (iUnion_openPair U V)
  exact quasiIso_of_comp_left_quasiIso h_inf_left hτ₁

end DeRhamComparison

section DeRhamFiniteness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **De Rham cohomology finiteness step.** If de Rham cohomology is finite-dimensional over `ℝ` in
every degree on `U`, `V`, and `U ⊓ V`, then it is finite-dimensional over `ℝ` in every degree on
`U ⊔ V`. -/
theorem finite_deRhamCohomology_sup (U V : Opens M)
    (hU : ∀ k, Module.Finite ℝ (TauCeti.deRhamCohomology I U k))
    (hV : ∀ k, Module.Finite ℝ (TauCeti.deRhamCohomology I V k))
    (hUV : ∀ k, Module.Finite ℝ (TauCeti.deRhamCohomology I ↥(U ⊓ V) k)) (k : ℕ) :
    Module.Finite ℝ (TauCeti.deRhamCohomology I ↥(U ⊔ V) k) := by
  cases k with
  | zero =>
    let f₀ : TauCeti.deRhamCohomology I ↥(U ⊔ V) 0 →ₗ[ℝ]
        TauCeti.deRhamCohomology I U 0 × TauCeti.deRhamCohomology I V 0 :=
      (TauCeti.deRhamCohomology.map (Opens.inclusion le_sup_left)
          (contMDiff_inclusion _) 0).prod
        (TauCeti.deRhamCohomology.map (Opens.inclusion le_sup_right)
          (contMDiff_inclusion _) 0)
    have hf₀ : Function.Injective f₀ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨φ, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective I 0 c
      have hφL : TauCeti.deRhamCohomology.mk I 0 (TauCeti.closedForms.mpullback
          (Opens.inclusion le_sup_left) (contMDiff_inclusion _) 0 φ) = 0 := by
        simpa [f₀, TauCeti.deRhamCohomology.map_mk] using congrArg Prod.fst hc
      have hφR : TauCeti.deRhamCohomology.mk I 0 (TauCeti.closedForms.mpullback
          (Opens.inclusion le_sup_right) (contMDiff_inclusion _) 0 φ) = 0 := by
        simpa [f₀, TauCeti.deRhamCohomology.map_mk] using congrArg Prod.snd hc
      rw [TauCeti.deRhamCohomology.mk_eq_zero_iff, TauCeti.exactForms_zero,
        Submodule.mem_bot] at hφL hφR
      rw [TauCeti.closedForms.coe_mpullback] at hφL hφR
      have hprod : ((TauCeti.SmoothForm.mpullback (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
            (contMDiff_inclusion _)).prod
          (TauCeti.SmoothForm.mpullback (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
            (contMDiff_inclusion _))) φ.1 = 0 :=
        Prod.ext hφL hφR
      have hφ0 : φ.1 = 0 := TauCeti.SmoothForm.injective_mayerVietoris U V (by rwa [map_zero])
      rw [show φ = 0 from Subtype.ext hφ0, map_zero]
    let _ := hU 0
    let _ := hV 0
    exact Module.Finite.of_injective f₀ hf₀
  | succ n =>
    have hS := TauCeti.mayerVietorisShortComplex_shortExact (I := I) U V
    have hex := hS.homology_exact₁ n (n + 1) rfl
    have hrk : LinearMap.range (hS.δ n (n + 1) rfl).hom =
        LinearMap.ker (HomologicalComplex.homologyMap
          (TauCeti.mayerVietorisShortComplex I U V).f (n + 1)).hom :=
      hex.moduleCat_range_eq_ker
    let f₁ := (hS.δ n (n + 1) rfl).hom
    let g₁ := (HomologicalComplex.homologyMap
      (TauCeti.mayerVietorisShortComplex I U V).f (n + 1)).hom
    let H := HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.up ℕ)
    have _ : Module.Finite ℝ ((TauCeti.mayerVietorisShortComplex I U V).X₃.homology n) := by
      let _ : Module.Finite ℝ ((H n).obj (TauCeti.deRhamComplex I ↥(U ⊓ V))) := hUV n
      exact Module.Finite.equiv
        (((H n).mapIso
          (eqToIso (TauCeti.mayerVietorisShortComplex_X₃ (I := I) U V))).symm).toLinearEquiv
    let eMid : ((TauCeti.deRhamComplex I U ⊞ TauCeti.deRhamComplex I V).homology (n + 1)) ≃ₗ[ℝ]
        TauCeti.deRhamCohomology I U (n + 1) × TauCeti.deRhamCohomology I V (n + 1) :=
      ((HomologicalComplex.homologyBiprodIso _ _ (n + 1)).trans
        (ModuleCat.biprodIsoProd _ _)).toLinearEquiv
    let _ := hU (n + 1)
    let _ := hV (n + 1)
    let _ : Module.Finite ℝ
        ((H (n + 1)).obj (TauCeti.deRhamComplex I U ⊞ TauCeti.deRhamComplex I V)) :=
      Module.Finite.equiv eMid.symm
    have _ : Module.Finite ℝ ((TauCeti.mayerVietorisShortComplex I U V).X₂.homology (n + 1)) :=
      Module.Finite.equiv
        (((H (n + 1)).mapIso
          (eqToIso (TauCeti.mayerVietorisShortComplex_X₂ (I := I) U V))).symm).toLinearEquiv
    have hfinKer : Module.Finite ℝ (LinearMap.ker g₁) := by
      change Module.Finite ℝ (LinearMap.ker
        (HomologicalComplex.homologyMap
          (TauCeti.mayerVietorisShortComplex I U V).f (n + 1)).hom)
      rw [← hrk]
      exact Module.Finite.range f₁
    have hfinQuot : Module.Finite ℝ
        (((TauCeti.mayerVietorisShortComplex I U V).X₁.homology (n + 1)) ⧸
          LinearMap.ker g₁) :=
      Module.Finite.equiv g₁.quotKerEquivRange.symm
    have hfin1 : Module.Finite ℝ
        ((TauCeti.mayerVietorisShortComplex I U V).X₁.homology (n + 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker g₁)
    let _ : Module.Finite ℝ ((H (n + 1)).obj (TauCeti.mayerVietorisShortComplex I U V).X₁) :=
      hfin1
    exact Module.Finite.equiv
      ((H (n + 1)).mapIso
        (eqToIso (TauCeti.mayerVietorisShortComplex_X₁ (I := I) U V))).toLinearEquiv

end DeRhamFiniteness

end SmoothSingular
