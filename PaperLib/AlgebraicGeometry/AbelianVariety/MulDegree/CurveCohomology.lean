module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveSeesaw
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import PaperLib.AlgebraicGeometry.Positivity.Cones

import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Cohomology and Local Grauert Bases on Products with a Smooth Proper Curve

This module provides the curve-product cohomology and Grauert base-change infrastructure used in
the proof of the theorem of the cube for `C ×_K Y ×_K Z`:

1. `exists_nonspecial_lineBundle_and_point`: on any smooth proper curve `C` over an algebraically
   closed field `K`, there exist a degree-`g` invertible sheaf `M₀` with `h⁰(M₀) = 1`, `h¹(M₀) = 0`,
   a nonzero global section `s₀`, and a `K`-rational point `x₁` outside the zero locus of `s₀`.
2. Fibre identifications for rational slices and affine base charts on `C ×_K S`.
3. `isConst_chi_and_isOpen_h1_zero_curve_prod`: constancy of fibre Euler characteristic and
   openness of the `H¹ = 0` locus on `C ×_K S`.
4. `exists_grauert_local_basis_curve_prod`: local Grauert basis sections on `C ×_K S` over basic
   opens `S.basicOpen f` where `h⁰ = 1` and `h¹ = 0`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace Order
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-- Scoped `Over` instance viewing `f.fiber y` over `Spec (.of (Y.residueField y))`. -/
scoped instance fiberOver {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    (f.fiber y).Over (Spec (.of (Y.residueField y))) :=
  ⟨f.fiberToSpecResidueField y⟩

/-! ### 1. Nonspecial Degree-`g` Line Bundle on a Smooth Proper Curve -/

section NonspecialBundle

/-- On a smooth proper curve `C` over an algebraically closed field `K`, there exists a nonspecial
invertible sheaf `M₀` with `h⁰(M₀) = 1`, `h¹(M₀) = 0`, a global section `s₀`, and a `K`-rational
point `x₁` at which `s₀` does not vanish. -/
theorem exists_nonspecial_lineBundle_and_point {K : Type u} [Field K] [IsAlgClosed K]
    (C : Scheme.{u}) [Scheme.Over C (Spec (.of K))] [C.IsCurveOver K]
    [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)] :
    ∃ (M₀ : InvertibleSheaf C) (s₀ : Γ(M₀.obj, ⊤)) (x₁ : Spec (.of K) ⟶ C),
      x₁ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧
        x₁ (IsLocalRing.closedPoint K) ∈ M₀.obj.nonvanishingLocus s₀ ∧
        Module.finrank K (Cohomology M₀.obj 0) = 1 ∧
        Module.finrank K (Cohomology M₀.obj 1) = 0 ∧
        FiniteDimensional K (Cohomology M₀.obj 0) ∧
        FiniteDimensional K (Cohomology M₀.obj 1) := by
  have hF : TauCeti.IsFunctionField K C.functionField := Scheme.IsCurveOver.isFunctionField
  have hdim : ∀ x : C, coheight x ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := K)
  have : AlgebraicGeometry.IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  have : C.IsSeparated := ⟨by
    have : IsSeparated ((C ↘ Spec (.of K)) ≫ terminal.from _) := inferInstance
    rwa [terminal.comp_from] at this⟩
  have hex : ValuativeCriterion.Existence (C ↘ Spec (.of K)) :=
    Scheme.IsCurveOver.valuativeCriterion_existence K C
  have hk : IsIntegrallyClosedIn K C.functionField :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hinf : ({P : TauCeti.Place K C.functionField | P.degree = 1}).Infinite :=
    TauCeti.Place.infinite_setOf_degree_eq_one hF
  obtain ⟨B, -, -, hBdeg, hBdim, -⟩ := TauCeti.Divisor.exists_degree_eq_genus_dim_eq_one hF hk
    (T := {P : TauCeti.Place K C.functionField | P.degree = 1}) (fun _ hP ↦ hP)
    (by rw [hinf.encard_eq]; exact le_top)
  let D : SchemeWeilDivisor C := (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).symm B
  let M₀ : InvertibleSheaf C := SchemeWeilDivisor.toInvertibleSheaf hdim D
  have h0 : Module.finrank K (Cohomology M₀.obj 0) = 1 := by
    rw [SchemeWeilDivisor.toInvertibleSheaf_obj,
      SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim hex hdim,
      AddEquiv.apply_symm_apply]
    exact hBdim
  have hfin0_M : FiniteDimensional K (Cohomology M₀.obj 0) :=
    Module.finite_of_finrank_pos (by omega)
  have hfin1_sheafD : FiniteDimensional K (Cohomology (SchemeWeilDivisor.sheaf D) 1) :=
    SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF D
  have hfin1_M : FiniteDimensional K (Cohomology M₀.obj 1) := by
    rwa [SchemeWeilDivisor.toInvertibleSheaf_obj]
  have hfin1_sheaf0 : FiniteDimensional K (Cohomology (SchemeWeilDivisor.sheaf (0 :
      SchemeWeilDivisor C)) 1) :=
    SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0
  have hfin1_O : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr K
      (SchemeWeilDivisor.sheafZeroIsoTrivial hdim) 1).mp hfin1_sheaf0
  have h0_O : Module.finrank K (Cohomology (InvertibleSheaf.trivial C).obj 0) = 1 :=
    SchemeWeilDivisor.finrank_cohomology_zero_trivial_eq_one_of_isIntegrallyClosedIn hex hdim hF hk
  have hfin0_O : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Module.finite_of_finrank_pos (by omega)
  have hg : Module.finrank K (Cohomology (InvertibleSheaf.trivial C).obj 1) =
      TauCeti.genus K C.functionField := by
    have hgen := SchemeWeilDivisor.genus_eq_genus_functionField hex hdim hF hk
    rwa [Scheme.genus_def] at hgen
  have hreldim : RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_one_of_isCurveOver K (X := C)
  have hdeg_eq : M₀.eulerDegree K = (TauCeti.genus K C.functionField : ℤ) := by
    rw [M₀.eulerDegree_eq_relativeDegree K hdim
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D)),
      SchemeWeilDivisor.relativeDegree_equivFunctionFieldDivisor_symm, hBdeg]
  have hsub := M₀.eulerDegree_eq_finrank_sub K
  have h1 : Module.finrank K (Cohomology M₀.obj 1) = 0 := by
    rw [hdeg_eq, h0, h0_O, hg] at hsub
    omega
  have hnt : Nontrivial (Cohomology M₀.obj 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨c₀, hc₀⟩ := exists_ne (0 : Cohomology M₀.obj 0)
  let s₀ : Γ(M₀.obj, ⊤) := cohomologyZeroEquiv M₀.obj c₀
  have hs₀ : s₀ ≠ 0 := fun h ↦ hc₀ ((cohomologyZeroEquiv M₀.obj).injective (by simpa [s₀] using h))
  have hne : (M₀.obj.nonvanishingLocus s₀ : Set C).Nonempty :=
    ⟨genericPoint C, Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero M₀ hs₀⟩
  obtain ⟨x₁, hx₁_comp, hx₁_mem⟩ :=
    (M₀.obj.nonvanishingLocus s₀).isOpen.isLocallyClosed.exists_rationalPoint_mem
      (C ↘ Spec (.of K)) hne
  exact ⟨M₀, s₀, x₁, hx₁_comp, hx₁_mem, h0, h1, hfin0_M, hfin1_M⟩

end NonspecialBundle

/-! ### 2. Slice Isomorphisms at `K`-Rational Points -/

section RationalSlices

/-- The residue-field isomorphism induced by `V.2.fromSpec : Spec Γ(S, V) ⟶ S` at `q`. -/
def fromSpecResidueFieldIso {S : Scheme.{u}} (V : S.affineOpens)
    (q : PrimeSpectrum Γ(S, V.1)) :
    S.residueField (V.2.fromSpec q) ≅ (Spec Γ(S, V.1)).residueField q := by
  let q' : Spec Γ(S, V.1) := q
  have : IsOpenImmersion V.2.fromSpec := by
    rw [← V.2.isoSpec_inv_ι]
    infer_instance
  exact asIso (V.2.fromSpec.residueFieldMap q')

@[simp]
lemma fromSpecResidueFieldIso_hom {S : Scheme.{u}} (V : S.affineOpens)
    (q : PrimeSpectrum Γ(S, V.1)) :
    (fromSpecResidueFieldIso V q).hom = V.2.fromSpec.residueFieldMap q := by
  dsimp [fromSpecResidueFieldIso]

/-- Canonical isomorphism between fibres over equal points. -/
def fiberCongr {X Y : Scheme.{u}} (f : X ⟶ Y) {y₁ y₂ : Y} (h : y₁ = y₂) :
    f.fiber y₁ ≅ f.fiber y₂ :=
  eqToIso (by subst h; rfl)

@[simp]
lemma fiberCongr_hom_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y) {y₁ y₂ : Y} (h : y₁ = y₂) :
    (fiberCongr f h).hom ≫ f.fiberι y₂ = f.fiberι y₁ := by
  subst h; exact Category.id_comp _

lemma fiberCongr_hom_fiberToSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y) {y₁ y₂ : Y}
    (h : y₁ = y₂) :
    (fiberCongr f h).hom ≫ f.fiberToSpecResidueField y₂ =
      f.fiberToSpecResidueField y₁ ≫ Spec.map (Y.residueFieldCongr h.symm).hom := by
  subst h; simp [fiberCongr]

/-- An invertible sheaf with a nowhere-vanishing global section is trivial in `LineBundleClass`. -/
lemma mk_eq_one_of_nonvanishingLocus_eq_top {X : Scheme.{u}} (L : InvertibleSheaf X)
    {s : Γ(L.obj, ⊤)} (hs : L.obj.nonvanishingLocus s = ⊤) :
    LineBundleClass.mk L = 1 := by
  have : IsIso (L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s)) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (L.obj.sectionsEquivTop.symm s) fun W ↦ by
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
      exact (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs.ge W.unop W.unop.leTop
  exact LineBundleClass.mk_eq_one_iff.mpr
    ⟨(asIso (L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s))).symm⟩

/-- A `K`-rational point `x : Spec K ⟶ X` factors through `X.fromSpecResidueField (x pt)` via an
isomorphism `Spec K ≅ Spec (X.residueField (x pt))`. -/
def isoSpecResidueFieldOfSection {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {x : Spec (.of K) ⟶ X}
    (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    Spec (.of K) ≅ Spec (X.residueField (x (IsLocalRing.closedPoint K))) :=
  Scheme.Spec.mapIso
    (TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection hx).toCommRingCatIso.op

@[simp]
lemma isoSpecResidueFieldOfSection_hom_comp {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] {x : Spec (.of K) ⟶ X}
    (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    (isoSpecResidueFieldOfSection hx).hom ≫
      X.fromSpecResidueField (x (IsLocalRing.closedPoint K)) = x := by
  have h1 : (TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection hx).toCommRingCatIso.hom =
      X.descResidueField (Scheme.stalkClosedPointTo x) := by
    ext z
    exact TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection_apply hx z
  change Spec.map
      (TauCeti.AlgebraicGeometry.residueFieldRingEquivOfSection hx).toCommRingCatIso.hom ≫
      X.fromSpecResidueField (x (IsLocalRing.closedPoint K)) = x
  rw [h1]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X x

/-- For a `K`-rational point `x : Spec K ⟶ X` and any `K`-scheme `Y`, the constant-slice morphism
`Y ⟶ X ×_K Y` (`y ↦ (x, y)`) identifies `Y` with the fibre of `pullback.fst` over `x(pt)`. -/
def isoFiberOfRationalSlice {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {x : Spec (.of K) ⟶ X} (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    Y ≅ (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiber
      (x (IsLocalRing.closedPoint K)) := by
  let pX := pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  let pY := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  let i_x : Y ⟶ pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) :=
    pullback.lift ((Y ↘ Spec (.of K)) ≫ x) (𝟙 Y) (by
      rw [Category.assoc, hx, Category.comp_id, Category.id_comp])
  have hpb1 : IsPullback i_x (Y ↘ Spec (.of K)) pX x := by
    have houter : IsPullback (i_x ≫ pY) (Y ↘ Spec (.of K)) (Y ↘ Spec (.of K))
        (x ≫ (X ↘ Spec (.of K))) := by
      rw [pullback.lift_snd, hx]
      exact IsPullback.of_horiz_isIso (CommSq.mk (by simp))
    exact IsPullback.of_right houter (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).flip
  let e_x := isoSpecResidueFieldOfSection hx
  have hpb2 : IsPullback i_x ((Y ↘ Spec (.of K)) ≫ e_x.hom) pX
      (X.fromSpecResidueField (x (IsLocalRing.closedPoint K))) := by
    refine hpb1.of_iso (Iso.refl _) (Iso.refl _) e_x (Iso.refl _) (by simp) (by simp) (by simp) ?_
    rw [Iso.refl_hom, Category.comp_id, isoSpecResidueFieldOfSection_hom_comp hx]
  exact hpb2.isoPullback

lemma isoFiberOfRationalSlice_hom_comp {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {x : Spec (.of K) ⟶ X} (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    (isoFiberOfRationalSlice (Y := Y) hx).hom ≫
      (pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiberι
        (x (IsLocalRing.closedPoint K)) =
      pullback.lift ((Y ↘ Spec (.of K)) ≫ x) (𝟙 Y) (by
        rw [Category.assoc, hx, Category.comp_id, Category.id_comp]) := by
  dsimp [isoFiberOfRationalSlice]
  exact IsPullback.isoPullback_hom_fst _

/-- Every point of `X ×_K Y` lying over a `K`-rational point `x : Spec K ⟶ X` is in the range of
the constant slice `Y ⟶ X ×_K Y`. -/
lemma exists_slice_apply_eq_of_fst_eq {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {x : Spec (.of K) ⟶ X} (hx : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    {w : ↥(pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))}
    (hw : pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)) w =
      x (IsLocalRing.closedPoint K)) :
    ∃ y : Y, pullback.lift ((Y ↘ Spec (.of K)) ≫ x) (𝟙 Y) (by
      rw [Category.assoc, hx, Category.comp_id, Category.id_comp]) y = w := by
  let pX := pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  let e := isoFiberOfRationalSlice (Y := Y) hx
  have hw_mem : w ∈ Set.range (pX.fiberι (x (IsLocalRing.closedPoint K))) := by
    rw [Scheme.Hom.range_fiberι]
    exact hw
  obtain ⟨z, rfl⟩ := hw_mem
  refine ⟨e.inv z, ?_⟩
  rw [← isoFiberOfRationalSlice_hom_comp (Y := Y) hx]
  change (e.inv ≫ e.hom ≫ pX.fiberι _) z = _
  rw [Iso.inv_hom_id_assoc]

end RationalSlices

/-! ### 3. Cohomological Openness and Normalized Grauert Gluing on `C ×_K S` -/

section CurveProdGrauert

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

/-- Pullback square identifying the restriction of `C ×_K S ⟶ S` to an affine open `V ⊆ S`
with the base change `C ×_K Spec Γ(S, V)`. -/
lemma isPullback_curveProd_affine {K : Type u} [Field K] {C S : Scheme.{u}}
    [Scheme.Over C (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
    (V : S.affineOpens) :
    let pC := pullback.fst (C ↘ Spec (.of K)) (S ↘ Spec (.of K))
    let pS := pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))
    let R := Γ(S, V.1)
    let _ : Algebra K R := ((S.baseRingToStructurePresheaf K).app (op V.1)).hom.toAlgebra
    IsPullback ((pS ⁻¹ᵁ V.1).ι ≫ pC) ((pS ∣_ V.1) ≫ V.2.isoSpec.hom)
      (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
  intro pC pS R _
  have hV_spec : V.2.fromSpec ≫ (S ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [V.2.fromSpec_comp_eq_SpecMap (S ↘ Spec (.of K)),
      ← Scheme.baseRingToStructurePresheaf_app_eq_appLE K S V.1]
    rfl
  have hpbV : IsPullback (pS ⁻¹ᵁ V.1).ι ((pS ∣_ V.1) ≫ V.2.isoSpec.hom) pS V.2.fromSpec := by
    rw [← V.2.isoSpec_inv_ι]
    exact (isPullback_morphismRestrict pS V.1).flip.of_iso (Iso.refl _) (Iso.refl _)
      V.2.isoSpec (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  simpa only [hV_spec] using hpbV.paste_horiz
    (IsPullback.of_hasPullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K)))

/-- For affine opens `U ≤ V` in `S`, the inclusion `pS⁻¹(U) ⟶ pS⁻¹(V)` is a pullback square
over `Spec Γ(S, U) ⟶ Spec Γ(S, V)`. -/
lemma isPullback_curveProd_affine_le {Y S : Scheme.{u}} (pS : Y ⟶ S)
    {U V : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ V) :
    let j : (pS ⁻¹ᵁ U : Scheme.{u}) ⟶ (pS ⁻¹ᵁ V : Scheme.{u}) :=
      IsOpenImmersion.lift (pS ⁻¹ᵁ V).ι (pS ⁻¹ᵁ U).ι (by
        rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
        exact pS.preimage_mono hUV)
    let _ : Algebra Γ(S, V) Γ(S, U) := (S.presheaf.map (homOfLE hUV).op).hom.toAlgebra
    IsPullback j ((pS ∣_ U) ≫ hU.isoSpec.hom) ((pS ∣_ V) ≫ hV.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S, U)))) := by
  intro j _
  have hpbU : IsPullback (pS ⁻¹ᵁ U).ι ((pS ∣_ U) ≫ hU.isoSpec.hom) pS hU.fromSpec := by
    rw [← hU.isoSpec_inv_ι]
    exact (isPullback_morphismRestrict pS U).flip.of_iso (Iso.refl _) (Iso.refl _)
      hU.isoSpec (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have hpbV : IsPullback (pS ⁻¹ᵁ V).ι ((pS ∣_ V) ≫ hV.isoSpec.hom) pS hV.fromSpec := by
    rw [← hV.isoSpec_inv_ι]
    exact (isPullback_morphismRestrict pS V).flip.of_iso (Iso.refl _) (Iso.refl _)
      hV.isoSpec (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have hmap : Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S, U))) ≫ hV.fromSpec =
      hU.fromSpec :=
    hV.map_fromSpec hU (homOfLE hUV).op
  have houter : IsPullback (j ≫ (pS ⁻¹ᵁ V).ι) ((pS ∣_ U) ≫ hU.isoSpec.hom) pS
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S, U))) ≫ hV.fromSpec) := by
    rw [IsOpenImmersion.lift_fac, hmap]
    exact hpbU
  have hcomm : j ≫ ((pS ∣_ V) ≫ hV.isoSpec.hom) =
      ((pS ∣_ U) ≫ hU.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S, U))) := by
    rw [← cancel_mono hV.fromSpec, Category.assoc, Category.assoc, Category.assoc, hmap,
      hV.isoSpec_hom_fromSpec, Category.assoc, hU.isoSpec_hom_fromSpec,
      morphismRestrict_ι, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc]
  exact houter.of_right hcomm hpbV

/-- Scoped `Over` instance viewing `pS⁻¹(V)` over `Spec Γ(S, V)` for an affine open `V ⊆ S`. -/
scoped instance preimageAffineOver {Y S : Scheme.{u}} (pS : Y ⟶ S)
    (V : S.affineOpens) :
    (pS ⁻¹ᵁ V.1 : Scheme.{u}).Over (Spec (.of Γ(S, V.1))) :=
  ⟨(pS ∣_ V.1) ≫ V.2.isoSpec.hom⟩

/-- Pullback square identifying the residue-field base change of `pS⁻¹(V) ⟶ Spec Γ(S, V)` at `q`
with the fibre `pS.fiber (V.2.fromSpec q)`. -/
private lemma isPullback_fiberIsoPullbackResidueField {Y S : Scheme.{u}} (pS : Y ⟶ S)
    (V : S.affineOpens) (q : PrimeSpectrum Γ(S, V.1)) :
    let mQ := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))
    IsPullback (pullback.fst ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1))) mQ ≫ (pS ⁻¹ᵁ V.1).ι)
      (pullback.snd ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1))) mQ ≫
        Spec.map ((fromSpecResidueFieldIso V q).trans
          (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q)).hom)
      pS (S.fromSpecResidueField (V.2.fromSpec q)) := by
  intro mQ
  let q' : Spec (.of Γ(S, V.1)) := q
  let e_spec : Spec (.of q.asIdeal.ResidueField) ≅ Spec (S.residueField (V.2.fromSpec q)) :=
    Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q').op ≪≫
      Scheme.Spec.mapIso (fromSpecResidueFieldIso V q).op
  have he_spec_hom : e_spec.hom =
      Spec.map ((fromSpecResidueFieldIso V q).trans
        (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q)).hom := by
    change Spec.map (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q').hom ≫
        Spec.map (fromSpecResidueFieldIso V q).hom = _
    rw [← Spec.map_comp]
    congr 1
  have hfac : e_spec.hom ≫ S.fromSpecResidueField (V.2.fromSpec q) = mQ ≫ V.2.fromSpec := by
    have h1 : (Scheme.Spec.mapIso (fromSpecResidueFieldIso V q).op).hom ≫
        S.fromSpecResidueField (V.2.fromSpec q) =
        (Spec Γ(S, V.1)).fromSpecResidueField q ≫ V.2.fromSpec := by
      change Spec.map (fromSpecResidueFieldIso V q).hom ≫ _ = _
      rw [fromSpecResidueFieldIso_hom]
      exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField V.2.fromSpec q'
    have h2 : (Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q').op).hom ≫
        (Spec Γ(S, V.1)).fromSpecResidueField q = mQ := by
      have hinv := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of Γ(S, V.1)) q'
      change Spec.map (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q').hom ≫
        (Spec (.of Γ(S, V.1))).fromSpecResidueField q' = _
      rw [← hinv, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    calc e_spec.hom ≫ S.fromSpecResidueField (V.2.fromSpec q)
        = (Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q').op).hom ≫
            ((Scheme.Spec.mapIso (fromSpecResidueFieldIso V q).op).hom ≫
              S.fromSpecResidueField (V.2.fromSpec q)) := Category.assoc _ _ _
      _ = (Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q').op).hom ≫
            ((Spec Γ(S, V.1)).fromSpecResidueField q ≫ V.2.fromSpec) := by rw [h1]
      _ = mQ ≫ V.2.fromSpec := by rw [← Category.assoc, h2]
  have hpbV : IsPullback (pS ⁻¹ᵁ V.1).ι ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
      pS V.2.fromSpec := by
    rw [← V.2.isoSpec_inv_ι]
    exact (isPullback_morphismRestrict pS V.1).flip.of_iso (Iso.refl _) (Iso.refl _)
      V.2.isoSpec (Iso.refl _) (by simp) (by simp; rfl) (by simp) (by simp)
  rw [← he_spec_hom]
  refine ((IsPullback.of_hasPullback ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
    mQ).paste_horiz hpbV).of_iso
    (Iso.refl _) (Iso.refl _) e_spec (Iso.refl _) (by simp) (by simp) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id, hfac]

/-- Fibre isomorphism identifying the residue-field base change of `pS⁻¹(V) ⟶ Spec Γ(S, V)` at
`q` with `pS.fiber (V.2.fromSpec q)`. -/
def fiberIsoPullbackResidueField {Y S : Scheme.{u}} (pS : Y ⟶ S) (V : S.affineOpens)
    (q : PrimeSpectrum Γ(S, V.1)) :
    pullback ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))) ≅
      pS.fiber (V.2.fromSpec q) :=
  (isPullback_fiberIsoPullbackResidueField pS V q).isoPullback

lemma fiberIsoPullbackResidueField_hom_fst {Y S : Scheme.{u}} (pS : Y ⟶ S) (V : S.affineOpens)
    (q : PrimeSpectrum Γ(S, V.1)) :
    (fiberIsoPullbackResidueField pS V q).hom ≫ pS.fiberι (V.2.fromSpec q) =
      pullback.fst ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))) ≫
        (pS ⁻¹ᵁ V.1).ι := by
  dsimp [fiberIsoPullbackResidueField]
  exact IsPullback.isoPullback_hom_fst _

lemma fiberIsoPullbackResidueField_hom_snd {Y S : Scheme.{u}} (pS : Y ⟶ S) (V : S.affineOpens)
    (q : PrimeSpectrum Γ(S, V.1)) :
    (fiberIsoPullbackResidueField pS V q).hom ≫ pS.fiberToSpecResidueField (V.2.fromSpec q) =
      pullback.snd ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))) ≫
        Spec.map ((fromSpecResidueFieldIso V q).trans
          (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q)).hom := by
  dsimp [fiberIsoPullbackResidueField]
  exact IsPullback.isoPullback_hom_snd _

/-- Dimension `hⁿ(Y_s, M_s)` over `κ(s)` of the `n`-th cohomology of `M` on the fibre of `pS`
over `s : S`. Wrapped as a `def` to avoid redundant kernel re-checking of `Cohomology`. -/
def fiberHDim {Y S : Scheme.{u}} (pS : Y ⟶ S) (M : Y.Modules) (n : ℕ) (s : S) : ℕ :=
  Module.finrank (S.residueField s)
    (Cohomology ((Scheme.Modules.pullback (pS.fiberι s)).obj M) n)

lemma fiberHDim_eq {Y S : Scheme.{u}} (pS : Y ⟶ S) (M : Y.Modules) (n : ℕ) (s : S) :
    fiberHDim pS M n s = Module.finrank (S.residueField s)
      (Cohomology ((Scheme.Modules.pullback (pS.fiberι s)).obj M) n) := by rfl

/-- Fibre cohomology `finrank` comparison over an abstract affine base `Spec R`. -/
private lemma fiberHDim_eq_overSpec_pullback {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    (M : Y.Modules) [M.IsQuasicoherent] {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (N : X.Modules)
    (q : PrimeSpectrum R) (s : S)
    (e_iso : S.residueField s ≅ CommRingCat.of q.asIdeal.ResidueField)
    (e_fib : pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≅ pS.fiber s)
    (hsnd : e_fib.hom ≫ pS.fiberToSpecResidueField s =
      pullback.snd (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≫
        Spec.map e_iso.hom)
    (hiso : (Scheme.Modules.pullback e_fib.hom).obj
      ((Scheme.Modules.pullback (pS.fiberι s)).obj M) ≅
      (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N)
    (n : ℕ) :
    fiberHDim pS M n s = Module.finrank q.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) n) := by
  let e_ring : S.residueField s ≃+* q.asIdeal.ResidueField := e_iso.commRingCatIsoToRingEquiv
  let _ : Algebra (S.residueField s) q.asIdeal.ResidueField := e_ring.toRingHom.toAlgebra
  have he_hom : CommRingCat.ofHom
      (algebraMap (S.residueField s) q.asIdeal.ResidueField) = e_iso.hom := by
    ext x; rfl
  have hspec_iso : IsIso (Spec.map (CommRingCat.ofHom
      (algebraMap (S.residueField s) q.asIdeal.ResidueField))) := by
    rw [he_hom]; infer_instance
  have hpb : IsPullback e_fib.hom
      (pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ↘
        Spec (.of q.asIdeal.ResidueField))
      (pS.fiberToSpecResidueField s)
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) q.asIdeal.ResidueField))) :=
    @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ _ hspec_iso
      ⟨hsnd.trans (congrArg (fun f ↦ pullback.snd _ _ ≫ Spec.map f) he_hom.symm)⟩
  have hprop_fib : IsProper (pS.fiberToSpecResidueField s) := by
    change IsProper (pullback.snd pS _)
    infer_instance
  have : CompactSpace (pS.fiber s) :=
    (quasiCompact_iff_compactSpace (pS.fiberToSpecResidueField s)).mp inferInstance
  have : Scheme.IsSeparated (pS.fiber s) := ⟨by
    have : IsSeparated ((pS.fiberToSpecResidueField s) ≫ terminal.from _) := inferInstance
    rwa [terminal.comp_from] at this⟩
  exact (finrank_cohomology_pullback_eq_of_isPullback hpb
    ((Scheme.Modules.pullback (pS.fiberι s)).obj M) n).symm.trans
    (Scheme.Modules.finrank_cohomology_congr q.asIdeal.ResidueField hiso n)

/-- Pullback module comparison isomorphism between `pS.fiber (V.2.fromSpec q)` and the
residue-field base change of `pS⁻¹(V) ⟶ Spec Γ(S, V)` at `q`. -/
private def fiberPullbackModuleIso {Y S : Scheme.{u}} (pS : Y ⟶ S) (V : S.affineOpens)
    (q : PrimeSpectrum Γ(S, V.1)) (M : Y.Modules) :
    (Scheme.Modules.pullback (fiberIsoPullbackResidueField pS V q).hom).obj
      ((Scheme.Modules.pullback (pS.fiberι (V.2.fromSpec q))).obj M) ≅
      (Scheme.Modules.pullback (pullback.fst
        ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))))).obj
        ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M) :=
  (Scheme.Modules.pullbackComp (fiberIsoPullbackResidueField pS V q).hom
      (pS.fiberι (V.2.fromSpec q))).app M ≪≫
    (Scheme.Modules.pullbackCongr (fiberIsoPullbackResidueField_hom_fst pS V q)).app M ≪≫
    ((Scheme.Modules.pullbackComp (pullback.fst
        ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))))
      (pS ⁻¹ᵁ V.1).ι).app M).symm

private lemma isOpen_fiberHDim_zero_lt_overSpec {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    (M : Y.Modules) [M.IsQuasicoherent] {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (N : X.Modules) [N.IsQuasicoherent]
    {U₁ U₂ : X.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hInter : IsAffineOpen (U₁ ⊓ U₂)) (hUV : U₁ ⊔ U₂ = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op U₁))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op U₂))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op (U₁ ⊓ U₂)))]
    [Module.Finite R (Cohomology N 0)] [Module.Finite R (Cohomology N 1)]
    (φ : PrimeSpectrum R → S)
    (hcmp : ∀ q : PrimeSpectrum R,
      ∃ (e_iso : S.residueField (φ q) ≅ CommRingCat.of q.asIdeal.ResidueField)
        (e_fib : pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≅
          pS.fiber (φ q)),
        (e_fib.hom ≫ pS.fiberToSpecResidueField (φ q) =
          pullback.snd (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≫
            Spec.map e_iso.hom) ∧
        Nonempty ((Scheme.Modules.pullback e_fib.hom).obj
          ((Scheme.Modules.pullback (pS.fiberι (φ q))).obj M) ≅
          (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N))
    (k : ℕ) :
    IsOpen {q : PrimeSpectrum R | fiberHDim pS M 0 (φ q) < k} := by
  have husc := upperSemicontinuous_finrank_cohomology_zero_fiber (R := R) N hU₁ hU₂ hInter hUV
  have hset : {q : PrimeSpectrum R | fiberHDim pS M 0 (φ q) < k} =
      (fun q : PrimeSpectrum R ↦ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) 0)) ⁻¹'
        Set.Iio k := by
    ext q
    obtain ⟨e_iso, e_fib, hsnd, ⟨hiso⟩⟩ := hcmp q
    exact iff_of_eq (congrArg (· < k)
      (fiberHDim_eq_overSpec_pullback pS M N q (φ q) e_iso e_fib hsnd hiso 0))
  exact hset ▸ husc.isOpen_preimage k

private lemma isLocallyConstant_fiberHDim_chi_overSpec {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    (M : Y.Modules) [M.IsQuasicoherent] {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (N : X.Modules) [N.IsQuasicoherent]
    {U₁ U₂ : X.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hInter : IsAffineOpen (U₁ ⊓ U₂)) (hUV : U₁ ⊔ U₂ = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op U₁))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op U₂))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op (U₁ ⊓ U₂)))]
    [Module.Finite R (Cohomology N 0)] [Module.Finite R (Cohomology N 1)]
    (φ : PrimeSpectrum R → S)
    (hcmp : ∀ q : PrimeSpectrum R,
      ∃ (e_iso : S.residueField (φ q) ≅ CommRingCat.of q.asIdeal.ResidueField)
        (e_fib : pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≅
          pS.fiber (φ q)),
        (e_fib.hom ≫ pS.fiberToSpecResidueField (φ q) =
          pullback.snd (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≫
            Spec.map e_iso.hom) ∧
        Nonempty ((Scheme.Modules.pullback e_fib.hom).obj
          ((Scheme.Modules.pullback (pS.fiberι (φ q))).obj M) ≅
          (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N)) :
    IsLocallyConstant (fun q : PrimeSpectrum R ↦
      (fiberHDim pS M 0 (φ q) : ℤ) - fiberHDim pS M 1 (φ q)) := by
  have hlc0 := isLocallyConstant_finrank_cohomology_zero_sub_one_fiber (R := R) N hU₁ hU₂ hInter hUV
  have hfun : (fun q : PrimeSpectrum R ↦
      (fiberHDim pS M 0 (φ q) : ℤ) - fiberHDim pS M 1 (φ q)) =
      (fun q : PrimeSpectrum R ↦
        (Module.finrank q.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) 0) : ℤ) -
        Module.finrank q.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) 1)) := by
    funext q
    obtain ⟨e_iso, e_fib, hsnd, ⟨hiso⟩⟩ := hcmp q
    exact congrArg₂ (fun a b : ℕ ↦ (a : ℤ) - b)
      (fiberHDim_eq_overSpec_pullback pS M N q (φ q) e_iso e_fib hsnd hiso 0)
      (fiberHDim_eq_overSpec_pullback pS M N q (φ q) e_iso e_fib hsnd hiso 1)
  exact hfun ▸ hlc0

private lemma isOpen_fiberHDim_one_lt_overSpec {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    (M : Y.Modules) [M.IsQuasicoherent] {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (N : X.Modules) [N.IsQuasicoherent]
    {U₁ U₂ : X.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hInter : IsAffineOpen (U₁ ⊓ U₂)) (hUV : U₁ ⊔ U₂ = ⊤)
    [Module.Finite R (Cohomology N 1)]
    (φ : PrimeSpectrum R → S)
    (hcmp : ∀ q : PrimeSpectrum R,
      ∃ (e_iso : S.residueField (φ q) ≅ CommRingCat.of q.asIdeal.ResidueField)
        (e_fib : pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≅
          pS.fiber (φ q)),
        (e_fib.hom ≫ pS.fiberToSpecResidueField (φ q) =
          pullback.snd (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≫
            Spec.map e_iso.hom) ∧
        Nonempty ((Scheme.Modules.pullback e_fib.hom).obj
          ((Scheme.Modules.pullback (pS.fiberι (φ q))).obj M) ≅
          (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N))
    (k : ℕ) :
    IsOpen {q : PrimeSpectrum R | fiberHDim pS M 1 (φ q) < k} := by
  have husc := upperSemicontinuous_finrank_cohomology_one_fiber (R := R) N hU₁ hU₂ hInter hUV
  have hset : {q : PrimeSpectrum R | fiberHDim pS M 1 (φ q) < k} =
      (fun q : PrimeSpectrum R ↦ Module.finrank q.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) 1)) ⁻¹'
        Set.Iio k := by
    ext q
    obtain ⟨e_iso, e_fib, hsnd, ⟨hiso⟩⟩ := hcmp q
    exact iff_of_eq (congrArg (· < k)
      (fiberHDim_eq_overSpec_pullback pS M N q (φ q) e_iso e_fib hsnd hiso 1))
  exact hset ▸ husc.isOpen_preimage k

private lemma exists_grauert_local_basis_overSpec {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    (M : Y.Modules) [M.IsQuasicoherent] {R : Type u} [CommRing R] [_root_.IsReduced R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (N : X.Modules)
    [N.IsQuasicoherent] {U₁ U₂ : X.Opens} (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (hInter : IsAffineOpen (U₁ ⊓ U₂)) (hUV : U₁ ⊔ U₂ = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op U₁))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op U₂))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj N).obj (op (U₁ ⊓ U₂)))]
    [Module.Finite R (Cohomology N 0)] [Module.Finite R (Cohomology N 1)]
    (φ : PrimeSpectrum R → S)
    (hcmp : ∀ q : PrimeSpectrum R,
      ∃ (e_iso : S.residueField (φ q) ≅ CommRingCat.of q.asIdeal.ResidueField)
        (e_fib : pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≅
          pS.fiber (φ q)),
        (e_fib.hom ≫ pS.fiberToSpecResidueField (φ q) =
          pullback.snd (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))) ≫
            Spec.map e_iso.hom) ∧
        Nonempty ((Scheme.Modules.pullback e_fib.hom).obj
          ((Scheme.Modules.pullback (pS.fiberι (φ q))).obj M) ≅
          (Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N))
    (hconst : ∀ q : PrimeSpectrum R, fiberHDim pS M 0 (φ q) = 1) (q₀ : PrimeSpectrum R) :
    ∃ (f : R) (s : Γ(N, ⊤)), f ∉ q₀.asIdeal ∧
      ∀ {R' : Type u} [CommRing R'] [Algebra R R'] (_ : IsUnit (algebraMap R R' f))
        {Z : Scheme.{u}} [Z.Over (Spec (.of R'))] {g : Z ⟶ X}
        (_ : IsPullback g (Z ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (fun r' : R' ↦ r' • g.pullbackSections N ⊤ s) := by
  have h1 : ∀ q : PrimeSpectrum R, Module.finrank q.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) 0) = 1 := by
    intro q
    obtain ⟨e_iso, e_fib, hsnd, ⟨hiso⟩⟩ := hcmp q
    exact (fiberHDim_eq_overSpec_pullback pS M N q (φ q) e_iso e_fib hsnd hiso 0).symm.trans
      (hconst q)
  have hlc : IsLocallyConstant (fun q : PrimeSpectrum R ↦ Module.finrank q.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj N) 0)) :=
    IsLocallyConstant.of_constant _ fun q₁ q₂ ↦ (h1 q₁).trans (h1 q₂).symm
  exact exists_grauert_local_basis_section (R := R) N hU₁ hU₂ hInter hUV hlc q₀ (h1 q₀)

/-- Local two-affine Grauert data over every affine open of `S`. -/
@[expose] def HasLocalTwoAffineGrauertData {Y S : Scheme.{u}} (pS : Y ⟶ S) (M : Y.Modules) :
    Prop :=
  ∀ V : S.affineOpens,
    ∃ (U₁ U₂ : (pS ⁻¹ᵁ V.1 : Scheme.{u}).Opens),
      IsAffineOpen U₁ ∧ IsAffineOpen U₂ ∧ IsAffineOpen (U₁ ⊓ U₂) ∧ U₁ ⊔ U₂ = ⊤ ∧
      Module.Flat Γ(S, V.1)
        (((sectionsBasePresheafFunctor Γ(S, V.1)).obj
          ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M)).obj (op U₁)) ∧
      Module.Flat Γ(S, V.1)
        (((sectionsBasePresheafFunctor Γ(S, V.1)).obj
          ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M)).obj (op U₂)) ∧
      Module.Flat Γ(S, V.1)
        (((sectionsBasePresheafFunctor Γ(S, V.1)).obj
          ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M)).obj (op (U₁ ⊓ U₂))) ∧
      Module.Finite Γ(S, V.1) (Cohomology ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M) 0) ∧
      Module.Finite Γ(S, V.1) (Cohomology ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M) 1)

private lemma exists_affineOpen_mem {S : Scheme.{u}} (s : S) :
    ∃ Va : S.affineOpens, s ∈ Va.1 := by
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Opens.mem_top s) isOpen_univ
  exact ⟨⟨V, hVaff⟩, hsV⟩

private lemma mem_nhds_of_open_overSpec {S : Scheme.{u}} (Va : S.affineOpens) {s : S}
    (hsV : s ∈ Va.1) {P : S → Prop} {W : Set (PrimeSpectrum Γ(S, Va.1))} (hWopen : IsOpen W)
    (hsW : Va.2.isoSpec.hom ⟨s, hsV⟩ ∈ W) (hWP : ∀ q ∈ W, P (Va.2.fromSpec q)) :
    {t : S | P t} ∈ nhds s := by
  let W_S : S.Opens := Va.1.ι ''ᵁ (Va.2.isoSpec.hom ⁻¹ᵁ ⟨W, hWopen⟩)
  refine Filter.mem_of_superset (W_S.isOpen.mem_nhds ⟨⟨s, hsV⟩, hsW, rfl⟩) ?_
  rintro t ⟨⟨t', ht'V⟩, ht'W, rfl⟩
  have hqt : Va.2.fromSpec (Va.2.isoSpec.hom ⟨t', ht'V⟩) = Va.1.ι ⟨t', ht'V⟩ := by
    change (Va.2.isoSpec.hom ≫ Va.2.fromSpec) ⟨t', ht'V⟩ = _
    rw [Va.2.isoSpec_hom_fromSpec]
  exact hqt ▸ hWP _ ht'W

private lemma fromSpec_isoSpec_hom_apply {S : Scheme.{u}} (Va : S.affineOpens) {s : S}
    (hsV : s ∈ Va.1) : Va.2.fromSpec (Va.2.isoSpec.hom ⟨s, hsV⟩) = s := by
  change (Va.2.isoSpec.hom ≫ Va.2.fromSpec) ⟨s, hsV⟩ = s
  rw [Va.2.isoSpec_hom_fromSpec]; rfl

/-- For a proper morphism `pS : Y ⟶ S` with local two-affine Grauert data for `M`, the locus
`{s : S | h⁰(M_s) < k}` is open in `S`. -/
lemma isOpen_h0_lt_of_twoAffineGrauert {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    [IsLocallyNoetherian S] (M : Y.Modules) [M.IsQuasicoherent]
    (hG : HasLocalTwoAffineGrauertData pS M) (k : ℕ) :
    IsOpen {s : S | fiberHDim pS M 0 s < k} := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨Va, hsV⟩ := exists_affineOpen_mem s
  have : IsNoetherianRing Γ(S, Va.1) := IsLocallyNoetherian.component_noetherian Va
  obtain ⟨U₁, U₂, hU₁, hU₂, hInter, hUV, _, _, _, _, _⟩ := hG Va
  have hopenR : IsOpen {q : PrimeSpectrum Γ(S, Va.1) |
      fiberHDim pS M 0 (Va.2.fromSpec q) < k} :=
    isOpen_fiberHDim_zero_lt_overSpec pS M ((Scheme.Modules.pullback (pS ⁻¹ᵁ Va.1).ι).obj M)
      hU₁ hU₂ hInter hUV Va.2.fromSpec
      (fun q ↦ ⟨(fromSpecResidueFieldIso Va q).trans
          (Scheme.Spec.residueFieldIso (.of Γ(S, Va.1)) q),
        fiberIsoPullbackResidueField pS Va q,
        fiberIsoPullbackResidueField_hom_snd pS Va q,
        ⟨fiberPullbackModuleIso pS Va q M⟩⟩) k
  exact mem_nhds_of_open_overSpec Va hsV hopenR
    (by change fiberHDim pS M 0 _ < k; rwa [fromSpec_isoSpec_hom_apply Va hsV]) (fun _ hq ↦ hq)

private lemma isConst_chi_of_twoAffineGrauert {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    [IsIntegral S] [IsLocallyNoetherian S] (M : Y.Modules) [M.IsQuasicoherent]
    (hG : HasLocalTwoAffineGrauertData pS M) :
    ∀ s₁ s₂ : S,
      ((fiberHDim pS M 0 s₁ : ℤ) - fiberHDim pS M 1 s₁) =
        ((fiberHDim pS M 0 s₂ : ℤ) - fiberHDim pS M 1 s₂) := by
  let χ : S → ℤ := fun s ↦ (fiberHDim pS M 0 s : ℤ) - fiberHDim pS M 1 s
  have hχ_lc : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    obtain ⟨Va, hsV⟩ := exists_affineOpen_mem s
    have : IsNoetherianRing Γ(S, Va.1) := IsLocallyNoetherian.component_noetherian Va
    obtain ⟨U₁, U₂, hU₁, hU₂, hInter, hUV, _, _, _, _, _⟩ := hG Va
    have hlcR : IsLocallyConstant (fun q : PrimeSpectrum Γ(S, Va.1) ↦ χ (Va.2.fromSpec q)) :=
      isLocallyConstant_fiberHDim_chi_overSpec pS M
        ((Scheme.Modules.pullback (pS ⁻¹ᵁ Va.1).ι).obj M) hU₁ hU₂ hInter hUV Va.2.fromSpec
        (fun q ↦ ⟨(fromSpecResidueFieldIso Va q).trans
          (Scheme.Spec.residueFieldIso (.of Γ(S, Va.1)) q),
          fiberIsoPullbackResidueField pS Va q,
          fiberIsoPullbackResidueField_hom_snd pS Va q,
          ⟨fiberPullbackModuleIso pS Va q M⟩⟩)
    obtain ⟨W, hWsub, hWopen, hq₀W⟩ := mem_nhds_iff.mp
      (((IsLocallyConstant.iff_eventually_eq _).mp hlcR) (Va.2.isoSpec.hom ⟨s, hsV⟩))
    exact mem_nhds_of_open_overSpec Va hsV hWopen hq₀W
      (fun q hq ↦ (hWsub hq).trans (congrArg χ (fromSpec_isoSpec_hom_apply Va hsV)))
  exact fun s₁ s₂ ↦ hχ_lc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

/-- For a proper morphism `pS : Y ⟶ S` with local two-affine Grauert data for `M`, the locus
`{s : S | h¹(M_s) = 0}` is open in `S`. -/
lemma isOpen_h1_zero_of_twoAffineGrauert {Y S : Scheme.{u}} (pS : Y ⟶ S) [IsProper pS]
    [IsLocallyNoetherian S] (M : Y.Modules) [M.IsQuasicoherent]
    (hG : HasLocalTwoAffineGrauertData pS M) :
    IsOpen {s : S | fiberHDim pS M 1 s = 0} := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨Va, hsV⟩ := exists_affineOpen_mem s
  have : IsNoetherianRing Γ(S, Va.1) := IsLocallyNoetherian.component_noetherian Va
  obtain ⟨U₁, U₂, hU₁, hU₂, hInter, hUV, _, _, _, _, _⟩ := hG Va
  have hopenR : IsOpen {q : PrimeSpectrum Γ(S, Va.1) |
      fiberHDim pS M 1 (Va.2.fromSpec q) < 1} :=
    isOpen_fiberHDim_one_lt_overSpec pS M ((Scheme.Modules.pullback (pS ⁻¹ᵁ Va.1).ι).obj M)
      hU₁ hU₂ hInter hUV Va.2.fromSpec
      (fun q ↦ ⟨(fromSpecResidueFieldIso Va q).trans
          (Scheme.Spec.residueFieldIso (.of Γ(S, Va.1)) q),
        fiberIsoPullbackResidueField pS Va q,
        fiberIsoPullbackResidueField_hom_snd pS Va q,
        ⟨fiberPullbackModuleIso pS Va q M⟩⟩) 1
  exact mem_nhds_of_open_overSpec Va hsV hopenR
    (by
      change fiberHDim pS M 1 _ < 1
      rw [fromSpec_isoSpec_hom_apply Va hsV, hs]
      exact Nat.zero_lt_one)
    (fun _ hq ↦ Nat.lt_one_iff.mp hq)

private lemma hasLocalTwoAffineGrauertData_curve_prod {K : Type u} [Field K] {C S : Scheme.{u}}
    [Scheme.Over C (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    [IsLocallyNoetherian S]
    (M : InvertibleSheaf (pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K)))) :
    HasLocalTwoAffineGrauertData (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj := by
  intro V
  have : IsNoetherianRing Γ(S, V.1) := IsLocallyNoetherian.component_noetherian V
  let _ : Algebra K Γ(S, V.1) := ((S.baseRingToStructurePresheaf K).app (op V.1)).hom.toAlgebra
  exact exists_two_affine_grauert_data_curve_prod_spec C
    (isPullback_curveProd_affine (K := K) (C := C) (S := S) V) _

/-- On `C ×_K S` over an integral Noetherian `K`-scheme `S`, the fibrewise Euler characteristic
`h⁰(M_s) - h¹(M_s)` of an invertible sheaf `M` is constant, and `{s | h¹(M_s) = 0}` is open. -/
lemma isConst_chi_and_isOpen_h1_zero_curve_prod {K : Type u} [Field K] {C S : Scheme.{u}}
    [Scheme.Over C (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    [IsIntegral S] [AlgebraicGeometry.IsNoetherian S]
    (M : InvertibleSheaf (pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K)))) :
    (∀ s₁ s₂ : S,
      ((fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj 0 s₁ : ℤ) -
        fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj 1 s₁) =
      ((fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj 0 s₂ : ℤ) -
        fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj 1 s₂)) ∧
    IsOpen {s : S |
      fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj 1 s = 0} :=
  ⟨isConst_chi_of_twoAffineGrauert _ M.obj (hasLocalTwoAffineGrauertData_curve_prod M),
    isOpen_h1_zero_of_twoAffineGrauert _ M.obj (hasLocalTwoAffineGrauertData_curve_prod M)⟩

private lemma bijective_pullbackSections_of_iso {X Y : Scheme.{u}} (e : Y ≅ X) (F : X.Modules) :
    Function.Bijective (e.hom.pullbackSections F ⊤) := by
  have htop : e.hom ''ᵁ (e.hom ⁻¹ᵁ (⊤ : X.Opens)) = ⊤ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.inv x, trivial, ?_⟩⟩
    change (e.inv ≫ e.hom) x = x
    rw [Iso.inv_hom_id]; rfl
  have h1 : IsIso (((Scheme.Modules.restrictAdjunction e.hom).unit.app F).app ⊤) := by
    have heq : homOfLE (e.hom.image_preimage_le ⊤) = eqToHom htop := Subsingleton.elim _ _
    rw [Scheme.Modules.restrictAdjunction_unit_app_app, heq]
    exact Functor.map_isIso F.presheaf (eqToHom htop).op
  have hu := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction e.hom) (Scheme.Modules.pullbackPushforwardAdjunction e.hom) F
  have hfun : (e.hom.pullbackSections F ⊤ : Γ(F, ⊤) → _) =
      ((Scheme.Modules.restrictFunctorIsoPullback e.hom).hom.app F).app (e.hom ⁻¹ᵁ ⊤) ∘
        ((Scheme.Modules.restrictAdjunction e.hom).unit.app F).app ⊤ := by
    ext s
    rw [Scheme.Hom.pullbackSections_apply, ← hu]
    rfl
  rw [hfun]
  exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)

private lemma bijective_pullbackSectionsLE_top_of_iso {X Y : Scheme.{u}} (e : Y ≅ X)
    (F : X.Modules) :
    Function.Bijective (e.hom.pullbackSectionsLE F ⊤ ⊤ (Scheme.Hom.preimage_top e.hom).ge) := by
  have h1 := bijective_pullbackSections_of_iso e F
  have h2 : Function.Bijective (((Scheme.Modules.pullback e.hom).obj F).presheaf.map
      (homOfLE (Scheme.Hom.preimage_top e.hom).ge).op) := by
    have heq : homOfLE (Scheme.Hom.preimage_top e.hom).ge =
        eqToHom (Scheme.Hom.preimage_top e.hom).symm := Subsingleton.elim _ _
    rw [heq]
    exact ConcreteCategory.bijective_of_isIso _
  have hcomp : (e.hom.pullbackSectionsLE F ⊤ ⊤ (Scheme.Hom.preimage_top e.hom).ge :
      Γ(F, ⊤) → _) =
      (((Scheme.Modules.pullback e.hom).obj F).presheaf.map
        (homOfLE (Scheme.Hom.preimage_top e.hom).ge).op) ∘
        (e.hom.pullbackSections F ⊤) := by
    ext s; exact Scheme.Hom.pullbackSectionsLE_apply e.hom F ⊤ ⊤ _ s
  rw [hcomp]
  exact h2.comp h1

private lemma pullbackSections_comp_congr_eq {Z X₁ X₂ Y : Scheme.{u}}
    (f₁ : Z ⟶ X₁) (g₁ : X₁ ⟶ Y) (f₂ : Z ⟶ X₂) (g₂ : X₂ ⟶ Y)
    (hfg : f₁ ≫ g₁ = f₂ ≫ g₂) (U : Y.Opens)
    (hle₁ : (⊤ : X₁.Opens) ≤ g₁ ⁻¹ᵁ U) (hle₂ : (⊤ : X₂.Opens) ≤ g₂ ⁻¹ᵁ U)
    (M : Y.Modules) (sec : Γ(M, U)) :
    (((Scheme.Modules.pullbackComp f₁ g₁).app M ≪≫
        (Scheme.Modules.pullbackCongr hfg).app M ≪≫
        ((Scheme.Modules.pullbackComp f₂ g₂).app M).symm).hom.app ⊤)
      (f₁.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top f₁).ge
        (g₁.pullbackSectionsLE M U ⊤ hle₁ sec)) =
      f₂.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top f₂).ge
        (g₂.pullbackSectionsLE M U ⊤ hle₂ sec) := by
  have hle_c₁ : (⊤ : Z.Opens) ≤ (f₁ ≫ g₁) ⁻¹ᵁ U := fun z _ ↦
    hle₁ (show f₁ z ∈ (⊤ : X₁.Opens) from trivial)
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Iso.app_hom, Iso.app_hom, Iso.app_inv,
    Scheme.Hom.pullbackSectionsLE_comp_hom g₁ M U f₁ ⊤ hle₁ (Scheme.Hom.preimage_top f₁).ge sec,
    Scheme.Hom.pullbackSectionsLE_congr (f₁ ≫ g₁) M U ⊤ hle_c₁ hfg sec,
    Scheme.Hom.pullbackSectionsLE_comp g₂ M U f₂ ⊤ hle₂ (Scheme.Hom.preimage_top f₂).ge sec]

private lemma pullback_smul_congr_eq {k₁ k₂ : Type u} [CommRing k₁] [CommRing k₂]
    (e_ring : k₁ ≃+* k₂) {X₁ Z : Scheme.{u}} [X₁.Over (Spec (.of k₁))] [Z.Over (Spec (.of k₂))]
    (e_fib : Z ≅ X₁)
    (hsnd : e_fib.hom ≫ (X₁ ↘ Spec (.of k₁)) =
      (Z ↘ Spec (.of k₂)) ≫ Spec.map (CommRingCat.ofHom e_ring.toRingHom))
    {M₁ : X₁.Modules} {M₂ : Z.Modules}
    (iso_fib : (Scheme.Modules.pullback e_fib.hom).obj M₁ ≅ M₂)
    {x₁ : Γ(M₁, ⊤)} {x₂ : Γ(M₂, ⊤)}
    (hsec : iso_fib.hom.app ⊤
      (e_fib.hom.pullbackSectionsLE M₁ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge x₁) = x₂)
    (r : k₁) :
    iso_fib.hom.app ⊤
      (e_fib.hom.pullbackSectionsLE M₁ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge (r • x₁)) =
      e_ring r • x₂ := by
  rw [← hsec]
  change iso_fib.hom.app ⊤
      (e_fib.hom.pullbackSectionsLE M₁ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge
        (((X₁.baseRingToStructurePresheaf k₁).app (op ⊤) r) • x₁)) =
      ((Z.baseRingToStructurePresheaf k₂).app (op ⊤) (e_ring r)) •
        iso_fib.hom.app ⊤
          (e_fib.hom.pullbackSectionsLE M₁ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge x₁)
  rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app_top,
    CommRingCat.ofHom_apply, CommRingCat.ofHom_apply,
    LinearMap.map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  congr 1
  have hle_eq : e_fib.hom.appLE ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge = e_fib.hom.appTop := by
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
    rfl
  rw [hle_eq, Scheme.Modules.baseRingToGlobalSections_apply,
    Scheme.Modules.baseRingToGlobalSections_apply]
  have hΓ : CommRingCat.ofHom e_ring.toRingHom ≫ (Scheme.ΓSpecIso (.of k₂)).inv ≫
      (Z ↘ Spec (.of k₂)).appTop =
      (Scheme.ΓSpecIso (.of k₁)).inv ≫ (X₁ ↘ Spec (.of k₁)).appTop ≫ e_fib.hom.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, ← hsnd,
      Scheme.Hom.comp_appTop]
  have hΓr := ConcreteCategory.congr_hom hΓ.symm r
  simp only [ConcreteCategory.comp_apply] at hΓr
  exact hΓr

private lemma grauert_fiber_bijective_of_iso {k₁ k₂ : Type u} [CommRing k₁] [CommRing k₂]
    (e_ring : k₁ ≃+* k₂) {Y X₁ X₂ Z : Scheme.{u}}
    [X₁.Over (Spec (.of k₁))] [Z.Over (Spec (.of k₂))]
    (e_fib : Z ≅ X₁) (g₁ : X₁ ⟶ Y) (p₂ : Z ⟶ X₂) (g₂ : X₂ ⟶ Y)
    (hcomp : e_fib.hom ≫ g₁ = p₂ ≫ g₂)
    (hsnd : e_fib.hom ≫ (X₁ ↘ Spec (.of k₁)) =
      (Z ↘ Spec (.of k₂)) ≫ Spec.map (CommRingCat.ofHom e_ring.toRingHom))
    {U : Y.Opens} (hle₁ : (⊤ : X₁.Opens) ≤ g₁ ⁻¹ᵁ U) (hle₂ : (⊤ : X₂.Opens) ≤ g₂ ⁻¹ᵁ U)
    (M : Y.Modules) (sec : Γ(M, U))
    {s₂ : Γ((Scheme.Modules.pullback g₂).obj M, ⊤)}
    (hs₂ : g₂.pullbackSectionsLE M U ⊤ hle₂ sec = s₂)
    (hbij₂ : Function.Bijective (fun r' : k₂ ↦ r' • p₂.pullbackSections _ ⊤ s₂)) :
    Function.Bijective (fun r : k₁ ↦ r • g₁.pullbackSectionsLE M U ⊤ hle₁ sec) := by
  let iso_fib : (Scheme.Modules.pullback e_fib.hom).obj ((Scheme.Modules.pullback g₁).obj M) ≅
      (Scheme.Modules.pullback p₂).obj ((Scheme.Modules.pullback g₂).obj M) :=
    (Scheme.Modules.pullbackComp e_fib.hom g₁).app M ≪≫
      (Scheme.Modules.pullbackCongr hcomp).app M ≪≫
      ((Scheme.Modules.pullbackComp p₂ g₂).app M).symm
  have hbij_pull : Function.Bijective (fun x : Γ((Scheme.Modules.pullback g₁).obj M, ⊤) ↦
      iso_fib.hom.app ⊤
        (e_fib.hom.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge x)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).comp
      (bijective_pullbackSectionsLE_top_of_iso e_fib _)
  have hsec_fib : iso_fib.hom.app ⊤
      (e_fib.hom.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge
        (g₁.pullbackSectionsLE M U ⊤ hle₁ sec)) =
      p₂.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top p₂).ge s₂ := by
    rw [← hs₂]
    exact pullbackSections_comp_congr_eq e_fib.hom g₁ p₂ g₂ hcomp U hle₁ hle₂ M sec
  have hbij₂_le : Function.Bijective
      (fun r' : k₂ ↦ r' • p₂.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top p₂).ge s₂) := by
    have hself : p₂.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top p₂).ge s₂ =
        p₂.pullbackSections _ ⊤ s₂ :=
      Scheme.Hom.pullbackSectionsLE_self p₂ _ ⊤ s₂
    have heq : (fun r' : k₂ ↦
          r' • p₂.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top p₂).ge s₂) =
        (fun r' : k₂ ↦ r' • p₂.pullbackSections _ ⊤ s₂) := by
      funext r'; rw [hself]; rfl
    exact heq ▸ hbij₂
  have hcomm_bij :
      (fun x ↦ iso_fib.hom.app ⊤
        (e_fib.hom.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top e_fib.hom).ge x)) ∘
        (fun r : k₁ ↦ r • g₁.pullbackSectionsLE M U ⊤ hle₁ sec) =
      (fun r' : k₂ ↦
        r' • p₂.pullbackSectionsLE _ ⊤ ⊤ (Scheme.Hom.preimage_top p₂).ge s₂) ∘ e_ring := by
    funext r
    exact pullback_smul_congr_eq e_ring e_fib hsnd iso_fib hsec_fib r
  exact (Function.Bijective.of_comp_iff' hbij_pull _).mp
    (hcomm_bij ▸ hbij₂_le.comp e_ring.bijective)

private lemma grauert_local_basis_affine_bijective {Y S : Scheme.{u}} (pS : Y ⟶ S)
    (M : Y.Modules) (V : S.affineOpens) (f : Γ(S, V.1))
    (sV : Γ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M, ⊤))
    (sec : Γ(M, pS ⁻¹ᵁ V.1))
    (hle_V : (⊤ : (pS ⁻¹ᵁ V.1 : Scheme.{u}).Opens) ≤ (pS ⁻¹ᵁ V.1).ι ⁻¹ᵁ (pS ⁻¹ᵁ V.1))
    (hsec : (pS ⁻¹ᵁ V.1).ι.pullbackSectionsLE M (pS ⁻¹ᵁ V.1) ⊤ hle_V sec = sV)
    (hbasis : ∀ {R' : Type u} [CommRing R'] [Algebra Γ(S, V.1) R'],
      IsUnit (algebraMap Γ(S, V.1) R' f) →
      ∀ {Z : Scheme.{u}} [Z.Over (Spec (.of R'))] {g : Z ⟶ (pS ⁻¹ᵁ V.1 : Scheme.{u})},
        IsPullback g (Z ↘ Spec (.of R')) ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) R'))) →
        Function.Bijective (fun r' : R' ↦ r' • g.pullbackSections _ ⊤ sV))
    (U : S.Opens) (hUaff : IsAffineOpen U) (hUf : U ≤ S.basicOpen f) :
    Function.Bijective (fun r : Γ(S, U) ↦
      (pS.app U r) • M.presheaf.map
        (homOfLE (pS.preimage_mono (hUf.trans (S.basicOpen_le f)))).op sec) := by
  have hUV_le : U ≤ V.1 := hUf.trans (S.basicOpen_le f)
  let _ : Algebra Γ(S, V.1) Γ(S, U) := (S.presheaf.map (homOfLE hUV_le).op).hom.toAlgebra
  have hunit_f : IsUnit (algebraMap Γ(S, V.1) Γ(S, U) f) := by
    have hu : IsUnit (S.presheaf.map (homOfLE (S.basicOpen_le f)).op f) :=
      S.toRingedSpace.isUnit_res_basicOpen f
    have h2 := hu.map (S.presheaf.map (homOfLE hUf).op).hom
    have hcomp : S.presheaf.map (homOfLE (S.basicOpen_le f)).op ≫
        S.presheaf.map (homOfLE hUf).op = S.presheaf.map (homOfLE hUV_le).op := by
      rw [← Functor.map_comp]; rfl
    change IsUnit ((S.presheaf.map (homOfLE hUV_le).op).hom f)
    rw [← hcomp]
    exact h2
  let pU : (pS ⁻¹ᵁ U : Scheme.{u}) ⟶ Spec (.of Γ(S, U)) := (pS ∣_ U) ≫ hUaff.isoSpec.hom
  let _ : (pS ⁻¹ᵁ U : Scheme.{u}).Over (Spec (.of Γ(S, U))) := ⟨pU⟩
  have hsub_rng : Set.range (pS ⁻¹ᵁ U).ι ⊆ Set.range (pS ⁻¹ᵁ V.1).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    intro x hx
    exact pS.preimage_mono hUV_le hx
  let j : (pS ⁻¹ᵁ U : Scheme.{u}) ⟶ (pS ⁻¹ᵁ V.1 : Scheme.{u}) :=
    IsOpenImmersion.lift (pS ⁻¹ᵁ V.1).ι (pS ⁻¹ᵁ U).ι hsub_rng
  have hpbU : IsPullback j ((pS ⁻¹ᵁ U : Scheme.{u}) ↘ Spec (.of Γ(S, U)))
      ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) Γ(S, U)))) :=
    isPullback_curveProd_affine_le pS hUaff V.2 hUV_le
  have hle_j : (⊤ : (pS ⁻¹ᵁ U : Scheme.{u}).Opens) ≤ j ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  have hle_U : (⊤ : (pS ⁻¹ᵁ U : Scheme.{u}).Opens) ≤ (pS ⁻¹ᵁ U).ι ⁻¹ᵁ (pS ⁻¹ᵁ U) :=
    fun x _ ↦ x.2
  let sU : Γ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M),
      ⊤) := j.pullbackSectionsLE _ ⊤ ⊤ hle_j sV
  have hbij_j : Function.Bijective (fun r' : Γ(S, U) ↦ r' • sU) := by
    have h0 := hbasis (R' := Γ(S, U)) hunit_f (Z := (pS ⁻¹ᵁ U : Scheme.{u})) (g := j) hpbU
    have hsU_eq : sU = j.pullbackSections _ ⊤ sV := by
      dsimp only [sU]
      exact Scheme.Hom.pullbackSectionsLE_self j _ ⊤ sV
    have heq : (fun r' : Γ(S, U) ↦ r' • sU) =
        (fun r' : Γ(S, U) ↦ r' • j.pullbackSections _ ⊤ sV) := by
      funext r'
      rw [hsU_eq]
      rfl
    exact heq ▸ h0
  let e_U : Γ(M, pS ⁻¹ᵁ U) → Γ((Scheme.Modules.pullback (pS ⁻¹ᵁ U).ι).obj M, ⊤) :=
    (pS ⁻¹ᵁ U).ι.pullbackSectionsLE M (pS ⁻¹ᵁ U) ⊤ hle_U
  have he_U_bij : Function.Bijective e_U :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι M (pS ⁻¹ᵁ U) ⊤ rfl
  let iso_j : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M) ≅
      (Scheme.Modules.pullback (pS ⁻¹ᵁ U).ι).obj M :=
    (Scheme.Modules.pullbackComp j (pS ⁻¹ᵁ V.1).ι).app M ≪≫
      (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac _ _ _)).app M
  have hiso_bij : Function.Bijective (iso_j.hom.app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hcomp_eq : (iso_j.hom.app ⊤) ∘ (fun r' : Γ(S, U) ↦ r' • sU) =
      e_U ∘ (fun r : Γ(S, U) ↦ (pS.app U r) • M.presheaf.map
        (homOfLE (pS.preimage_mono hUV_le)).op sec) := by
    funext r
    simp only [Function.comp_apply]
    have hsec_eq : iso_j.hom.app ⊤ sU =
        e_U (M.presheaf.map (homOfLE (pS.preimage_mono hUV_le)).op sec) := by
      dsimp only [sU, iso_j, e_U]
      rw [← hsec, Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Iso.app_hom, Iso.app_hom,
        Scheme.Hom.pullbackSectionsLE_comp_hom (pS ⁻¹ᵁ V.1).ι M (pS ⁻¹ᵁ V.1) j ⊤
          hle_V hle_j sec,
        Scheme.Hom.pullbackSectionsLE_congr (j ≫ (pS ⁻¹ᵁ V.1).ι) M (pS ⁻¹ᵁ V.1) ⊤ _
          (IsOpenImmersion.lift_fac _ _ _) sec,
        ← Scheme.Hom.pullbackSectionsLE_map (pS ⁻¹ᵁ U).ι M (pS ⁻¹ᵁ V.1) ⊤ _
          (homOfLE (pS.preimage_mono hUV_le)) hle_U sec]
    have hsmul_base : iso_j.hom.app ⊤ (r • sU) =
        ((pS ⁻¹ᵁ U).ι.appLE (pS ⁻¹ᵁ U) ⊤ hle_U).hom (pS.app U r) •
          iso_j.hom.app ⊤ sU := by
      have hact : r • sU =
          Scheme.Modules.baseRingToGlobalSections Γ(S, U) (pS ⁻¹ᵁ U : Scheme.{u}) r • sU := by
        change ((pS ⁻¹ᵁ U : Scheme.{u}).baseRingToStructurePresheaf Γ(S, U)).app (op ⊤) r • sU = _
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        rfl
      rw [hact, Scheme.Modules.Hom.app_smul]
      congr 1
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      have hring : (Scheme.ΓSpecIso Γ(S, U)).inv ≫ ((pS ∣_ U) ≫ hUaff.isoSpec.hom).appTop =
          pS.app U ≫ (pS ⁻¹ᵁ U).ι.appLE (pS ⁻¹ᵁ U) ⊤ hle_U := by
        let Z : Scheme.{u} := (pS ⁻¹ᵁ U : Scheme.{u})
        let g : Z ⟶ Spec Γ(S, U) := (pS ∣_ U) ≫ hUaff.isoSpec.hom
        let φ₂ : Γ(S, U) ⟶ Γ(Z, ⊤) := pS.app U ≫ (pS ⁻¹ᵁ U).ι.appLE (pS ⁻¹ᵁ U) ⊤ hle_U
        have hspec : Z.toSpecΓ ≫ Spec.map φ₂ = g := by
          have : IsIso (⊤ : Z.Opens).ι := inferInstanceAs (IsIso Z.topIso.hom)
          rw [← cancel_epi (⊤ : Z.Opens).ι]
          have hres : (pS ⁻¹ᵁ U).ι.resLE (pS ⁻¹ᵁ U) ⊤ hle_U = (⊤ : Z.Opens).ι := by
            rw [← cancel_mono (pS ⁻¹ᵁ U).ι, Scheme.Hom.resLE_comp_ι]
          calc (⊤ : Z.Opens).ι ≫ Z.toSpecΓ ≫ Spec.map φ₂
              = ((⊤ : Z.Opens).toSpecΓ ≫
                  Spec.map ((pS ⁻¹ᵁ U).ι.appLE (pS ⁻¹ᵁ U) ⊤ hle_U)) ≫
                  Spec.map (pS.app U) := by
                simp only [φ₂, Spec.map_comp, Scheme.Opens.toSpecΓ_top, Category.assoc]
            _ = (⊤ : Z.Opens).ι ≫ (pS ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (pS.app U) := by
                rw [Scheme.Opens.toSpecΓ_SpecMap_appLE, hres, Category.assoc]
            _ = (⊤ : Z.Opens).ι ≫ g := by
                rw [Scheme.Opens.toSpecΓ_naturality, ← IsAffineOpen.isoSpec_hom hUaff]
        have hφ₂ : ΓSpec.adjunction.homEquiv Z (op Γ(S, U)) φ₂.op = g :=
          (ΓSpec.adjunction.homEquiv_unit (X := Z) (Y := op Γ(S, U)) (f := φ₂.op)).trans hspec
        calc (Scheme.ΓSpecIso Γ(S, U)).inv ≫ g.appTop
            = (Scheme.ΓSpecIso Γ(S, U)).inv ≫
                (ΓSpec.adjunction.homEquiv Z (op Γ(S, U)) φ₂.op).appTop := by rw [hφ₂]
          _ = φ₂ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ₂
      exact ConcreteCategory.congr_hom hring r
    rw [hsmul_base, hsec_eq]
    exact (LinearMap.map_smulₛₗ _ (pS.app U r) _).symm
  exact (Function.Bijective.of_comp_iff' he_U_bij _).mp (hcomp_eq ▸ hiso_bij.comp hbij_j)

private lemma commRingCatIsoToRingEquiv_hom {A B : CommRingCat.{u}} (e : A ≅ B) :
    CommRingCat.ofHom e.commRingCatIsoToRingEquiv.toRingHom = e.hom :=
  CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

private lemma grauert_local_basis_fiber_bijective {Y S : Scheme.{u}} (pS : Y ⟶ S)
    (M : Y.Modules) (V : S.affineOpens) (f : Γ(S, V.1))
    (sV : Γ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M, ⊤))
    (sec : Γ(M, pS ⁻¹ᵁ V.1))
    (hle_V : (⊤ : (pS ⁻¹ᵁ V.1 : Scheme.{u}).Opens) ≤ (pS ⁻¹ᵁ V.1).ι ⁻¹ᵁ (pS ⁻¹ᵁ V.1))
    (hsec : (pS ⁻¹ᵁ V.1).ι.pullbackSectionsLE M (pS ⁻¹ᵁ V.1) ⊤ hle_V sec = sV)
    (hbasis : ∀ {R' : Type u} [CommRing R'] [Algebra Γ(S, V.1) R'],
      IsUnit (algebraMap Γ(S, V.1) R' f) →
      ∀ {Z : Scheme.{u}} [Z.Over (Spec (.of R'))] {g : Z ⟶ (pS ⁻¹ᵁ V.1 : Scheme.{u})},
        IsPullback g (Z ↘ Spec (.of R')) ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) R'))) →
        Function.Bijective (fun r' : R' ↦ r' • g.pullbackSections _ ⊤ sV))
    (s : S) (hs : s ∈ S.basicOpen f) :
    Function.Bijective (fun r : S.residueField s ↦
      r • (pS.fiberι s).pullbackSectionsLE M (pS ⁻¹ᵁ V.1) ⊤
        (by
          intro z _
          change pS (pS.fiberι s z) ∈ V.1
          rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
          change S.fromSpecResidueField s (pS.fiberToSpecResidueField s z) ∈ V.1
          rw [Scheme.fromSpecResidueField_apply]
          exact S.basicOpen_le f hs) sec) := by
  have hsV : s ∈ V.1 := S.basicOpen_le f hs
  let q : PrimeSpectrum Γ(S, V.1) := V.2.isoSpec.hom ⟨s, hsV⟩
  have hq_eq : V.2.fromSpec q = s := fromSpec_isoSpec_hom_apply V hsV
  have hfq : f ∉ q.asIdeal := by
    change q ∈ PrimeSpectrum.basicOpen f
    rw [← V.2.fromSpec_preimage_basicOpen f]
    change V.2.fromSpec q ∈ S.basicOpen f
    rwa [hq_eq]
  have hunit_q : IsUnit (algebraMap Γ(S, V.1) q.asIdeal.ResidueField f) :=
    isUnit_iff_ne_zero.mpr (by rw [Ne, Ideal.algebraMap_residueField_eq_zero]; exact hfq)
  let Y_q := pullback ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField)))
  let p_q := pullback.fst ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField)))
  have hbij_q := hbasis (R' := q.asIdeal.ResidueField) hunit_q
    (Z := Y_q) (g := p_q) (IsPullback.of_hasPullback _ _)
  let e_iso : S.residueField s ≅ CommRingCat.of q.asIdeal.ResidueField :=
    (S.residueFieldCongr hq_eq.symm).trans
      ((fromSpecResidueFieldIso V q).trans
        (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q))
  let e_ring : S.residueField s ≃+* q.asIdeal.ResidueField := e_iso.commRingCatIsoToRingEquiv
  let e_fib : Y_q ≅ pS.fiber s :=
    (fiberIsoPullbackResidueField pS V q).trans (fiberCongr pS hq_eq)
  have hcomp_fib : e_fib.hom ≫ pS.fiberι s = p_q ≫ (pS ⁻¹ᵁ V.1).ι := by
    dsimp only [e_fib]
    rw [Iso.trans_hom, Category.assoc]
    change (fiberIsoPullbackResidueField pS V q).hom ≫
      (fiberCongr pS hq_eq).hom ≫ pS.fiberι s = _
    rw [fiberCongr_hom_fiberι]
    exact fiberIsoPullbackResidueField_hom_fst pS V q
  have hfle_s : ⊤ ≤ pS.fiberι s ⁻¹ᵁ pS ⁻¹ᵁ V.1 := fun z _ ↦ by
    change pS (pS.fiberι s z) ∈ V.1
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
    change S.fromSpecResidueField s (pS.fiberToSpecResidueField s z) ∈ V.1
    rw [Scheme.fromSpecResidueField_apply]
    exact hsV
  have hsnd : e_fib.hom ≫ pS.fiberToSpecResidueField s =
      pullback.snd ((pS ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(S, V.1)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) q.asIdeal.ResidueField))) ≫
        Spec.map (CommRingCat.ofHom e_ring.toRingHom) := by
    dsimp only [e_fib]
    rw [Iso.trans_hom, Category.assoc,
      fiberCongr_hom_fiberToSpecResidueField pS hq_eq, ← Category.assoc,
      fiberIsoPullbackResidueField_hom_snd pS V q, Category.assoc, ← Spec.map_comp,
      ← Iso.trans_hom, commRingCatIsoToRingEquiv_hom e_iso]
  exact grauert_fiber_bijective_of_iso e_ring e_fib (pS.fiberι s) p_q (pS ⁻¹ᵁ V.1).ι
    hcomp_fib hsnd hfle_s hle_V M sec hsec hbij_q

private lemma exists_grauert_local_basis_of_twoAffineGrauert {Y S : Scheme.{u}} (pS : Y ⟶ S)
    [IsProper pS] [IsReduced S] [IsLocallyNoetherian S] (M : Y.Modules) [M.IsQuasicoherent]
    (hG : HasLocalTwoAffineGrauertData pS M) (W : S.Opens)
    (hW1 : ∀ s ∈ W, fiberHDim pS M 0 s = 1)
    {s₀ : S} (hs₀ : s₀ ∈ W) :
    ∃ (V : S.affineOpens) (_ : s₀ ∈ V.1) (_ : V.1 ≤ W) (f : Γ(S, V.1))
      (_ : s₀ ∈ S.basicOpen f) (sec : Γ(M, pS ⁻¹ᵁ V.1)),
      (∀ (U : S.Opens) (_ : IsAffineOpen U) (hU : U ≤ S.basicOpen f),
        Function.Bijective (fun r : Γ(S, U) ↦
          (pS.app U r) • M.presheaf.map
            (homOfLE (pS.preimage_mono (hU.trans (S.basicOpen_le f)))).op sec)) ∧
      (∀ (s : S) (hs : s ∈ S.basicOpen f),
        Function.Bijective (fun r : S.residueField s ↦
          r • (pS.fiberι s).pullbackSectionsLE M (pS ⁻¹ᵁ V.1) ⊤
            (by
              intro z _
              change pS (pS.fiberι s z) ∈ V.1
              rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
              change S.fromSpecResidueField s (pS.fiberToSpecResidueField s z) ∈ V.1
              rw [Scheme.fromSpecResidueField_apply]
              exact S.basicOpen_le f hs) sec)) := by
  obtain ⟨V, hs₀V₀, hV₀W⟩ : ∃ V : S.affineOpens, s₀ ∈ V.1 ∧ V.1 ≤ W := by
    obtain ⟨_, ⟨V₀, hV₀aff, rfl⟩, hs₀V₀, hV₀W⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hs₀ W.isOpen
    exact ⟨⟨V₀, hV₀aff⟩, hs₀V₀, hV₀W⟩
  have : IsNoetherianRing Γ(S, V.1) := IsLocallyNoetherian.component_noetherian V
  have : _root_.IsReduced Γ(S, V.1) := IsReduced.component_reduced V.1
  obtain ⟨U₁, U₂, hU₁, hU₂, hInter, hUV, _, _, _, _, _⟩ := hG V
  let q₀ : PrimeSpectrum Γ(S, V.1) := V.2.isoSpec.hom ⟨s₀, hs₀V₀⟩
  obtain ⟨f, sV, hfq₀, hbasis⟩ := exists_grauert_local_basis_overSpec pS M
    ((Scheme.Modules.pullback (pS ⁻¹ᵁ V.1).ι).obj M) hU₁ hU₂ hInter hUV V.2.fromSpec
    (fun q ↦ ⟨(fromSpecResidueFieldIso V q).trans (Scheme.Spec.residueFieldIso (.of Γ(S, V.1)) q),
      fiberIsoPullbackResidueField pS V q,
      fiberIsoPullbackResidueField_hom_snd pS V q,
      ⟨fiberPullbackModuleIso pS V q M⟩⟩)
    (fun q ↦ hW1 (V.2.fromSpec q) (hV₀W (V.2.isoSpec.inv q).2)) q₀
  have hs₀f : s₀ ∈ S.basicOpen f := by
    have hpre := V.2.fromSpec_preimage_basicOpen f
    have hq₀_eq : V.2.fromSpec q₀ = s₀ := by
      change (V.2.isoSpec.hom ≫ V.2.fromSpec) ⟨s₀, hs₀V₀⟩ = s₀
      rw [V.2.isoSpec_hom_fromSpec]; rfl
    have : q₀ ∈ PrimeSpectrum.basicOpen f := hfq₀
    rw [← hpre] at this
    exact hq₀_eq ▸ this
  obtain ⟨sec, hsec⟩ :=
    (Scheme.Modules.bijective_pullbackSectionsLE_ι M (pS ⁻¹ᵁ V.1) ⊤ rfl).2 sV
  exact ⟨V, hs₀V₀, hV₀W, f, hs₀f, sec,
    grauert_local_basis_affine_bijective pS M V f sV sec _ hsec hbasis,
    grauert_local_basis_fiber_bijective pS M V f sV sec _ hsec hbasis⟩

/-- Local Grauert basis section for an invertible sheaf `M` on `C ×_K S` over an open subset
`W ⊆ S` where every fibre has `h⁰ = 1`: produces an affine open `V ⊆ W`, `f ∈ Γ(S, V)` with
`s₀ ∈ S.basicOpen f`, and `sec ∈ Γ(M, pS⁻¹(V))` that freely generates `Γ(M, pS⁻¹(U))` over
`Γ(S, U)` for every affine open `U ⊆ S.basicOpen f`, and freely generates `H⁰` on every fibre over
`S.basicOpen f`. -/
lemma exists_grauert_local_basis_curve_prod {K : Type u} [Field K] {C S : Scheme.{u}}
    [Scheme.Over C (Spec (.of K))] [Scheme.Over S (Spec (.of K))]
    [C.IsCurveOver K] [∀ x : C, IsRegularLocalRing (C.presheaf.stalk x)]
    [IsIntegral S] [AlgebraicGeometry.IsNoetherian S]
    (M : InvertibleSheaf (pullback (C ↘ Spec (.of K)) (S ↘ Spec (.of K))))
    (W : S.Opens)
    (hW1 : ∀ s ∈ W,
      fiberHDim (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) M.obj 0 s = 1)
    {s₀ : S} (hs₀ : s₀ ∈ W) :
    ∃ (V : S.affineOpens) (_ : s₀ ∈ V.1) (_ : V.1 ≤ W) (f : Γ(S, V.1))
      (_ : s₀ ∈ S.basicOpen f)
      (sec : Γ(M.obj, (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) ⁻¹ᵁ V.1)),
      (∀ (U : S.Opens) (_ : IsAffineOpen U) (hU : U ≤ S.basicOpen f),
        Function.Bijective (fun r : Γ(S, U) ↦
          ((pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))).app U r) • M.obj.presheaf.map
            (homOfLE ((pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))).preimage_mono
              (hU.trans (S.basicOpen_le f)))).op sec)) ∧
      (∀ (s : S) (hs : s ∈ S.basicOpen f),
        Function.Bijective (fun r : S.residueField s ↦
          r • ((pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))).fiberι s).pullbackSectionsLE
            M.obj ((pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))) ⁻¹ᵁ V.1) ⊤
            (by
              intro z _
              change (pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K)))
                ((pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))).fiberι s z) ∈ V.1
              rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
              change S.fromSpecResidueField s
                ((pullback.snd (C ↘ Spec (.of K)) (S ↘ Spec (.of K))).fiberToSpecResidueField s z)
                  ∈ V.1
              rw [Scheme.fromSpecResidueField_apply]
              exact S.basicOpen_le f hs) sec)) :=
  exists_grauert_local_basis_of_twoAffineGrauert _ M.obj
    (hasLocalTwoAffineGrauertData_curve_prod M) W hW1 hs₀

end CurveProdGrauert

end

end TauCeti.AlgebraicGeometry.AbelianVariety
