module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveProjPair

import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Special-Fiber Degree Formula on Curve Models

Establishes the special-fiber degree formula
`deg_K(j^* ℰ) = ∑ η ∈ S₁(𝒴), mult(η) · (ℰ · V_η)` (`eulerDegree_eq_sum_fiberMultiplicity`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open scoped TensorProduct

namespace AlgebraicGeometry.CurveDegree
section SpecialFiberDegree

/-- The set of top-dimensional (`trdeg_{κ(K°)} κ(η) = 1`) special-fiber points of a `K°`-model
`𝒳`. -/
@[expose] def topSpecialFiberPoints (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] : Set 𝒳 :=
  {η : 𝒳 | ∃ hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K),
    let _ := (specialFiberResidueFieldHom K 𝒳 hη).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField η) = (1 : Cardinal)}

@[simp] lemma mem_topSpecialFiberPoints_iff {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {η : 𝒳} :
    η ∈ topSpecialFiberPoints K 𝒳 ↔
      ∃ hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
          IsLocalRing.closedPoint (NormedField.valuationSubring K),
        let _ := (specialFiberResidueFieldHom K 𝒳 hη).toAlgebra
        Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
          (𝒳.residueField η) = (1 : Cardinal) :=
  Iff.rfl

/-- On an integral proper flat model of a `1`-dimensional proper `K`-variety,
`topSpecialFiberPoints` is finite. -/
theorem finite_topSpecialFiberPoints {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1) :
    (topSpecialFiberPoints K 𝒳).Finite := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  refine (finite_maximal_specialFiber K 𝒳).subset fun η ⟨hη, htr⟩ ↦ ⟨hη, ?_⟩
  refine maximal_specialFiber_of_trdeg_ge K 𝒳 1 (fun w hw ↦ ?_) hη htr.ge
  simpa [hdim] using trdeg_residueField_le_varietyDim_of_model K h𝒳 hw

private lemma isDominant_of_genericPoint_eq {Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral W]
    {f : Z ⟶ W} (hgen : f (genericPoint Z) = genericPoint W) : IsDominant f := by
  refine ⟨?_⟩
  change Dense (Set.range f)
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro w
  have hw_gen : genericPoint W ⤳ w := genericPoint_specializes w
  exact hw_gen.mem_closed isClosed_closure (subset_closure ⟨genericPoint Z, hgen⟩)

private lemma projectiveLine_isDominant_of_ample_pullback (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] (hCdim : C.varietyDim k = 1) (f : C ⟶ projectiveLine k)
    (hample : (LineBundleClass.mk ((InvertibleSheaf.pullback f).obj
      ⟨Proj.twistingSheaf (plGrading k) 1, inferInstance⟩)).IsAmple) :
    IsDominant f := by
  by_contra hnd
  have hne : f (genericPoint C) ≠ genericPoint (projectiveLine k) := fun h ↦
    hnd (isDominant_of_genericPoint_eq h)
  have hP1 : (projectiveLine k).varietyDim k = 1 := by
    have hkrull : topologicalKrullDim (projectiveLine k) = 1 :=
      (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim k (X := projectiveLine k)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have hcl : IsClosed ({f (genericPoint C)} : Set (projectiveLine k)) :=
    closed_singleton_of_ne_genericPoint hP1 hne
  have hrange_sub : Set.range f ⊆ ({f (genericPoint C)} : Set (projectiveLine k)) := by
    rintro _ ⟨c, rfl⟩
    have hsp : genericPoint C ⤳ c := genericPoint_specializes c
    exact (hsp.map f.continuous).mem_closed hcl (Set.mem_singleton _)
  have hcov : ⨆ i : Fin 2, Proj.basicOpen (plGrading k) (coord k i) = ⊤ :=
    iSup_basicOpen_coord_eq_top k
  have hgen_mem : f (genericPoint C) ∈ ⨆ i : Fin 2, Proj.basicOpen (plGrading k) (coord k i) := by
    rw [hcov]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hgen_mem
  have hpre_top : f ⁻¹ᵁ Proj.basicOpen (plGrading k) (coord k i) = ⊤ := by
    apply Opens.ext
    ext c
    simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, Opens.coe_top, Set.mem_univ, iff_true]
    have hfc : f c = f (genericPoint C) := hrange_sub ⟨c, rfl⟩
    rwa [hfc]
  let O1 : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf (plGrading k) 1, inferInstance⟩
  let s : Γ(O1.obj, ⊤) :=
    Proj.toTwistingSheaf (plGrading k) (Nat.cast_one (R := ℤ)) ⊤ ⟨coord k i, coord_mem k i⟩
  have hs_nv : O1.obj.nonvanishingLocus s = Proj.basicOpen (plGrading k) (coord k i) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin 2) ↦ coord k j.down) (fun j ↦ coord_mem k j.down)
      (by simp [iSup_basicOpen_coord_eq_top k]) 1 ⟨coord k i, coord_mem k i⟩
  let L := (InvertibleSheaf.pullback f).obj O1
  let hpre_le : (⊤ : C.Opens) ≤ f ⁻¹ᵁ ⊤ := le_of_eq (Opens.ext Set.preimage_univ.symm)
  let t : Γ(L.obj, ⊤) := f.pullbackSectionsLE O1.obj ⊤ ⊤ hpre_le s
  have ht_nv : L.obj.nonvanishingLocus t = ⊤ := by
    dsimp only [t, L]
    rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE, hs_nv, hpre_top, inf_idem]
  have hmk_one : LineBundleClass.mk L = 1 :=
    LineBundleClass.mk_eq_one_iff_exists_nonvanishingLocus_eq_top.mpr ⟨t, ht_nv⟩
  have hqa : C.IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp (hmk_one ▸ hample)
  exact Scheme.not_isQuasiAffine_of_isProper_of_one_le_varietyDim (K := k)
    (by omega) (inferInstance : IsProper (C ↘ Spec (.of k))) hqa

lemma isClosedImmersion_baseChangeProjMap_residue (R : Type u)
    [CommRing R] [IsLocalRing R] :
    IsClosedImmersion (baseChangeProjMap R (IsLocalRing.ResidueField R)) := by
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hpb := isPullback_baseChangeProjMap R κ
  exact MorphismProperty.of_isPullback hpb.flip (inferInstance : IsClosedImmersion iκ)

/-- Canonical special-fiber component intersection number `(ℰ · V_η)` for a special-fiber point
`η` of a proper `K°`-model `𝒳`. -/
@[expose] noncomputable def specialFiberComponentDeg (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] {η : 𝒳}
    (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (ℰ : InvertibleSheaf 𝒳) : ℤ :=
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη).choose_spec
  let _ := spec1.choose
  let ι := spec1.choose_spec.choose_spec.choose
  InvertibleSheaf.eulerDegree (IsLocalRing.ResidueField (NormedField.valuationSubring K))
    ((InvertibleSheaf.pullback ι).obj ℰ)

lemma specialFiberComponentDeg_def {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] {η : 𝒳}
    (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (ℰ : InvertibleSheaf 𝒳) :
    specialFiberComponentDeg K 𝒳 hη ℰ =
      let spec1 := (exists_integral_specialFiber_component K 𝒳 hη).choose_spec
      let _ := spec1.choose
      let ι := spec1.choose_spec.choose_spec.choose
      InvertibleSheaf.eulerDegree (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        ((InvertibleSheaf.pullback ι).obj ℰ) :=
  rfl

private lemma specialFiberComponentDeg_congr_mk {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] {η : 𝒳}
    (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {ℰ₁ ℰ₂ : InvertibleSheaf 𝒳} (h : LineBundleClass.mk ℰ₁ = LineBundleClass.mk ℰ₂) :
    specialFiberComponentDeg K 𝒳 hη ℰ₁ = specialFiberComponentDeg K 𝒳 hη ℰ₂ := by
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη).choose_spec
  let _ := spec1.choose
  let ι := spec1.choose_spec.choose_spec.choose
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj ℰ₁) =
      LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj ℰ₂) := by
    rw [← LineBundleClass.pullback_mk, h, LineBundleClass.pullback_mk]
  dsimp only [specialFiberComponentDeg]
  rw [← LineBundleClass.eulerDegree_mk, hmk, LineBundleClass.eulerDegree_mk]

private lemma eulerDegree_mul_of_isIntegral_curve (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (a b : LineBundleClass C) :
    LineBundleClass.eulerDegree k (a * b) =
      LineBundleClass.eulerDegree k a + LineBundleClass.eulerDegree k b := by
  have hkrull : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim]; rfl
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr hkrull.le
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial C) 0
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_invertibleSheaf_of_isProper
      (InvertibleSheaf.trivial C) 1
  exact LineBundleClass.eulerDegree_mul_of_isIntegral k a b

private lemma eulerDegree_pow_of_isIntegral_curve (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsIntegral C] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (a : LineBundleClass C) (n : ℕ) :
    LineBundleClass.eulerDegree k (a ^ n) = (n : ℤ) * LineBundleClass.eulerDegree k a := by
  induction n with
  | zero =>
    rw [pow_zero, LineBundleClass.eulerDegree_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, eulerDegree_mul_of_isIntegral_curve k hdim, ih]
    push_cast
    ring

private lemma specialFiberComponentDeg_tensorProduct {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) (ℰ₁ ℰ₂ : InvertibleSheaf 𝒳) :
    specialFiberComponentDeg K 𝒳 hη.choose (ℰ₁.tensorProduct ℰ₂) =
      specialFiberComponentDeg K 𝒳 hη.choose ℰ₁ + specialFiberComponentDeg K 𝒳 hη.choose ℰ₂ := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let V := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose_spec
  let _ : V.Over (Spec (.of κ)) := spec1.choose
  let _ : IsIntegral V := spec1.choose_spec.choose
  let ι := spec1.choose_spec.choose_spec.choose
  let spec2 := spec1.choose_spec.choose_spec.choose_spec
  let _ : IsClosedImmersion ι := spec2.choose
  have _ : IsProper (V ↘ Spec (.of κ)) := spec2.choose_spec.1
  have hVdim : V.varietyDim κ = 1 :=
    Nat.cast_injective (spec2.choose_spec.2.2.2.trans hη.choose_spec)
  dsimp only [specialFiberComponentDeg]
  rw [← LineBundleClass.eulerDegree_mk κ
      ((InvertibleSheaf.pullback ι).obj (ℰ₁.tensorProduct ℰ₂)),
    ← LineBundleClass.eulerDegree_mk κ ((InvertibleSheaf.pullback ι).obj ℰ₁),
    ← LineBundleClass.eulerDegree_mk κ ((InvertibleSheaf.pullback ι).obj ℰ₂),
    ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.pullbackHom_apply, map_mul,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    eulerDegree_mul_of_isIntegral_curve κ hVdim]

private lemma specialFiberComponentDeg_npow {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) (ℰ : InvertibleSheaf 𝒳) (n : ℕ) :
    specialFiberComponentDeg K 𝒳 hη.choose (ℰ.npow n) =
      (n : ℤ) * specialFiberComponentDeg K 𝒳 hη.choose ℰ := by
  induction n with
  | zero =>
    have htriv : LineBundleClass.mk (ℰ.npow 0) =
        LineBundleClass.mk (InvertibleSheaf.trivial 𝒳) := by
      rw [InvertibleSheaf.mk_npow, pow_zero, LineBundleClass.mk_trivial]
    rw [specialFiberComponentDeg_congr_mk 𝒳 hη.choose htriv]
    dsimp only [specialFiberComponentDeg]
    let spec1 := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose_spec
    let _ := spec1.choose
    let ι := spec1.choose_spec.choose_spec.choose
    have hpb : LineBundleClass.mk ((InvertibleSheaf.pullback ι).obj (InvertibleSheaf.trivial 𝒳)) =
        1 := by
      rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_trivial,
        ← LineBundleClass.pullbackHom_apply, map_one]
    rw [← LineBundleClass.eulerDegree_mk, hpb, LineBundleClass.eulerDegree_one, Nat.cast_zero,
      zero_mul]
  | succ n ih =>
    have hmk : LineBundleClass.mk (ℰ.npow (n + 1)) =
        LineBundleClass.mk ((ℰ.npow n).tensorProduct ℰ) := by
      rw [InvertibleSheaf.mk_npow, LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
        pow_succ]
    rw [specialFiberComponentDeg_congr_mk 𝒳 hη.choose hmk,
      specialFiberComponentDeg_tensorProduct 𝒳 hη (ℰ.npow n) ℰ, ih]
    push_cast
    ring

private lemma isIso_residue_of_isIntegral (V : Scheme.{u}) [IsIntegral V] :
    IsIso (V.residue (genericPoint V)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩

private lemma stalkSpecializes_comp_residue_eq {V : Scheme.{u}} {a b : V} (h : a = b) :
    V.presheaf.stalkSpecializes (specializes_of_eq h) ≫ V.residue a =
      V.residue b ≫ (V.residueFieldCongr h.symm).hom := by
  subst h; simp

private lemma finrank_fieldRange_congr_equiv {A B C D : Type*} [Field A] [Field B] [Field C]
    [Field D] (e₁ : A ≃+* C) (e₂ : B ≃+* D) (f : A →+* B) (g : C →+* D)
    (hcompat : ∀ x : A, e₂ (f x) = g (e₁ x)) :
    Module.finrank f.fieldRange B = Module.finrank g.fieldRange D := by
  let _ : Algebra f.fieldRange B := inferInstance
  let _ : Algebra g.fieldRange D := inferInstance
  have hmem : ∀ y : f.fieldRange, (e₂ y.1) ∈ g.fieldRange := by
    rintro ⟨_, a, rfl⟩
    exact ⟨e₁ a, (hcompat a).symm⟩
  let e_sub : f.fieldRange ≃+* g.fieldRange :=
    { toFun := fun y ↦ ⟨e₂ y.1, hmem y⟩
      invFun := fun z ↦ ⟨e₂.symm z.1, by
        obtain ⟨c, hc⟩ := z.2
        refine ⟨e₁.symm c, ?_⟩
        apply e₂.injective
        rw [hcompat, e₁.apply_symm_apply, hc, e₂.apply_symm_apply]⟩
      left_inv := fun y ↦ Subtype.ext (e₂.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (e₂.apply_symm_apply z.1)
      map_mul' := fun x y ↦ Subtype.ext (e₂.map_mul x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (e₂.map_add x.1 y.1) }
  exact Algebra.finrank_eq_of_equiv_equiv e_sub e₂ (RingHom.ext fun _ ↦ rfl)

private lemma functionFieldDegree_eq_residueDegree_top {W V : Scheme.{u}}
    [IsIntegral W] [IsIntegral V] (g : W ⟶ V) [IsDominant g] :
    SchemeWeilDivisor.functionFieldDegree g =
      Module.finrank (g.residueFieldMap (genericPoint W)).hom.fieldRange
        (W.residueField (genericPoint W)) := by
  rw [SchemeWeilDivisor.functionFieldDegree_def]
  have hgen : g (genericPoint W) = genericPoint V := g.genericPoint_eq_of_isDominant
  have _ : IsIso (V.residue (genericPoint V)) := isIso_residue_of_isIntegral V
  have _ : IsIso (W.residue (genericPoint W)) := isIso_residue_of_isIntegral W
  let e₁ : V.functionField ≃+* V.residueField (g (genericPoint W)) :=
    (asIso (V.residue (genericPoint V)) ≪≫ V.residueFieldCongr hgen.symm).commRingCatIsoToRingEquiv
  let e₂ : W.functionField ≃+* W.residueField (genericPoint W) :=
    (asIso (W.residue (genericPoint W))).commRingCatIsoToRingEquiv
  have hdef : V.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ g.stalkMap (genericPoint W) =
      g.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hcompat : ∀ x : V.functionField,
      e₂ (g.functionFieldMap.hom x) = (g.residueFieldMap (genericPoint W)).hom (e₁ x) := fun x ↦ by
    change (g.functionFieldMap ≫ W.residue (genericPoint W)) x =
      (V.residue (genericPoint V) ≫ (V.residueFieldCongr hgen.symm).hom ≫
        g.residueFieldMap (genericPoint W)) x
    have hcomp : g.functionFieldMap ≫ W.residue (genericPoint W) =
        V.residue (genericPoint V) ≫ (V.residueFieldCongr hgen.symm).hom ≫
          g.residueFieldMap (genericPoint W) := by
      rw [← hdef, Category.assoc, ← Scheme.residue_residueFieldMap g (genericPoint W),
        ← Category.assoc, stalkSpecializes_comp_residue_eq hgen, Category.assoc]
    exact ConcreteCategory.congr_hom hcomp x
  exact finrank_fieldRange_congr_equiv e₁ e₂
    g.functionFieldMap.hom (g.residueFieldMap (genericPoint W)).hom hcompat

private lemma finrank_residueFieldMap_of_eq {V 𝒳 PR : Scheme.{u}}
    (ι : V ⟶ 𝒳) (ψ : 𝒳 ⟶ PR) (v : V) (η : 𝒳) (h : ι v = η)
    [IsIso (ι.residueFieldMap v)] :
    Module.finrank (ψ.residueFieldMap (ι v) ≫ ι.residueFieldMap v).hom.fieldRange
        (V.residueField v) =
      Module.finrank (ψ.residueFieldMap η).hom.fieldRange (𝒳.residueField η) := by
  classical
  subst h
  let e₁ : PR.residueField (ψ (ι v)) ≃+* PR.residueField (ψ (ι v)) := RingEquiv.refl _
  let e₂ : 𝒳.residueField (ι v) ≃+* V.residueField v :=
    (asIso (ι.residueFieldMap v)).commRingCatIsoToRingEquiv
  refine (finrank_fieldRange_congr_equiv e₁ e₂ (ψ.residueFieldMap (ι v)).hom
    (ψ.residueFieldMap (ι v) ≫ ι.residueFieldMap v).hom fun _ ↦ rfl).symm

private lemma finrank_residueFieldMap_comp_eq {V Pκ PR : Scheme.{u}}
    (g : V ⟶ Pκ) (b : Pκ ⟶ PR) (f : V ⟶ PR) (h : g ≫ b = f) (v : V)
    [IsIso (b.residueFieldMap (g v))] :
    Module.finrank (g.residueFieldMap v).hom.fieldRange (V.residueField v) =
      Module.finrank (f.residueFieldMap v).hom.fieldRange (V.residueField v) := by
  subst h
  rw [Scheme.residueFieldMap_comp]
  let e₁ : PR.residueField ((g ≫ b) v) ≃+* Pκ.residueField (g v) :=
    (asIso (b.residueFieldMap (g v))).commRingCatIsoToRingEquiv
  let e₂ : V.residueField v ≃+* V.residueField v := RingEquiv.refl _
  refine (finrank_fieldRange_congr_equiv e₁ e₂
    (b.residueFieldMap (g v) ≫ g.residueFieldMap v).hom (g.residueFieldMap v).hom
    fun _ ↦ rfl).symm

lemma specialFiberComponentDeg_of_pair {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (ℰ : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(ℰ.obj, ⊤))
    (hcov : ℰ.obj.nonvanishingLocus s₀ ⊔ ℰ.obj.nonvanishingLocus s₁ = ⊤)
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) :
    let R := NormedField.valuationSubring K
    let κ := IsLocalRing.ResidueField R
    let ψ : 𝒳 ⟶ projectiveLine R := pairToProjectiveLine R ℰ s₀ s₁ hcov
    let ξ₀ : projectiveLine R := baseChangeProjMap R κ (genericPoint (projectiveLine κ))
    specialFiberComponentDeg K 𝒳 hη.choose ℰ =
      let _ := Classical.propDecidable
      if ψ η = ξ₀ then
        (Module.finrank (ψ.residueFieldMap η).hom.fieldRange (𝒳.residueField η) : ℤ)
      else 0 := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let Pκ := projectiveLine κ
  let ψ : 𝒳 ⟶ PR := pairToProjectiveLine R ℰ s₀ s₁ hcov
  let bκ : Pκ ⟶ PR := baseChangeProjMap R κ
  let ξ₀ : PR := bκ (genericPoint Pκ)
  have hbκ : IsClosedImmersion bκ := isClosedImmersion_baseChangeProjMap_residue R
  let V := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose
  let spec1 := (exists_integral_specialFiber_component K 𝒳 hη.choose).choose_spec
  let _ : V.Over (Spec (.of κ)) := spec1.choose
  let _ : IsIntegral V := spec1.choose_spec.choose
  let ιV := spec1.choose_spec.choose_spec.choose
  let spec2 := spec1.choose_spec.choose_spec.choose_spec
  let _ : IsClosedImmersion ιV := spec2.choose
  have _ : IsProper (V ↘ Spec (.of κ)) := spec2.choose_spec.1
  have hfacV : ιV ≫ (𝒳 ↘ Spec (.of R)) =
      (V ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) :=
    spec2.choose_spec.2.1
  have hgenV : ιV (genericPoint V) = η := spec2.choose_spec.2.2.1
  have hVdim : V.varietyDim κ = 1 :=
    Nat.cast_injective (spec2.choose_spec.2.2.2.trans hη.choose_spec)
  have hPκdim : Pκ.varietyDim κ = 1 := by
    have hkrull : topologicalKrullDim Pκ = 1 :=
      (projectiveLine.isCurveOver κ).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim κ (X := Pκ)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have hpbκ := isPullback_baseChangeProjMap R κ
  have hψ_over : ψ ≫ (PR ↘ Spec (.of R)) = 𝒳 ↘ Spec (.of R) :=
    pairToProjectiveLine_over R ℰ s₀ s₁ hcov
  have hsq_R : (ιV ≫ ψ) ≫ (PR ↘ Spec (.of R)) =
      (V ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by
    rw [Category.assoc, hψ_over, hfacV]; rfl
  let g : V ⟶ Pκ := hpbκ.lift (ιV ≫ ψ) (V ↘ Spec (.of κ)) hsq_R
  have hg_comp : g ≫ bκ = ιV ≫ ψ := hpbκ.lift_fst _ _ hsq_R
  have hg_over : g.IsOver (Spec (.of κ)) := ⟨hpbκ.lift_snd _ _ hsq_R⟩
  have hpb_iso :
      LineBundleClass.mk ((InvertibleSheaf.pullback ιV).obj ℰ) =
        LineBundleClass.mk ((InvertibleSheaf.pullback g).obj
          ⟨Proj.twistingSheaf (plGrading κ) 1, inferInstance⟩) := by
    have hℰ : LineBundleClass.mk ((InvertibleSheaf.pullback ψ).obj
        ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) = LineBundleClass.mk ℰ :=
      LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(ObjectProperty.ι _).mapIso (pullbackTwistingIsoOfPair R ℰ s₀ s₁ hcov)⟩
    rw [← LineBundleClass.pullback_mk, ← hℰ, ← LineBundleClass.pullback_mk]
    calc LineBundleClass.pullback ιV
          (LineBundleClass.pullback ψ
            (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩))
        = LineBundleClass.pullback (ιV ≫ ψ)
            (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) := by
          rw [LineBundleClass.pullback_comp]
      _ = LineBundleClass.pullback (g ≫ bκ)
            (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) := by
          rw [hg_comp]
      _ = LineBundleClass.pullback g
            (LineBundleClass.pullback bκ
              (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩)) := by
          rw [← LineBundleClass.pullback_comp]
      _ = LineBundleClass.mk ((InvertibleSheaf.pullback g).obj
            ⟨Proj.twistingSheaf (plGrading κ) 1, inferInstance⟩) := by
          rw [LineBundleClass.pullback_mk, pullback_baseChangeProjMap_twistingSheaf R κ 1,
            LineBundleClass.pullback_mk]
  have hdeg_eq : specialFiberComponentDeg K 𝒳 hη.choose ℰ =
      InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback g).obj
        ⟨Proj.twistingSheaf (plGrading κ) 1, inferInstance⟩) := by
    dsimp only [specialFiberComponentDeg]
    rw [← LineBundleClass.eulerDegree_mk, hpb_iso, LineBundleClass.eulerDegree_mk]
  rw [hdeg_eq, ← snapperIntersection_one_eq_eulerDegree κ hVdim]
  change _ = if ψ η = ξ₀ then
      (Module.finrank (ψ.residueFieldMap η).hom.fieldRange (𝒳.residueField η) : ℤ)
    else 0
  split_ifs with hψη
  · have hg_gen : g (genericPoint V) = genericPoint Pκ := by
      apply bκ.isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hg_comp, Scheme.Hom.comp_apply, hgenV, hψη]
    have _ : IsDominant g := isDominant_of_genericPoint_eq hg_gen
    rw [snapperIntersection_pullback_eq_degree_mul κ g hVdim hPκdim
        (fun _ ↦ ⟨Proj.twistingSheaf (plGrading κ) 1, inferInstance⟩),
      snapperIntersection_one_eq_eulerDegree κ hPκdim,
      TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf κ 1, mul_one,
      functionFieldDegree_eq_residueDegree_top g]
    have _ : IsIso (bκ.residueFieldMap (g (genericPoint V))) := inferInstance
    have _ : IsIso (ιV.residueFieldMap (genericPoint V)) := inferInstance
    rw [finrank_residueFieldMap_comp_eq g bκ (ιV ≫ ψ) hg_comp (genericPoint V),
      Scheme.residueFieldMap_comp]
    exact congrArg (Nat.cast (R := ℤ))
      (finrank_residueFieldMap_of_eq ιV ψ (genericPoint V) η hgenV)
  · have hnd : ¬ IsDominant g := by
      intro hdom
      have hg_gen := g.genericPoint_eq_of_isDominant
      apply hψη
      calc ψ η = (ιV ≫ ψ) (genericPoint V) := by rw [Scheme.Hom.comp_apply, hgenV]
        _ = (g ≫ bκ) (genericPoint V) := by rw [hg_comp]
        _ = ξ₀ := by rw [Scheme.Hom.comp_apply, hg_gen]
    exact snapperIntersection_pullback_eq_zero_of_not_dominant κ g hnd hVdim.le hPκdim _

private theorem eulerDegree_eq_sum_fiberMultiplicity_of_basepointFree
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (ℰ : InvertibleSheaf 𝒳)
    (hample : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj ℰ)).IsAmple)
    (s₀ s₁ : Γ(ℰ.obj, ⊤))
    (hcov : ℰ.obj.nonvanishingLocus s₀ ⊔ ℰ.obj.nonvanishingLocus s₁ = ⊤)
    [Fintype (topSpecialFiberPoints K 𝒳)] :
    ∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
          @specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η.1 η.2.choose ℰ =
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj ℰ) := by
  classical
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let PK := projectiveLine K
  let Pκ := projectiveLine κ
  let ψ : 𝒳 ⟶ PR := pairToProjectiveLine R ℰ s₀ s₁ hcov
  have hψ_over : ψ ≫ (PR ↘ Spec (.of R)) = 𝒳 ↘ Spec (.of R) :=
    pairToProjectiveLine_over R ℰ s₀ s₁ hcov
  let bK : PK ⟶ PR := baseChangeProjMap R K
  have hpbK := isPullback_baseChangeProjMap R K
  have hPR_model : IsProperFlatModelOver K PK PR bK :=
    (isProperFlatModelOver_iff K PK PR bK).mpr
      ⟨(isProperFlatModelOver_projectiveLine K).isProper_model,
       (isProperFlatModelOver_projectiveLine K).flat_model, hpbK⟩
  have hX_prop : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have hsq_K : (j ≫ ψ) ≫ (PR ↘ Spec (.of R)) =
      (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Category.assoc, hψ_over, h𝒳.isPullback.w]
    rfl
  let φ : X ⟶ PK := hpbK.lift (j ≫ ψ) (X ↘ Spec (.of K)) hsq_K
  have hcomm : j ≫ ψ = φ ≫ bK := (hpbK.lift_fst _ _ hsq_K).symm
  have hφ_over : φ.IsOver (Spec (.of K)) := ⟨hpbK.lift_snd _ _ hsq_K⟩
  have hφ_pull : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj ℰ) =
      LineBundleClass.mk ((InvertibleSheaf.pullback φ).obj
        ⟨Proj.twistingSheaf (plGrading K) 1, inferInstance⟩) := by
    have hℰ : LineBundleClass.mk ((InvertibleSheaf.pullback ψ).obj
        ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) = LineBundleClass.mk ℰ :=
      LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(ObjectProperty.ι _).mapIso (pullbackTwistingIsoOfPair R ℰ s₀ s₁ hcov)⟩
    rw [← LineBundleClass.pullback_mk, ← hℰ, ← LineBundleClass.pullback_mk]
    calc LineBundleClass.pullback j
          (LineBundleClass.pullback ψ
            (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩))
        = LineBundleClass.pullback (j ≫ ψ)
            (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) := by
          rw [LineBundleClass.pullback_comp]
      _ = LineBundleClass.pullback (φ ≫ bK)
            (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩) := by
          rw [hcomm]
      _ = LineBundleClass.pullback φ
            (LineBundleClass.pullback bK
              (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩)) := by
          rw [← LineBundleClass.pullback_comp]
      _ = LineBundleClass.mk ((InvertibleSheaf.pullback φ).obj
            ⟨Proj.twistingSheaf (plGrading K) 1, inferInstance⟩) := by
          rw [LineBundleClass.pullback_mk, pullback_baseChangeProjMap_twistingSheaf R K 1,
            LineBundleClass.pullback_mk]
  have hφ_dom : IsDominant φ :=
    projectiveLine_isDominant_of_ample_pullback K hdim φ (hφ_pull ▸ hample)
  have hPK_dim : PK.varietyDim K = 1 := by
    have hkrull : topologicalKrullDim PK = 1 :=
      (projectiveLine.isCurveOver K).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim K (X := PK)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have hdeg_LHS : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj ℰ) =
      (SchemeWeilDivisor.functionFieldDegree φ : ℤ) := by
    rw [← LineBundleClass.eulerDegree_mk, hφ_pull, LineBundleClass.eulerDegree_mk,
      ← snapperIntersection_one_eq_eulerDegree K hdim,
      snapperIntersection_pullback_eq_degree_mul K φ hdim hPK_dim,
      snapperIntersection_one_eq_eulerDegree K hPK_dim,
      TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf K 1, mul_one]
  obtain ⟨hξ₀_s, hξ₀_tr, hξ₀_mult⟩ := projectiveLine_gaussPoint_spec K
  let ξ₀ : PR := baseChangeProjMap R κ (genericPoint Pκ)
  have htr0 : (let _ := (specialFiberResidueFieldHom K PR hξ₀_s).toAlgebra
      Algebra.trdeg κ (PR.residueField ξ₀) = (PK.varietyDim K : Cardinal)) := hξ₀_tr
  obtain ⟨hpre_fin, hpre_sum⟩ :=
    sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul K φ (hdim.trans hPK_dim.symm)
      hPR_model h𝒳 ψ hψ_over hcomm hξ₀_s htr0
  let _ : Fintype (ψ ⁻¹' {ξ₀}) := hpre_fin.fintype
  have hsum_nat := hpre_sum
  rw [hξ₀_mult, mul_one] at hsum_nat
  have hpre_sub : ∀ η : ψ ⁻¹' {ξ₀}, η.1 ∈ topSpecialFiberPoints K 𝒳 := by
    intro η
    obtain ⟨hηs, _, hηtr⟩ :=
      (preimage_maximal_and_finite K φ (hdim.trans hPK_dim.symm)
        hPR_model h𝒳 ψ hψ_over hcomm hξ₀_s htr0).2.2 η.1 η.2
    rw [hPK_dim, Nat.cast_one] at hηtr
    exact ⟨hηs, hηtr⟩
  rw [hdeg_LHS, ← hsum_nat, Nat.cast_sum]
  have hterm : ∀ η : topSpecialFiberPoints K 𝒳,
      ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
          specialFiberComponentDeg K 𝒳 η.2.choose ℰ =
        if ψ η.1 = ξ₀ then
          ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
            (Module.finrank (ψ.residueFieldMap η.1).hom.fieldRange (𝒳.residueField η.1) : ℤ)
        else 0 := by
    intro η
    rw [specialFiberComponentDeg_of_pair 𝒳 ℰ s₀ s₁ hcov η.2]
    dsimp only [R, ψ, ξ₀]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun η _ ↦ hterm η), ← Finset.sum_filter]
  refine Finset.sum_bij (fun (η : topSpecialFiberPoints K 𝒳) hη ↦
    ⟨η.1, (Finset.mem_filter.mp hη).2⟩) ?_ ?_ ?_ ?_
  · intro η _
    exact Finset.mem_univ _
  · intro η₁ _ η₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro η _
    refine ⟨⟨η.1, hpre_sub η⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, η.2⟩, rfl⟩
  · intro η _
    rfl

/-- **Special-Fiber Degree Formula (Gubler)**: on a projective integral proper flat model `(𝒳, j)`
of a `1`-dimensional proper integral `K`-curve `X`, for any invertible sheaf `ℰ` on `𝒳`,
`∑ η ∈ S₁(𝒳), mult(η) · (ℰ · V_η) = deg_K(j^* ℰ)`. -/
theorem eulerDegree_eq_sum_fiberMultiplicity
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (A ℰ : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    [Fintype (topSpecialFiberPoints K 𝒳)] :
    ∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
          @specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η.1 η.2.choose ℰ =
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj ℰ) := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have _ : IsProper (X ↘ Spec (.of K)) := h𝒳.isProper_over
  have _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
  have hjA : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj A)).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hA.pullback_of_isOpenImmersion j
  obtain ⟨m₁, p₁, hm₁, hp₁, hM₁_ample, s₀, s₁, _, hcov₁⟩ :=
    exists_separated_basepointFree_pair h𝒳 hdim A (InvertibleSheaf.trivial 𝒳) hA
  let M₁ := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A (InvertibleSheaf.trivial 𝒳) m₁) p₁
  have hjM₁ : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M₁)).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hM₁_ample.pullback_of_isOpenImmersion j
  have hM₁_eq := eulerDegree_eq_sum_fiberMultiplicity_of_basepointFree
    h𝒳 hdim M₁ hjM₁ s₀ s₁ hcov₁
  have hM₁_class : LineBundleClass.mk M₁ = LineBundleClass.mk (A.npow (m₁ * p₁)) := by
    dsimp only [M₁]
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial,
      mul_one, ← pow_mul, InvertibleSheaf.mk_npow]
  have hLHS_M₁ : ∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
          specialFiberComponentDeg K 𝒳 η.2.choose M₁ =
      ((m₁ * p₁ : ℕ) : ℤ) * ∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
          specialFiberComponentDeg K 𝒳 η.2.choose A := by
    have hterm : ∀ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
            specialFiberComponentDeg K 𝒳 η.2.choose M₁ =
          ((m₁ * p₁ : ℕ) : ℤ) *
            (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose A) := by
      intro η
      rw [specialFiberComponentDeg_congr_mk 𝒳 η.2.choose hM₁_class,
        specialFiberComponentDeg_npow 𝒳 η.2 A (m₁ * p₁)]
      ring
    rw [Finset.sum_congr rfl (fun η _ ↦ hterm η), ← Finset.mul_sum]
  have hRHS_M₁ : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj M₁) =
      ((m₁ * p₁ : ℕ) : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj A) := by
    have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M₁) =
        LineBundleClass.mk ((InvertibleSheaf.pullback j).obj A) ^ (m₁ * p₁) := by
      rw [← LineBundleClass.pullback_mk, hM₁_class, InvertibleSheaf.mk_npow,
        ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_mk]
    rw [← LineBundleClass.eulerDegree_mk, hmk, eulerDegree_pow_of_isIntegral_curve K hdim,
      LineBundleClass.eulerDegree_mk]
  have hA_eq : ∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
          specialFiberComponentDeg K 𝒳 η.2.choose A =
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj A) := by
    have hmp : ((m₁ * p₁ : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hmp
    rw [← hLHS_M₁, ← hRHS_M₁]
    exact hM₁_eq
  obtain ⟨m₂, p₂, hm₂, hp₂, hM₂_ample, t₀, t₁, _, hcov₂⟩ :=
    exists_separated_basepointFree_pair h𝒳 hdim A ℰ hA
  let M₂ := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A ℰ m₂) p₂
  have hjM₂ : (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M₂)).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hM₂_ample.pullback_of_isOpenImmersion j
  have hM₂_eq := eulerDegree_eq_sum_fiberMultiplicity_of_basepointFree
    h𝒳 hdim M₂ hjM₂ t₀ t₁ hcov₂
  have hM₂_class : LineBundleClass.mk M₂ =
      LineBundleClass.mk (((A.npow m₂).tensorProduct ℰ).npow p₂) := by
    dsimp only [M₂]
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_npow,
      LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow]
  have hLHS_M₂ : ∑ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
          specialFiberComponentDeg K 𝒳 η.2.choose M₂ =
      (p₂ : ℤ) * ((m₂ : ℤ) * ∑ η : topSpecialFiberPoints K 𝒳,
          ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
            specialFiberComponentDeg K 𝒳 η.2.choose A +
        ∑ η : topSpecialFiberPoints K 𝒳,
          ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
            specialFiberComponentDeg K 𝒳 η.2.choose ℰ) := by
    have hterm : ∀ η : topSpecialFiberPoints K 𝒳,
        ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
            specialFiberComponentDeg K 𝒳 η.2.choose M₂ =
          (p₂ : ℤ) * ((m₂ : ℤ) *
            (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose A) +
            ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose ℰ) := by
      intro η
      rw [specialFiberComponentDeg_congr_mk 𝒳 η.2.choose hM₂_class,
        specialFiberComponentDeg_npow 𝒳 η.2 ((A.npow m₂).tensorProduct ℰ) p₂,
        specialFiberComponentDeg_tensorProduct 𝒳 η.2 (A.npow m₂) ℰ,
        specialFiberComponentDeg_npow 𝒳 η.2 A m₂]
      ring
    have hsum : ∑ η : topSpecialFiberPoints K 𝒳,
          (p₂ : ℤ) * ((m₂ : ℤ) *
            (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose A) +
            ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose ℰ) =
        (p₂ : ℤ) * ((m₂ : ℤ) * ∑ η : topSpecialFiberPoints K 𝒳,
            ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose A +
          ∑ η : topSpecialFiberPoints K 𝒳,
            ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose ℰ) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun η _ ↦ hterm η).trans hsum
  have hRHS_M₂ : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj M₂) =
      (p₂ : ℤ) * ((m₂ : ℤ) * InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj A) +
        InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback j).obj ℰ)) := by
    have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback j).obj M₂) =
        (LineBundleClass.mk ((InvertibleSheaf.pullback j).obj A) ^ m₂ *
          LineBundleClass.mk ((InvertibleSheaf.pullback j).obj ℰ)) ^ p₂ := by
      rw [← LineBundleClass.pullback_mk, hM₂_class, InvertibleSheaf.mk_npow,
        LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
        ← LineBundleClass.pullbackHom_apply, map_pow, map_mul, map_pow]
      simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
    rw [← LineBundleClass.eulerDegree_mk, hmk, eulerDegree_pow_of_isIntegral_curve K hdim,
      eulerDegree_mul_of_isIntegral_curve K hdim, eulerDegree_pow_of_isIntegral_curve K hdim,
      LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk]
  have hp₂0 : (p₂ : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp₂0
  have h1 := hM₂_eq
  rw [hLHS_M₂, hRHS_M₂, hA_eq] at h1
  linarith

end SpecialFiberDegree

end AlgebraicGeometry.CurveDegree

