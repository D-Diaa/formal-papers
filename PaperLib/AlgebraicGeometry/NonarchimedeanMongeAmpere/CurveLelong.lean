module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurvePurity
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveSupport
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.LocalNefCurve
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberDegree
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Vertical Nefness Reduction and Artinian Determinant-Norm Lemmas

Supporting geometric and algebraic lemmas for proper flat models of `1`-dimensional integral
proper `K`-varieties over nontrivially valued ultrametric fields `K`: a reduction of vertical
nefness to top-dimensional special-fiber components, and determinant-norm decompositions for
finite commutative `K`-algebras over complete `K`.

## Main results

* `AlgebraicGeometry.CurveLelong.isVerticallyNefOver_of_forall_specialFiberComponentDeg_nonneg`:
  reduces `IsVerticallyNefOver K 𝒳 ℒ` to nonnegativity of `specialFiberComponentDeg` at every
  point of `topSpecialFiberPoints K 𝒳`.
* `AlgebraicGeometry.CurveLelong.norm_algebraNorm_eq_spectralNorm_pow`:
  proves `‖Algebra.norm K x‖ = spectralNorm K L x ^ Module.finrank K L` for finite extensions
  `L / K`.
* `AlgebraicGeometry.CurveLelong.norm_det_mulLeft_artinian`:
  decomposes `‖(LinearMap.mulLeft K u).det‖` for a finite commutative `K`-algebra `Q` as a
  product of powers of spectral norms over `MaximalSpectrum Q`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.CurveWeilCurve
open AlgebraicGeometry.FiberMultiplicity AlgebraicGeometry.GraphCompactification

namespace AlgebraicGeometry.CurveLelong

section ReductionToTopSpecialFiber

private lemma exists_lift_verticalCurve {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 V C : Scheme.{u}} [𝒳.Over (Spec (.of R))]
    [Scheme.Over V (Spec (.of (IsLocalRing.ResidueField R)))]
    [Scheme.Over C (Spec (.of (IsLocalRing.ResidueField R)))]
    [IsIntegral V] [IsIntegral C]
    (ιV : V ⟶ 𝒳) [IsClosedImmersion ιV]
    (hfacV : ιV ≫ (𝒳 ↘ Spec (.of R)) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (f : C ⟶ 𝒳)
    (hf : f ≫ (𝒳 ↘ Spec (.of R)) =
      (C ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hgen : ιV (genericPoint V) = f (genericPoint C)) :
    ∃ (g : C ⟶ V), g ≫ ιV = f ∧ g.IsOver (Spec (.of (IsLocalRing.ResidueField R))) ∧
      g (genericPoint C) = genericPoint V := by
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hker : ιV.ker ≤ f.ker := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs ↦ ?_
    rw [RingHom.mem_ker]
    have hs0 : ιV.app U.1 s = 0 := RingHom.mem_ker.mp (ιV.ideal_ker_le U hs)
    by_cases hξU : f (genericPoint C) ∈ U.1
    · have hgV : ιV (genericPoint V) ∈ U.1 := hgen.symm ▸ hξU
      have hstV : ιV.stalkMap (genericPoint V)
          (𝒳.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
      have hnuV : ¬ IsUnit (𝒳.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) := fun hu ↦
        not_isUnit_zero (hstV ▸ hu.map (ιV.stalkMap (genericPoint V)).hom)
      have hnuC : ¬ IsUnit (𝒳.presheaf.germ U.1 (f (genericPoint C)) hξU s) := by
        intro hu
        apply hnuV
        have hgerm_eq : ∀ {a b : 𝒳} (hab : a = b) (ha : a ∈ U.1) (hb : b ∈ U.1),
            IsUnit (𝒳.presheaf.germ U.1 b hb s) → IsUnit (𝒳.presheaf.germ U.1 a ha s) := by
          rintro a _ rfl _ _; exact id
        exact hgerm_eq hgen hgV hξU hu
      have hstC : f.stalkMap (genericPoint C)
          (𝒳.presheaf.germ U.1 (f (genericPoint C)) hξU s) = 0 := by
        by_contra hne
        exact hnuC (isUnit_of_map_unit (f.stalkMap (genericPoint C)).hom _
          (isUnit_iff_ne_zero.mpr hne))
      rw [Scheme.Hom.germ_stalkMap_apply] at hstC
      exact germ_injective_of_isIntegral (X := C) (genericPoint C) hξU
        (hstC.trans (map_zero _).symm)
    · have hbot : f ⁻¹ᵁ U.1 = ⊥ := by
        apply Opens.ext
        exact Set.eq_empty_iff_forall_notMem.mpr fun c hc ↦ hξU
          (((genericPoint_spec C).mem_open_set_iff (f ⁻¹ᵁ U.1).isOpen).mpr ⟨c, trivial, hc⟩)
      have _ : Subsingleton Γ(C, f ⁻¹ᵁ U.1) := hbot ▸ inferInstance
      exact Subsingleton.elim _ 0
  let g : C ⟶ V := IsClosedImmersion.lift ιV f hker
  have hg_comp : g ≫ ιV = f := IsClosedImmersion.lift_fac ιV f hker
  have hg_over : g.IsOver (Spec (.of κ)) := by
    rw [Scheme.Hom.isOver_iff]
    apply (cancel_mono iκ).mp
    rw [Category.assoc, ← hfacV, ← Category.assoc, hg_comp, hf]
  have hg_gen : g (genericPoint C) = genericPoint V := by
    apply ιV.isClosedEmbedding.injective
    change (g ≫ ιV) (genericPoint C) = _
    rw [hg_comp, hgen]
  exact ⟨g, hg_comp, hg_over, hg_gen⟩

/-- On an integral proper flat model `(𝒳, j)` of a `1`-dimensional integral proper `K`-variety `X`,
`ℒ` is vertically nef once `(ℒ · V_η) ≥ 0` for every top-dimensional special-fiber point
`η ∈ topSpecialFiberPoints K 𝒳`. -/
theorem isVerticallyNefOver_of_forall_specialFiberComponentDeg_nonneg
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (_hdim : X.varietyDim K = 1)
    (ℒ : InvertibleSheaf 𝒳)
    (hnonneg : ∀ η : topSpecialFiberPoints K 𝒳,
      0 ≤ @specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η.1 η.2.choose ℒ) :
    IsVerticallyNefOver K 𝒳 ℒ := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  rw [isVerticallyNefOver_iff]
  intro C _ _ _ _ hCdim f hf
  let ξ : 𝒳 := f (genericPoint C)
  have hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R := by
    change (f ≫ (𝒳 ↘ Spec (.of R))) (genericPoint C) = _
    rw [hf, Scheme.Hom.comp_apply]
    have hpt : (C ↘ Spec (.of κ)) (genericPoint C) = IsLocalRing.closedPoint κ :=
      Subsingleton.elim _ _
    rw [hpt]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  obtain ⟨V, _, _, ιV, _, hV_prop, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  have _ : IsProper (V ↘ Spec (.of κ)) := hV_prop
  obtain ⟨g, hg_comp, hg_over, hg_gen⟩ :=
    exists_lift_verticalCurve ιV hfacV f hf hgenV
  have _ : IsDominant g := ⟨by
    change Dense (Set.range g)
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro v
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨genericPoint C, hg_gen⟩))
      ((genericPoint_spec V).symm ▸ Set.mem_univ v)⟩
  have hV_le : V.varietyDim κ ≤ 1 := by
    rw [← hCdim]
    exact Scheme.varietyDim_le_of_isDominant κ g
  by_cases hV0 : V.varietyDim κ = 0
  · have _ : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
    rw [LineBundleClass.intersectionNumber_eq_zero_of_eq_comp κ f g ιV hg_comp.symm
      (fun y ↦ by rw [Subsingleton.elim y (genericPoint V)]) (LineBundleClass.mk ℒ)]
  · have hV1 : V.varietyDim κ = 1 := by omega
    have htr : (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
        Algebra.trdeg κ (𝒳.residueField ξ) = 1) := by
      have h1 : (V.varietyDim κ : Cardinal) = 1 := by rw [hV1]; rfl
      exact hdimV.symm.trans h1
    let η : topSpecialFiberPoints K 𝒳 := ⟨ξ, hξ, htr⟩
    have _ : LocallyOfFiniteType (V ↘ Spec (.of κ)) := inferInstance
    have _ : IsProper (g ≫ (V ↘ Spec (.of κ))) := by rw [hg_over.1]; infer_instance
    have _ : IsProper g := IsProper.of_comp g (V ↘ Spec (.of κ))
    have hdeg_nonneg : 0 ≤ specialFiberComponentDeg K 𝒳 η.2.choose ℒ := hnonneg η
    have hdeg_eq : specialFiberComponentDeg K 𝒳 η.2.choose ℒ =
        InvertibleSheaf.eulerDegree κ ((InvertibleSheaf.pullback ιV).obj ℒ) := by
      rw [specialFiberComponentDeg_def]
      dsimp only
      let hcomp := exists_integral_specialFiber_component K 𝒳 η.2.choose
      let V' := hcomp.choose
      let spec1 := hcomp.choose_spec
      let _ := spec1.choose
      let _ := spec1.choose_spec.choose
      let ιV' := spec1.choose_spec.choose_spec.choose
      let _ := spec1.choose_spec.choose_spec.choose_spec.choose
      have hV'prop := spec1.choose_spec.choose_spec.choose_spec.choose_spec.1
      have hfacV' := spec1.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      have hgenV' := spec1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      have hdimV' := spec1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
      have hV'1 : V'.varietyDim κ = 1 := by
        have htr' : (V'.varietyDim κ : Cardinal) = (1 : ℕ) :=
          hdimV'.trans η.2.choose_spec
        exact Nat.cast_inj.mp htr'
      obtain ⟨eV, heV_comp, _, heV_gen⟩ :=
        exists_lift_verticalCurve ιV hfacV ιV' hfacV' (hgenV.trans hgenV'.symm)
      obtain ⟨eV', heV'_comp, _, heV'_gen⟩ :=
        exists_lift_verticalCurve ιV' hfacV' ιV hfacV (hgenV'.trans hgenV.symm)
      have hee' : eV ≫ eV' = 𝟙 V' := by
        apply (cancel_mono ιV').mp
        rw [Category.assoc, heV'_comp, heV_comp, Category.id_comp]
      have he'e : eV' ≫ eV = 𝟙 V := by
        apply (cancel_mono ιV).mp
        rw [Category.assoc, heV_comp, heV'_comp, Category.id_comp]
      let isoV : V' ≅ V := ⟨eV, eV', hee', he'e⟩
      have _ : isoV.hom.IsOver (Spec (.of κ)) := ‹eV.IsOver (Spec (.of κ))›
      have _ : IsDominant isoV.hom := ⟨by
        change Dense (Set.range eV)
        rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
        intro v
        exact closure_mono (Set.singleton_subset_iff.mpr
            (Set.mem_range.mpr ⟨genericPoint V', heV_gen⟩))
          ((genericPoint_spec V).symm ▸ Set.mem_univ v)⟩
      have _ : IsDominant isoV.inv := ⟨by
        change Dense (Set.range eV')
        rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
        intro v
        exact closure_mono (Set.singleton_subset_iff.mpr
            (Set.mem_range.mpr ⟨genericPoint V, heV'_gen⟩))
          ((genericPoint_spec V').symm ▸ Set.mem_univ v)⟩
      have hdeg1 : SchemeWeilDivisor.functionFieldDegree isoV.hom = 1 := by
        rw [SchemeWeilDivisor.functionFieldDegree_def]
        have hcomp_eq : ∀ {f : V' ⟶ V'} [IsDominant f], f = 𝟙 V' →
            Scheme.Hom.functionFieldMap f = 𝟙 V'.functionField := by
          intro f _ hf; subst hf; exact Scheme.Hom.functionFieldMap_id
        have h2 : isoV.inv.functionFieldMap ≫ isoV.hom.functionFieldMap = 𝟙 _ :=
          (Scheme.Hom.functionFieldMap_comp isoV.hom isoV.inv).symm.trans
            (hcomp_eq isoV.hom_inv_id)
        have hsurj : Function.Surjective isoV.hom.functionFieldMap.hom := fun y ↦
          ⟨isoV.inv.functionFieldMap.hom y, ConcreteCategory.congr_hom h2 y⟩
        have htop : isoV.hom.functionFieldMap.hom.fieldRange = ⊤ :=
          Subfield.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ hsurj y⟩
        rw [htop]
        let T := (⊤ : Subfield V'.functionField)
        let e : T ≃ₗ[T] V'.functionField :=
          { toFun := Subtype.val
            invFun := fun y ↦ ⟨y, trivial⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact e.finrank_eq.symm.trans (Module.finrank_self (R := T))
      have hpb_iso : (InvertibleSheaf.pullback ιV').obj ℒ ≅
          (InvertibleSheaf.pullback isoV.hom).obj ((InvertibleSheaf.pullback ιV).obj ℒ) :=
        ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V')
          (((Scheme.Modules.pullbackCongr heV_comp.symm).app ℒ.obj) ≪≫
            ((Scheme.Modules.pullbackComp isoV.hom ιV).app ℒ.obj).symm)
      rw [InvertibleSheaf.eulerDegree_congr κ
          ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V').ι.mapIso hpb_iso),
        ← snapperIntersection_one_eq_eulerDegree κ hV'1,
        snapperIntersection_pullback_eq_degree_mul κ isoV.hom hV'1 hV1,
        hdeg1, Nat.cast_one, one_mul,
        snapperIntersection_one_eq_eulerDegree κ hV1]
    rw [hdeg_eq] at hdeg_nonneg
    rw [← hg_comp, ← LineBundleClass.intersectionNumber_pullback,
      LineBundleClass.pullback_mk, LineBundleClass.intersectionNumber_mk,
      ← snapperIntersection_one_eq_eulerDegree κ hCdim,
      snapperIntersection_pullback_eq_degree_mul κ g hCdim hV1,
      snapperIntersection_one_eq_eulerDegree κ hV1]
    exact mul_nonneg (Int.natCast_nonneg _) hdeg_nonneg

end ReductionToTopSpecialFiber

section ArtinianDeterminantNorm

open spectralNorm in
/-- For a finite field extension `L / K` over a complete nontrivially valued ultrametric field `K`,
`‖Algebra.norm K x‖ = spectralNorm K L x ^ Module.finrank K L`. -/
theorem norm_algebraNorm_eq_spectralNorm_pow
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L] (x : L) :
    ‖Algebra.norm K x‖ = spectralNorm K L x ^ Module.finrank K L := by
  have hx_int : _root_.IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let F := AlgebraicClosure K
  have hspl : ((minpoly K x).map (algebraMap K F)).Splits := IsAlgClosed.splits _
  have hnormF : algebraMap K F (Algebra.norm K x) =
      ((minpoly K x).aroots F).prod ^ Module.finrank (IntermediateField.adjoin K {x}) L :=
    Algebra.norm_eq_prod_roots F hspl
  have hcoeff0 : ((minpoly K x).map (algebraMap K F)).coeff 0 =
      (-1) ^ ((minpoly K x).map (algebraMap K F)).natDegree *
        ((minpoly K x).aroots F).prod := by
    rw [Polynomial.Splits.coeff_zero_eq_prod_roots_of_monic hspl
      ((minpoly.monic hx_int).map (algebraMap K F)), Polynomial.aroots_def]
  have hnorm_eq : Algebra.norm K x =
      ((-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0) ^
        Module.finrank (IntermediateField.adjoin K {x}) L := by
    apply FaithfulSMul.algebraMap_injective K F
    rw [hnormF, map_pow, map_mul, map_pow, map_neg, map_one]
    have hdeg : ((minpoly K x).map (algebraMap K F)).natDegree = (minpoly K x).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K F).injective _
    have hc : algebraMap K F ((minpoly K x).coeff 0) =
        ((minpoly K x).map (algebraMap K F)).coeff 0 :=
      (Polynomial.coeff_map (algebraMap K F) 0).symm
    rw [hc, hcoeff0, hdeg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have hnorm_val : ‖Algebra.norm K x‖ =
      ‖(minpoly K x).coeff 0‖ ^ Module.finrank (IntermediateField.adjoin K {x}) L := by
    rw [hnorm_eq, norm_pow, norm_mul]
    have hsign : ‖((-1 : K) ^ (minpoly K x).natDegree)‖ = 1 := by
      rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [hsign, one_mul]
  have hfin_eq : Module.finrank K L =
      (minpoly K x).natDegree * Module.finrank (IntermediateField.adjoin K {x}) L := by
    rw [← IntermediateField.adjoin.finrank hx_int,
      Module.finrank_mul_finrank K (IntermediateField.adjoin K {x}) L]
  have hdeg_pos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hx_int
  rw [hnorm_val, spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := L) x, hfin_eq,
    ← Real.rpow_natCast (‖(minpoly K x).coeff 0‖ ^ (1 / (minpoly K x).natDegree : ℝ)),
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hdeg_pos.ne'), Real.rpow_natCast]

private lemma det_pi_linearMap {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, Module.Finite K (M i)] (f : ∀ i, M i →ₗ[K] M i) :
    (LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i) :
        (∀ i, M i) →ₗ[K] (∀ i, M i)).det = ∏ i : ι, (f i).det := by
  classical
  let F : (∀ i, M i) →ₗ[K] (∀ i, M i) := LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)
  let V : Finset ι → Submodule K (∀ i, M i) := fun s ↦
    { carrier := {v | ∀ i, i ∉ s → v i = 0}
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hv i hi ↦ by simp [hv i hi] }
  have hV_inv : ∀ s : Finset ι, V s ≤ (V s).comap F := fun s v hv i hi ↦ by
    change f i (v i) = 0
    rw [hv i hi, map_zero]
  have hdet_s : ∀ s : Finset ι, (F.restrict (hV_inv s)).det = ∏ i ∈ s, (f i).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hsub : Subsingleton (V ∅) := ⟨fun a b ↦ Subtype.ext (funext fun i ↦
        (a.2 i (Finset.notMem_empty i)).trans (b.2 i (Finset.notMem_empty i)).symm)⟩
      rw [LinearMap.det_eq_one_of_subsingleton, Finset.prod_empty]
    | @insert a s ha ih =>
      have hle : V s ≤ V (insert a s) := fun v hv i hi ↦
        hv i fun his ↦ hi (Finset.mem_insert_of_mem his)
      let W : Submodule K (V (insert a s)) := (V s).comap (V (insert a s)).subtype
      have hW_inv : W ≤ W.comap (F.restrict (hV_inv (insert a s))) := fun v hv i hi ↦ by
        have hv' : v.1 ∈ V s := hv
        change f i (v.1 i) = 0
        rw [hv' i hi, map_zero]
      have hdet_eq := LinearMap.det_eq_det_mul_det W (F.restrict (hV_inv (insert a s))) hW_inv
      let eW : W ≃ₗ[K] V s :=
        { toFun := fun v ↦ ⟨v.1.1, v.2⟩
          invFun := fun v ↦ ⟨⟨v.1, hle v.2⟩, v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hdetW : ((F.restrict (hV_inv (insert a s))).restrict hW_inv).det =
          (F.restrict (hV_inv s)).det := by
        have h1 : (F.restrict (hV_inv (insert a s))).restrict hW_inv =
            (eW.symm : V s →ₗ[K] W) ∘ₗ (F.restrict (hV_inv s)) ∘ₗ
              (eW.symm.symm : W →ₗ[K] V s) := by
          ext v; rfl
        rw [h1, LinearMap.det_conj]
      let p_a : V (insert a s) →ₗ[K] M a :=
        (LinearMap.proj a : (∀ i, M i) →ₗ[K] M a).comp (V (insert a s)).subtype
      have hker : LinearMap.ker p_a = W := by
        ext ⟨v, hv⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply,
          Submodule.coe_subtype, Submodule.mem_comap, W, p_a]
        refine ⟨fun ha0 i his ↦ ?_, fun hvs ↦ hvs a ha⟩
        by_cases hia : i = a
        · exact hia ▸ ha0
        · exact hv i fun hi ↦ (Finset.mem_insert.mp hi).elim hia his
      have hsurj : Function.Surjective p_a := fun m ↦ ⟨⟨Pi.single a m, fun i hi ↦
        Pi.single_eq_of_ne (fun hia ↦ hi (Finset.mem_insert.mpr (Or.inl hia))) m⟩,
        by simp [p_a]⟩
      let eQ : (V (insert a s) ⧸ W) ≃ₗ[K] M a :=
        (Submodule.quotEquivOfEq W (LinearMap.ker p_a) hker.symm) ≪≫ₗ
          LinearMap.quotKerEquivOfSurjective p_a hsurj
      have hQ_conj : W.mapQ W (F.restrict (hV_inv (insert a s))) hW_inv =
          (eQ.symm : M a →ₗ[K] (V (insert a s) ⧸ W)) ∘ₗ (f a) ∘ₗ
            (eQ.symm.symm : (V (insert a s) ⧸ W) →ₗ[K] M a) := by
        refine LinearMap.ext fun q ↦ ?_
        induction q using Submodule.Quotient.induction_on with
        | _ v =>
          apply eQ.injective
          have heq_apply : ∀ x : V (insert a s), eQ (W.mkQ x) = x.1 a := fun _ ↦ rfl
          change eQ (W.mkQ (F.restrict (hV_inv (insert a s)) v)) =
            eQ (eQ.symm (f a (eQ (W.mkQ v))))
          rw [eQ.apply_symm_apply, heq_apply, heq_apply]
          rfl
      have hdetQ : (W.mapQ W (F.restrict (hV_inv (insert a s))) hW_inv).det = (f a).det := by
        rw [hQ_conj, LinearMap.det_conj]
      rw [hdet_eq, hdetW, hdetQ, ih, Finset.prod_insert ha, mul_comm]
  let eTop : V Finset.univ ≃ₗ[K] (∀ i, M i) :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, fun i hi ↦ absurd (Finset.mem_univ i) hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htop_conj : F =
      (eTop : V Finset.univ →ₗ[K] (∀ i, M i)) ∘ₗ (F.restrict (hV_inv Finset.univ)) ∘ₗ
        (eTop.symm : (∀ i, M i) →ₗ[K] V Finset.univ) := by
    ext v i; rfl
  change F.det = _
  rw [htop_conj, LinearMap.det_conj, hdet_s Finset.univ]

private lemma det_mulLeft_local_artinian {K : Type u} [Field K]
    {A : Type u} [CommRing A] [Algebra K A] [Module.Finite K A]
    (M : Ideal A) [M.IsMaximal] {n : ℕ} (hn : M ^ n = ⊥) :
    ∃ w : ℕ, 1 ≤ w ∧
      Module.finrank K A = w * Module.finrank K (A ⧸ M) ∧
      ∀ u : A, (LinearMap.mulLeft K u).det =
        (Algebra.norm K (Ideal.Quotient.mk M u)) ^ w := by
  classical
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Module.Finite K (A ⧸ M) := Module.Finite.quotient K M
  let S : ℕ → Submodule K A := fun k ↦ (M ^ k).restrictScalars K
  have hS_le : ∀ k, S (k + 1) ≤ S k := fun k ↦ Ideal.pow_le_pow_right (Nat.le_succ k)
  have hS_inv : ∀ (u : A) (k : ℕ), S k ≤ (S k).comap (LinearMap.mulLeft K u) := fun u k x hx ↦
    (M ^ k).mul_mem_left u hx
  have hquot_info : ∀ k : ℕ,
      ∃ d : ℕ, (k = 0 → d = 1) ∧
        Module.finrank K (S k ⧸ (S (k + 1)).comap (S k).subtype) =
          d * Module.finrank K (A ⧸ M) ∧
        ∀ u : A,
          (((S (k + 1)).comap (S k).subtype).mapQ ((S (k + 1)).comap (S k).subtype)
            ((LinearMap.mulLeft K u).restrict (hS_inv u k))
            (fun _ hx ↦ hS_inv u (k + 1) hx)).det =
          (Algebra.norm K (Ideal.Quotient.mk M u)) ^ d := by
    intro k
    let Wk : Submodule K (S k) := (S (k + 1)).comap (S k).subtype
    let Qk := S k ⧸ Wk
    let smulAM : (A ⧸ M) → Qk → Qk := fun a q ↦
      Quotient.liftOn₂ a q (fun r x ↦ Wk.mkQ ⟨r * x.1, (M ^ k).mul_mem_left r x.2⟩)
        (fun r₁ x₁ r₂ x₂ hr hx ↦ by
          apply (Submodule.Quotient.eq Wk).mpr
          have hsub : r₁ * x₁.1 - r₂ * x₂.1 =
              (r₁ - r₂) * x₁.1 + r₂ * (x₁.1 - x₂.1) := by ring
          change r₁ * x₁.1 - r₂ * x₂.1 ∈ M ^ (k + 1)
          rw [hsub]
          apply Ideal.add_mem
          · have hrr : r₁ - r₂ ∈ M := (Ideal.Quotient.eq).mp (Quotient.sound hr)
            rw [pow_succ']
            exact Ideal.mul_mem_mul hrr x₁.2
          · have hxx : x₁.1 - x₂.1 ∈ M ^ (k + 1) :=
              (Submodule.Quotient.eq Wk).mp (Quotient.sound hx)
            exact (M ^ (k + 1)).mul_mem_left r₂ hxx)
    let _ : SMul (A ⧸ M) Qk := ⟨smulAM⟩
    let _ : Module (A ⧸ M) Qk :=
      { smul_zero := fun a ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          apply (Submodule.Quotient.eq Wk).mpr
          change r * 0 - 0 ∈ M ^ (k + 1)
          simp
        zero_smul := fun q ↦ by
          induction q using Submodule.Quotient.induction_on with | _ x =>
          apply (Submodule.Quotient.eq Wk).mpr
          change 0 * x.1 - 0 ∈ M ^ (k + 1)
          simp
        one_smul := fun q ↦ by
          induction q using Submodule.Quotient.induction_on with | _ x =>
          apply (Submodule.Quotient.eq Wk).mpr
          change 1 * x.1 - x.1 ∈ M ^ (k + 1)
          simp
        mul_smul := fun a b q ↦ by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective b
          induction q using Submodule.Quotient.induction_on with | _ x =>
          apply (Submodule.Quotient.eq Wk).mpr
          change (r₁ * r₂) * x.1 - r₁ * (r₂ * x.1) ∈ M ^ (k + 1)
          rw [mul_assoc, sub_self]; exact zero_mem _
        smul_add := fun a q₁ q₂ ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          induction q₁ using Submodule.Quotient.induction_on with | _ x₁ =>
          induction q₂ using Submodule.Quotient.induction_on with | _ x₂ =>
          apply (Submodule.Quotient.eq Wk).mpr
          change r * (x₁.1 + x₂.1) - (r * x₁.1 + r * x₂.1) ∈ M ^ (k + 1)
          rw [mul_add, sub_self]; exact zero_mem _
        add_smul := fun a b q ↦ by
          obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective b
          induction q using Submodule.Quotient.induction_on with | _ x =>
          apply (Submodule.Quotient.eq Wk).mpr
          change (r₁ + r₂) * x.1 - (r₁ * x.1 + r₂ * x.1) ∈ M ^ (k + 1)
          rw [add_mul, sub_self]; exact zero_mem _ }
    let _ : IsScalarTower K (A ⧸ M) Qk :=
      ⟨fun c a q ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        induction q using Submodule.Quotient.induction_on with | _ x =>
        apply (Submodule.Quotient.eq Wk).mpr
        change (c • r) * x.1 - c • (r * x.1) ∈ M ^ (k + 1)
        rw [smul_mul_assoc, sub_self]; exact zero_mem _⟩
    have _ : Module.Finite K Qk := inferInstance
    have _ : Module.Finite (A ⧸ M) Qk := Module.Finite.of_restrictScalars_finite K (A ⧸ M) Qk
    let d := Module.finrank (A ⧸ M) Qk
    refine ⟨d, fun hk0 ↦ ?_, ?_, fun u ↦ ?_⟩
    · subst hk0
      let p0 : S 0 →ₗ[K] A ⧸ M := (Ideal.Quotient.mkₐ K M).toLinearMap.comp (S 0).subtype
      have hker0 : LinearMap.ker p0 = Wk := by
        ext ⟨x, hx⟩
        change Ideal.Quotient.mk M x = 0 ↔ x ∈ M ^ 1
        rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
      have hsurj0 : Function.Surjective p0 := fun y ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨⟨x, by change x ∈ M ^ 0; rw [pow_zero, Ideal.one_eq_top]; trivial⟩, rfl⟩
      let e0 : Qk ≃ₗ[A ⧸ M] A ⧸ M :=
        { __ := (Submodule.quotEquivOfEq Wk (LinearMap.ker p0) hker0.symm) ≪≫ₗ
            LinearMap.quotKerEquivOfSurjective p0 hsurj0
          map_smul' := fun a q ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
            induction q using Submodule.Quotient.induction_on with | _ x =>
            rfl }
      exact e0.finrank_eq.trans (Module.finrank_self (R := A ⧸ M))
    · rw [← Module.finrank_mul_finrank K (A ⧸ M) Qk, mul_comm]
    · let b : Module.Basis (Fin d) (A ⧸ M) Qk :=
        (Module.finBasis (A ⧸ M) Qk).reindex (Fintype.equivFinOfCardEq (Fintype.card_fin d))
      let eB : Qk ≃ₗ[K] (Fin d → A ⧸ M) := b.equivFun.restrictScalars K
      let f_map := Wk.mapQ Wk ((LinearMap.mulLeft K u).restrict (hS_inv u k))
        (fun _ hx ↦ hS_inv u (k + 1) hx)
      have hconj : f_map =
          (eB.symm : (Fin d → A ⧸ M) →ₗ[K] Qk) ∘ₗ
            (LinearMap.pi fun i ↦
              (LinearMap.mulLeft K (Ideal.Quotient.mk M u)).comp (LinearMap.proj i)) ∘ₗ
            (eB.symm.symm : Qk →ₗ[K] (Fin d → A ⧸ M)) := by
        refine LinearMap.ext fun q ↦ ?_
        induction q using Submodule.Quotient.induction_on with | _ x =>
        apply eB.injective
        ext i
        have hmul : f_map (Submodule.Quotient.mk x) =
            Ideal.Quotient.mk M u • Submodule.Quotient.mk x := rfl
        rw [hmul]
        change (eB (Ideal.Quotient.mk M u • Submodule.Quotient.mk x)) i =
          (eB (eB.symm (LinearMap.pi (fun i ↦
            (LinearMap.mulLeft K (Ideal.Quotient.mk M u)).comp (LinearMap.proj i))
            (eB.symm.symm (Submodule.Quotient.mk x))))) i
        rw [eB.apply_symm_apply]
        change (b.equivFun (Ideal.Quotient.mk M u • Wk.mkQ x)) i =
          Ideal.Quotient.mk M u * (b.equivFun (Wk.mkQ x)) i
        rw [map_smul]
        rfl
      change f_map.det = _
      rw [hconj]
      rw [LinearMap.det_conj _ eB.symm, det_pi_linearMap, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
  choose dk hdk0 hdk_fin hdk_det using hquot_info
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, pow_zero] at hn
    exact Ideal.IsMaximal.ne_top ‹_›
      (eq_top_iff.mpr (by rw [← Ideal.one_eq_top, hn]; exact bot_le))
  have hstep : ∀ k : ℕ,
      Module.finrank K (S k) =
        Module.finrank K (S (k + 1)) + dk k * Module.finrank K (A ⧸ M) ∧
      ∀ u : A, ((LinearMap.mulLeft K u).restrict (hS_inv u k)).det =
        ((LinearMap.mulLeft K u).restrict (hS_inv u (k + 1))).det *
          (Algebra.norm K (Ideal.Quotient.mk M u)) ^ dk k := by
    intro k
    let Wk : Submodule K (S k) := (S (k + 1)).comap (S k).subtype
    let eWk : Wk ≃ₗ[K] S (k + 1) :=
      { toFun := fun v ↦ ⟨v.1.1, v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, hS_le k v.2⟩, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfin := Submodule.finrank_quotient_add_finrank Wk
    rw [eWk.finrank_eq, hdk_fin k, add_comm] at hfin
    refine ⟨hfin.symm, fun u ↦ ?_⟩
    have hdet := LinearMap.det_eq_det_mul_det Wk ((LinearMap.mulLeft K u).restrict (hS_inv u k))
      (fun _ hx ↦ hS_inv u (k + 1) hx)
    have hW_conj : (((LinearMap.mulLeft K u).restrict (hS_inv u k)).restrict
        (fun _ hx ↦ hS_inv u (k + 1) hx)) =
        (eWk.symm : S (k + 1) →ₗ[K] Wk) ∘ₗ
          ((LinearMap.mulLeft K u).restrict (hS_inv u (k + 1))) ∘ₗ
          (eWk.symm.symm : Wk →ₗ[K] S (k + 1)) := by
      ext v; rfl
    have hdetW := congrArg LinearMap.det hW_conj
    rw [LinearMap.det_conj _ eWk.symm] at hdetW
    rw [hdet, hdetW]
    congr 1
    exact hdk_det k u
  have hind : ∀ k : ℕ,
      Module.finrank K (S 0) =
        Module.finrank K (S k) + (∑ j ∈ Finset.range k, dk j) * Module.finrank K (A ⧸ M) ∧
      ∀ u : A, ((LinearMap.mulLeft K u).restrict (hS_inv u 0)).det =
        ((LinearMap.mulLeft K u).restrict (hS_inv u k)).det *
          (Algebra.norm K (Ideal.Quotient.mk M u)) ^ (∑ j ∈ Finset.range k, dk j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hfin_k, hdet_k⟩ := ih
      obtain ⟨hfin_step, hdet_step⟩ := hstep k
      refine ⟨?_, fun u ↦ ?_⟩
      · rw [Finset.sum_range_succ, add_mul]
        omega
      · rw [Finset.sum_range_succ, pow_add, hdet_k u, hdet_step u]
        ring
  obtain ⟨hfin_n, hdet_n⟩ := hind n
  have hS0 : S 0 = ⊤ := by simp [S]
  have hSn : S n = ⊥ := by simp [S, hn]
  have hfin_bot : Module.finrank K (S n) = 0 := by
    rw [hSn]; exact finrank_bot K A
  have hfin_top : Module.finrank K (S 0) = Module.finrank K A := by
    rw [hS0]; exact finrank_top K A
  let eTop : S 0 ≃ₗ[K] A :=
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, hS0 ▸ trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdet_top : ∀ u : A,
      (LinearMap.mulLeft K u).det = ((LinearMap.mulLeft K u).restrict (hS_inv u 0)).det := by
    intro u
    have h1 : LinearMap.mulLeft K u =
        (eTop : S 0 →ₗ[K] A) ∘ₗ ((LinearMap.mulLeft K u).restrict (hS_inv u 0)) ∘ₗ
          (eTop.symm : A →ₗ[K] S 0) := by
      ext a; rfl
    have hdet1 := congrArg LinearMap.det h1
    rwa [LinearMap.det_conj] at hdet1
  have hsub_n : Subsingleton (S n) := by rw [hSn]; infer_instance
  have hdet_bot : ∀ u : A, ((LinearMap.mulLeft K u).restrict (hS_inv u n)).det = 1 := fun u ↦
    LinearMap.det_eq_one_of_subsingleton _
  refine ⟨∑ j ∈ Finset.range n, dk j, ?_, ?_, fun u ↦ ?_⟩
  · calc 1 = dk 0 := (hdk0 0 rfl).symm
      _ ≤ ∑ j ∈ Finset.range n, dk j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn_pos)
  · rw [← hfin_top, hfin_n, hfin_bot, zero_add]
  · rw [hdet_top u, hdet_n u, hdet_bot u, one_mul]

open spectralNorm in
/-- **Artinian Determinant-Norm Decomposition**: for any commutative finite `K`-algebra `Q`,
there exist positive integer multiplicities `w : MaximalSpectrum Q → ℕ` summing weighted residue
degrees to `dim_K Q` such that for every `u : Q`,
`‖det_K(mulLeft u)‖ = ∏ 𝔪, spectralNorm K (Q ⧸ 𝔪.asIdeal) (u mod 𝔪) ^ (w 𝔪 * [κ(𝔪) : K])`. -/
theorem norm_det_mulLeft_artinian
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (Q : Type u) [CommRing Q] [Algebra K Q] [Module.Finite K Q] :
    ∃ (_ : Fintype (MaximalSpectrum Q)) (w : MaximalSpectrum Q → ℕ),
      (∀ 𝔪, 1 ≤ w 𝔪) ∧
      Module.finrank K Q =
        ∑ 𝔪 : MaximalSpectrum Q, w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal) ∧
      ∀ u : Q, ‖(LinearMap.mulLeft K u).det‖ =
        ∏ 𝔪 : MaximalSpectrum Q,
          let _ := Ideal.Quotient.field 𝔪.asIdeal
          spectralNorm K (Q ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal u) ^
            (w 𝔪 * Module.finrank K (Q ⧸ 𝔪.asIdeal)) := by
  classical
  by_cases hnt : Nontrivial Q
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hmax_empty : IsEmpty (MaximalSpectrum Q) :=
      ⟨fun 𝔪 ↦ 𝔪.isMaximal.ne_top (Subsingleton.elim _ _)⟩
    let _ : Fintype (MaximalSpectrum Q) := Fintype.ofIsEmpty
    have hfin : Module.finrank K Q = 0 := Module.finrank_zero_of_subsingleton
    refine ⟨inferInstance, fun 𝔪 ↦ IsEmpty.elim hmax_empty 𝔪,
      fun 𝔪 ↦ IsEmpty.elim hmax_empty 𝔪, ?_, fun u ↦ ?_⟩
    · rw [hfin]; symm
      exact Finset.sum_eq_zero fun 𝔪 _ ↦ IsEmpty.elim hmax_empty 𝔪
    · rw [LinearMap.det_eq_one_of_subsingleton, norm_one]; symm
      exact Finset.prod_eq_one fun 𝔪 _ ↦ IsEmpty.elim hmax_empty 𝔪
  have _ : IsArtinianRing Q := IsArtinianRing.of_finite K Q
  let _ : Fintype (MaximalSpectrum Q) := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical Q
  let hQ_equiv : Q ≃ₐ[K] ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n :=
    (((AlgEquiv.quotientBot Q Q).symm.trans
        (Ideal.quotientEquivAlgOfEq Q hn.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi Q n)).restrictScalars K
  have hloc : ∀ 𝔪 : MaximalSpectrum Q,
      ∃ w : ℕ, 1 ≤ w ∧
        Module.finrank K (Q ⧸ 𝔪.asIdeal ^ n) = w * Module.finrank K (Q ⧸ 𝔪.asIdeal) ∧
        ∀ u : Q,
          (LinearMap.mulLeft K (Ideal.Quotient.mk (𝔪.asIdeal ^ n) u)).det =
            (let _ := Ideal.Quotient.field 𝔪.asIdeal
             Algebra.norm K (Ideal.Quotient.mk 𝔪.asIdeal u)) ^ w := by
    intro 𝔪
    let Qm := Q ⧸ 𝔪.asIdeal ^ n
    let Mm : Ideal Qm := 𝔪.asIdeal.map (Ideal.Quotient.mk (𝔪.asIdeal ^ n))
    have hker_le : 𝔪.asIdeal ^ n ≤ 𝔪.asIdeal := by
      rcases n with _ | n
      · exact absurd (by simp at hn) (Ideal.IsMaximal.ne_top 𝔪.isMaximal)
      · exact Ideal.pow_le_self (Nat.succ_ne_zero n)
    let eQ : (Qm ⧸ Mm) ≃ₐ[K] (Q ⧸ 𝔪.asIdeal) :=
      { __ := DoubleQuot.quotQuotEquivQuotOfLE hker_le
        commutes' := fun _ ↦ rfl }
    have hMm_max : Mm.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient Mm).mpr
        (eQ.toRingEquiv.isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔪.asIdeal).mp
          𝔪.isMaximal))
    have hMm_pow : Mm ^ n = ⊥ := by
      rw [← Ideal.map_pow, eq_bot_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
      exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
    let _ : Module.Finite K Qm := Module.Finite.quotient K (𝔪.asIdeal ^ n)
    obtain ⟨w, hw1, hfin, hdet⟩ := det_mulLeft_local_artinian (K := K) Mm hMm_pow
    have _ : Field (Qm ⧸ Mm) := Ideal.Quotient.field Mm
    have _ : Field (Q ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
    refine ⟨w, hw1, ?_, fun u ↦ ?_⟩
    · rw [hfin, eQ.toLinearEquiv.finrank_eq]
    · rw [hdet (Ideal.Quotient.mk (𝔪.asIdeal ^ n) u)]
      congr 1
      exact (Algebra.norm_eq_of_algEquiv eQ _).symm
  choose wm hwm1 hwm_fin hwm_det using hloc
  refine ⟨inferInstance, wm, hwm1, ?_, fun u ↦ ?_⟩
  · have hfr : Module.finrank K Q =
        Module.finrank K (∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n) :=
      hQ_equiv.toLinearEquiv.finrank_eq
    rw [hfr, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun 𝔪 _ ↦ hwm_fin 𝔪
  · have hconj : LinearMap.mulLeft K u =
        (hQ_equiv.symm.toLinearEquiv : (∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n) →ₗ[K] Q) ∘ₗ
          (LinearMap.pi fun 𝔪 ↦
            (LinearMap.mulLeft K (Ideal.Quotient.mk (𝔪.asIdeal ^ n) u)).comp
              (LinearMap.proj 𝔪)) ∘ₗ
          (hQ_equiv.symm.toLinearEquiv.symm :
            Q →ₗ[K] ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n) := by
      ext x
      apply hQ_equiv.injective
      ext 𝔪
      have happ : hQ_equiv (u * x) 𝔪 =
          Ideal.Quotient.mk (𝔪.asIdeal ^ n) u * hQ_equiv x 𝔪 := by
        rw [map_mul]
        rfl
      have hrhs : hQ_equiv
          ((((hQ_equiv.symm.toLinearEquiv :
                (∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n) →ₗ[K] Q) ∘ₗ
              (LinearMap.pi fun 𝔪 ↦
                (LinearMap.mulLeft K (Ideal.Quotient.mk (𝔪.asIdeal ^ n) u)).comp
                  (LinearMap.proj 𝔪)) ∘ₗ
              (hQ_equiv.symm.toLinearEquiv.symm :
                Q →ₗ[K] ∀ 𝔪 : MaximalSpectrum Q, Q ⧸ 𝔪.asIdeal ^ n))) x) 𝔪 =
          Ideal.Quotient.mk (𝔪.asIdeal ^ n) u * hQ_equiv x 𝔪 := by
        change hQ_equiv (hQ_equiv.symm _) 𝔪 = _
        rw [hQ_equiv.apply_symm_apply]
        rfl
      exact happ.trans hrhs.symm
    rw [hconj, LinearMap.det_conj _ hQ_equiv.symm.toLinearEquiv, det_pi_linearMap, norm_prod]
    refine Finset.prod_congr rfl fun 𝔪 _ ↦ ?_
    rw [hwm_det 𝔪 u, norm_pow]
    let _ : Field (Q ⧸ 𝔪.asIdeal) := Ideal.Quotient.field 𝔪.asIdeal
    have _ : Module.Finite K (Q ⧸ 𝔪.asIdeal) := Module.Finite.quotient K _
    have hna := norm_algebraNorm_eq_spectralNorm_pow (K := K) (L := Q ⧸ 𝔪.asIdeal)
      (Ideal.Quotient.mk 𝔪.asIdeal u)
    rw [hna, ← pow_mul, mul_comm]

end ArtinianDeterminantNorm

end AlgebraicGeometry.CurveLelong
