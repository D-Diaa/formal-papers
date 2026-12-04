module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ShilovPoint
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSeparation

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberMultiplicity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection

/-!
# Model Chambert–Loir Measures on Proper Flat Models

Constructs the canonical Chambert–Loir measure `modelMeasureOfModel K h𝒳 ℒs` attached to a
tuple `ℒs : Fin d → InvertibleSheaf 𝒳` on an integral proper flat `Spec K°`-model
`(𝒳, j)` of an integral proper `K`-variety `X` of dimension `d`, by passing to a separating
dominating model.

Proves domination invariance (`modelMeasureOfModel_pullback`), Radon regularity
(`modelMeasureOfModel_regular`), total mass (`modelMeasureOfModel_totalMass`), special-fiber
localization (`modelMeasureOfModel_localization`), permutation invariance, isomorphism
invariance, and multilinear tensor-product additivity.
-/

@[expose] public section

universe u

open CategoryTheory Limits MeasureTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped BigOperators Cardinal ENNReal NNReal Topology

namespace AlgebraicGeometry

section SeparatingMeasure

/-- Berkovich points reducing to maximal top-dimensional points of the special fiber. -/
abbrev topDimReductionSet (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    Set (X.BerkovichAnalytification K) :=
  {p : X.BerkovichAnalytification K |
    Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) (reductionCenter h𝒳 p) ∧
    (let _ := (specialFiberResidueFieldHom K 𝒳
      (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (𝒳.residueField (reductionCenter h𝒳 p)) = (X.varietyDim K : Cardinal))}

/-- Integer multiple of a Dirac finite measure. -/
noncomputable def natDirac {α : Type*} [MeasurableSpace α] (n : ℕ) (p : α) :
    FiniteMeasure α :=
  ⟨(n : ℝ≥0∞) • Measure.dirac p, ⟨by simp⟩⟩

@[simp]
theorem coe_natDirac {α : Type*} [MeasurableSpace α] (n : ℕ) (p : α) :
    (natDirac n p : Measure α) = (n : ℝ≥0∞) • Measure.dirac p := rfl

@[simp]
theorem natDirac_zero {α : Type*} [MeasurableSpace α] (p : α) :
    natDirac 0 p = 0 := by
  apply FiniteMeasure.toMeasure_injective
  simp [coe_natDirac]

private lemma natDirac_add {α : Type*} [MeasurableSpace α] (a b : ℕ) (p : α) :
    natDirac (a + b) p = natDirac a p + natDirac b p := by
  apply FiniteMeasure.toMeasure_injective
  simp [coe_natDirac, add_smul]

private lemma natDirac_mul {α : Type*} [MeasurableSpace α] (a b : ℕ) (p : α) :
    natDirac (a * b) p = (a : ℝ≥0) • natDirac b p := by
  apply FiniteMeasure.toMeasure_injective
  ext s _
  simp [coe_natDirac, FiniteMeasure.toMeasure_smul, ENNReal.smul_def, mul_assoc]

private lemma coe_finset_sum_finiteMeasure {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → FiniteMeasure α) :
    ((∑ i ∈ S, f i : FiniteMeasure α) : Measure α) = ∑ i ∈ S, (f i : Measure α) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hadd : (((f a + ∑ i ∈ s, f i : FiniteMeasure α)) : Measure α) =
        (f a : Measure α) + ((∑ i ∈ s, f i : FiniteMeasure α) : Measure α) := rfl
    rw [hadd, ih]

private lemma coe_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → FiniteMeasure α) (A : Set α) :
    ((∑ i ∈ S, f i : FiniteMeasure α) : Measure α) A =
      ∑ i ∈ S, (f i : Measure α) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hadd : (((f a + ∑ i ∈ s, f i : FiniteMeasure α)) : Measure α) =
        (f a : Measure α) + ((∑ i ∈ s, f i : FiniteMeasure α) : Measure α) := rfl
    rw [hadd, add_apply, ih]

private lemma sum_natDirac {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (c : ι → ℕ) (p : α) :
    ∑ i ∈ S, natDirac (c i) p = natDirac (∑ i ∈ S, c i) p := by
  apply FiniteMeasure.toMeasure_injective
  rw [coe_finset_sum_finiteMeasure, coe_natDirac]
  simp_rw [coe_natDirac]
  rw [← Finset.sum_smul, Nat.cast_sum]

private lemma finiteMeasure_nsmul_dirac_regular {α : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [BorelSpace α] {ι : Type*} (S : Finset ι) (c : ι → ℕ)
    (p : ι → α) :
    ((∑ i ∈ S, natDirac (c i) (p i) : FiniteMeasure α) : Measure α).Regular := by
  classical
  let ν : Measure α := ((∑ i ∈ S, natDirac (c i) (p i) : FiniteMeasure α) : Measure α)
  have hν_eq : ν = ∑ i ∈ S, ((c i : ℝ≥0∞) • Measure.dirac (p i)) := by
    dsimp only [ν]
    rw [coe_finset_sum_finiteMeasure]
    exact Finset.sum_congr rfl fun i _ ↦ coe_natDirac (c i) (p i)
  have hν_apply : ∀ A : Set α,
      ν A = ∑ i ∈ S, if p i ∈ A then (c i : ℝ≥0∞) else 0 := by
    intro A
    rw [hν_eq]
    clear hν_eq ν
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih, smul_apply,
        smul_eq_mul, Measure.dirac_apply (p a) A]
      by_cases hpa : p a ∈ A
      · simp [hpa]
      · simp [hpa]
  have _ : IsFiniteMeasure ν := inferInstance
  have _ : ν.OuterRegular := ⟨by
    intro A _ r hr
    let Z : Set α := ((S.filter fun i ↦ p i ∉ A) : Set ι).image p
    have hZ_closed : IsClosed Z :=
      ((S.filter fun i ↦ p i ∉ A).finite_toSet.image p).isClosed
    let U : Set α := Zᶜ
    have hU_open : IsOpen U := hZ_closed.isOpen_compl
    have hAU : A ⊆ U := fun x hxA hxZ ↦ by
      rcases hxZ with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2 hxA
    have hU_eq : ν U = ν A := by
      rw [hν_apply U, hν_apply A]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hpi : p i ∈ A
      · have hpiU : p i ∈ U := hAU hpi
        simp [hpi, hpiU]
      · have hpiZ : p i ∈ Z :=
          ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, hpi⟩), rfl⟩
        have hpiU : p i ∉ U := fun h ↦ h hpiZ
        simp [hpi, hpiU]
    exact ⟨U, hAU, hU_open, hU_eq ▸ hr⟩⟩
  exact ⟨by
    intro U hU r hr
    let F := S.filter fun i ↦ p i ∈ U
    let K : Set α := (F : Set ι).image p
    have hK_fin : K.Finite := F.finite_toSet.image p
    have hK_comp : IsCompact K := hK_fin.isCompact
    have hK_sub : K ⊆ U := by
      rintro x ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hK_eq : ν K = ν U := by
      rw [hν_apply K, hν_apply U]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      by_cases hpi : p i ∈ U
      · have hpiK : p i ∈ K :=
          ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, hpi⟩), rfl⟩
        simp [hpi, hpiK]
      · have hpiK : p i ∉ K := fun hmem ↦ hpi (hK_sub hmem)
        simp [hpi, hpiK]
    exact ⟨K, hK_sub, hK_comp, hK_eq ▸ hr⟩⟩

/-- Point-mass contribution of a special-fiber point `ξ'` to `separatingModelMeasure`. -/
noncomputable def separatingPtTerm (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳')
    (ξ' : 𝒳') : FiniteMeasure (X.BerkovichAnalytification K) := by
  classical
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  exact if hξ' : (𝒳' ↘ Spec (.of R)) ξ' = IsLocalRing.closedPoint R then
    if htr' : (let _ := (specialFiberResidueFieldHom K 𝒳' hξ').toAlgebra
        Algebra.trdeg κ (𝒳'.residueField ξ') = (X.varietyDim K : Cardinal)) then
      natDirac
        ((𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ' *
          (specialFiberPtSnapper K 𝒳' hξ' (X.varietyDim K) ℒs').toNat)
        (exists_shilovPoint_of_trdeg_eq h𝒳' hξ' htr').choose
    else 0
  else 0

/-- Chambert–Loir measure on a separating dominating model. -/
noncomputable def separatingModelMeasure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳') :
    FiniteMeasure (X.BerkovichAnalytification K) :=
  let _ := h𝒳'.isProper_model
  ∑ ξ' ∈ (finite_maximal_specialFiber K 𝒳').toFinset, separatingPtTerm K h𝒳' ℒs' ξ'

private lemma separatingPtTerm_congr_iso (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳'] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    {ℒs₁ ℒs₂ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳'}
    (e : ∀ i, ℒs₁ i ≅ ℒs₂ i) (ξ' : 𝒳') :
    separatingPtTerm K h𝒳' ℒs₁ ξ' = separatingPtTerm K h𝒳' ℒs₂ ξ' := by
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  dsimp only [separatingPtTerm]
  split_ifs with hξ' htr'
  · obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, _⟩ :=
      exists_integral_specialFiber_component K 𝒳' hξ'
    have hsnap : specialFiberPtSnapper K 𝒳' hξ' (X.varietyDim K) ℒs₁ =
        specialFiberPtSnapper K 𝒳' hξ' (X.varietyDim K) ℒs₂ := by
      rw [specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl ℒs₁,
        specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl ℒs₂]
      exact (snapperIntersection_congr_iso κ fun i ↦
        (InvertibleSheaf.pullback ιV).mapIso (e i)).symm
    rw [hsnap]
  · rfl
  · rfl

private lemma separatingModelMeasure_congr_iso (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳'] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    {ℒs₁ ℒs₂ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳'}
    (e : ∀ i, ℒs₁ i ≅ ℒs₂ i) :
    separatingModelMeasure K h𝒳' ℒs₁ = separatingModelMeasure K h𝒳' ℒs₂ :=
  Finset.sum_congr rfl fun ξ' _ ↦ separatingPtTerm_congr_iso K h𝒳' e ξ'

private lemma specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 𝒴 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒴] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j𝒳 : X ⟶ 𝒳} {j𝒴 : X ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j𝒳) (h𝒴 : IsProperFlatModelOver K X 𝒴 j𝒴)
    (ψ : 𝒴 ⟶ 𝒳) (hψ_over : ψ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    {η : 𝒴} (hη : (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (ψ η) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField (ψ η)) < (X.varietyDim K : Cardinal))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let _ := h𝒴.isProper_model
    specialFiberPtSnapper K 𝒴 hη (X.varietyDim K)
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i)) = 0 := by
  let _ := h𝒳.isProper_model
  let _ := h𝒴.isProper_model
  let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
  let d := X.varietyDim K
  obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
    exists_integral_specialFiber_component K 𝒴 hη
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξ
  obtain ⟨g, _, _, hsq, _⟩ := exists_lift_specialFiber_component_sf
    ψ hψ_over ιV ιW hfacV hfacW hgenV hgenW rfl
  have hW_le : W.varietyDim κ ≤ d := by
    let _ := (specialFiberResidueFieldHom K 𝒴 hη).toAlgebra
    exact Nat.cast_le.mp (htrW.trans_le (trdeg_residueField_le_varietyDim_of_model K h𝒴 hη))
  have hV_lt : V.varietyDim κ < d := by
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    exact Nat.cast_lt.mp (htrV.trans_lt htr_lt)
  have hcomp_W : ∀ i,
      (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ).obj (ℒs i)) ≅
        (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj (ℒs i)) :=
    fun i ↦
      let eM := ((Scheme.Modules.pullbackComp ιW ψ).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackCongr hsq.symm).app (ℒs i).obj) ≪≫
        ((Scheme.Modules.pullbackComp g ιV).app (ℒs i).obj).symm
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
  have hsp := specialFiberPtSnapper_eq h𝒴 hη ιW hpropW hfacW hgenW le_rfl
    (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))
  exact hsp.trans ((snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm).trans
    (snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt κ g hW_le hV_lt _))

private lemma trdeg_congr_sf {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {a b : 𝒳} (hab : a = b)
    (ha : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) a =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hb : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) b =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {c : Cardinal}
    (h : let _ := (specialFiberResidueFieldHom K 𝒳 ha).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField a) = c) :
    let _ := (specialFiberResidueFieldHom K 𝒳 hb).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField b) = c := by
  subst hab; exact h

private lemma trdeg_lt_congr_sf {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {a b : 𝒳} (hab : a = b)
    (ha : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) a =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hb : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) b =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    {c : Cardinal}
    (h : let _ := (specialFiberResidueFieldHom K 𝒳 ha).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField a) < c) :
    let _ := (specialFiberResidueFieldHom K 𝒳 hb).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField b) < c := by
  subst hab; exact h

private lemma functionFieldDegree_id_sf (X : Scheme.{u}) [IsIntegral X] :
    SchemeWeilDivisor.functionFieldDegree (𝟙 X) = 1 := by
  rw [SchemeWeilDivisor.functionFieldDegree_def]
  have htop : (𝟙 X : X ⟶ X).functionFieldMap.hom.fieldRange = ⊤ := by
    ext x
    simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
    refine ⟨x, ?_⟩
    change (𝟙 X : X ⟶ X).functionFieldMap x = x
    rw [Scheme.Hom.functionFieldMap_id]; rfl
  let eL : X.functionField ≃ₗ[(𝟙 X : X ⟶ X).functionFieldMap.hom.fieldRange]
      (𝟙 X : X ⟶ X).functionFieldMap.hom.fieldRange :=
    { toFun := fun x ↦ ⟨x, htop.symm ▸ trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [eL.finrank_eq, Module.finrank_self]

private lemma separatingModelMeasure_dom {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳₁ 𝒳₂ : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳₁] [IsIntegral 𝒳₂]
    [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒳₂ : IsProperFlatModelOver K X 𝒳₂ j₂)
    (ψ₁ : 𝒳₁ ⟶ 𝒳)
    (hψ₁_over : ψ₁ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) (hj₁ : j₁ ≫ ψ₁ = j)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳))
    (ψ₂ : 𝒳₂ ⟶ 𝒳₁)
    (hψ₂_over : ψ₂ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K))) (hj₂ : j₂ ≫ ψ₂ = j₁)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    separatingModelMeasure K h𝒳₂
        (fun i ↦ (InvertibleSheaf.pullback (ψ₂ ≫ ψ₁)).obj (ℒs i)) =
      separatingModelMeasure K h𝒳₁
        (fun i ↦ (InvertibleSheaf.pullback ψ₁).obj (ℒs i)) := by
  classical
  let _ := h𝒳.isProper_model
  let _ := h𝒳₁.isProper_model
  let _ := h𝒳₂.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let p𝒳₁ : 𝒳₁ ⟶ Spec (.of R) := 𝒳₁ ↘ Spec (.of R)
  let p𝒳₂ : 𝒳₂ ⟶ Spec (.of R) := 𝒳₂ ↘ Spec (.of R)
  let ℒs₁ : Fin d → InvertibleSheaf 𝒳₁ :=
    fun i ↦ (InvertibleSheaf.pullback ψ₁).obj (ℒs i)
  let ℒs₂ : Fin d → InvertibleSheaf 𝒳₂ :=
    fun i ↦ (InvertibleSheaf.pullback ψ₂).obj (ℒs₁ i)
  have hcomp_iso : ∀ i,
      (InvertibleSheaf.pullback (ψ₂ ≫ ψ₁)).obj (ℒs i) ≅ ℒs₂ i := fun i ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳₂)
      ((Scheme.Modules.pullbackComp ψ₂ ψ₁).app (ℒs i).obj).symm
  rw [separatingModelMeasure_congr_iso K h𝒳₂ hcomp_iso]
  let M₁ := (finite_maximal_specialFiber K 𝒳₁).toFinset
  let M₂ := (finite_maximal_specialFiber K 𝒳₂).toFinset
  let topAt₁ (ξ₁ : 𝒳₁) : Prop :=
    ∃ hξ₁ : p𝒳₁ ξ₁ = IsLocalRing.closedPoint R,
      (let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁).toAlgebra
       Algebra.trdeg κ (𝒳₁.residueField ξ₁) = (d : Cardinal))
  let topAt (ξ : 𝒳) : Prop :=
    ∃ hξ : p𝒳 ξ = IsLocalRing.closedPoint R,
      (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
       Algebra.trdeg κ (𝒳.residueField ξ) = (d : Cardinal))
  let M₁_top := M₁.filter fun ξ₁ ↦ topAt₁ ξ₁ ∧ topAt (ψ₁ ξ₁)
  let M₂_top := M₂.filter fun ξ₂ ↦ topAt₁ (ψ₂ ξ₂) ∧ topAt (ψ₁ (ψ₂ ξ₂))
  have hsum₁ : separatingModelMeasure K h𝒳₁ ℒs₁ =
      ∑ ξ₁ ∈ M₁_top, separatingPtTerm K h𝒳₁ ℒs₁ ξ₁ := by
    rw [separatingModelMeasure,
      ← Finset.sum_subset
        (Finset.filter_subset (fun ξ₁ ↦ topAt₁ ξ₁ ∧ topAt (ψ₁ ξ₁)) M₁)]
    intro ξ₁ hξ₁ hnot
    have hξ₁s : p𝒳₁ ξ₁ = IsLocalRing.closedPoint R :=
      ((finite_maximal_specialFiber K 𝒳₁).mem_toFinset.mp hξ₁).1
    dsimp only [separatingPtTerm]
    rw [dite_eq_left hξ₁s]
    split_ifs with htr1
    · have hξs : p𝒳 (ψ₁ ξ₁) = IsLocalRing.closedPoint R := by
        change (ψ₁ ≫ p𝒳) ξ₁ = IsLocalRing.closedPoint R
        rw [hψ₁_over]; exact hξ₁s
      have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
          Algebra.trdeg κ (𝒳.residueField (ψ₁ ξ₁)) < (d : Cardinal) := by
        refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs)
          fun heq ↦ ?_
        exact hnot (Finset.mem_filter.mpr ⟨hξ₁, ⟨hξ₁s, htr1⟩, hξs, heq⟩)
      rw [specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳 h𝒳₁ ψ₁ hψ₁_over
        hξ₁s hξs htr_lt ℒs, Int.toNat_zero, mul_zero, natDirac_zero]
    · rfl
  have hsum₂ : separatingModelMeasure K h𝒳₂ ℒs₂ =
      ∑ ξ₂ ∈ M₂_top, separatingPtTerm K h𝒳₂ ℒs₂ ξ₂ := by
    rw [separatingModelMeasure,
      ← Finset.sum_subset
        (Finset.filter_subset
          (fun ξ₂ ↦ topAt₁ (ψ₂ ξ₂) ∧ topAt (ψ₁ (ψ₂ ξ₂))) M₂)]
    intro ξ₂ hξ₂ hnot
    have hξ₂s : p𝒳₂ ξ₂ = IsLocalRing.closedPoint R :=
      ((finite_maximal_specialFiber K 𝒳₂).mem_toFinset.mp hξ₂).1
    dsimp only [separatingPtTerm]
    rw [dite_eq_left hξ₂s]
    split_ifs with htr2
    · have hξ₁s : p𝒳₁ (ψ₂ ξ₂) = IsLocalRing.closedPoint R := by
        change (ψ₂ ≫ p𝒳₁) ξ₂ = IsLocalRing.closedPoint R
        rw [hψ₂_over]; exact hξ₂s
      have hξs : p𝒳 (ψ₁ (ψ₂ ξ₂)) = IsLocalRing.closedPoint R := by
        change (ψ₁ ≫ p𝒳) (ψ₂ ξ₂) = IsLocalRing.closedPoint R
        rw [hψ₁_over]; exact hξ₁s
      by_cases htr1 : let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁s).toAlgebra
          Algebra.trdeg κ (𝒳₁.residueField (ψ₂ ξ₂)) = (d : Cardinal)
      · have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
            Algebra.trdeg κ (𝒳.residueField (ψ₁ (ψ₂ ξ₂))) < (d : Cardinal) := by
          refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs)
            fun heq ↦ ?_
          exact hnot (Finset.mem_filter.mpr ⟨hξ₂, ⟨hξ₁s, htr1⟩, hξs, heq⟩)
        obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, _⟩ :=
          exists_integral_specialFiber_component K 𝒳₂ hξ₂s
        have hsnap_eq : specialFiberPtSnapper K 𝒳₂ hξ₂s d ℒs₂ =
            specialFiberPtSnapper K 𝒳₂ hξ₂s d
              (fun i ↦ (InvertibleSheaf.pullback (ψ₂ ≫ ψ₁)).obj (ℒs i)) := by
          rw [specialFiberPtSnapper_eq h𝒳₂ hξ₂s ιW hpropW hfacW hgenW le_rfl ℒs₂,
            specialFiberPtSnapper_eq h𝒳₂ hξ₂s ιW hpropW hfacW hgenW le_rfl _]
          exact snapperIntersection_congr_iso κ fun i ↦
            (InvertibleSheaf.pullback ιW).mapIso (hcomp_iso i)
        rw [hsnap_eq, specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳 h𝒳₂
          (ψ₂ ≫ ψ₁) (by rw [Category.assoc, hψ₁_over, hψ₂_over]) hξ₂s hξs
          htr_lt ℒs, Int.toNat_zero, mul_zero, natDirac_zero]
      · have htr1_lt : let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁s).toAlgebra
            Algebra.trdeg κ (𝒳₁.residueField (ψ₂ ξ₂)) < (d : Cardinal) :=
          lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳₁ hξ₁s) htr1
        rw [specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳₁ h𝒳₂ ψ₂
          hψ₂_over hξ₂s hξ₁s htr1_lt ℒs₁, Int.toNat_zero, mul_zero, natDirac_zero]
    · rfl
  rw [hsum₁, hsum₂]
  have hmaps : ∀ ξ₂ ∈ M₂_top, ψ₂ ξ₂ ∈ M₁_top := fun ξ₂ hξ₂ ↦ by
    obtain ⟨_, ⟨hξ₁s, htr1⟩, hξs, htr⟩ := Finset.mem_filter.mp hξ₂
    refine Finset.mem_filter.mpr ⟨?_, ⟨hξ₁s, htr1⟩, hξs, htr⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hξ₁s, maximal_of_trdeg_eq_varietyDim h𝒳₁ hξ₁s htr1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ξ₁ hξ₁ ↦ ?_
  obtain ⟨_, ⟨hξ₁s, htr1⟩, hξs, htr⟩ := Finset.mem_filter.mp hξ₁
  have hpre := GraphCompactification.preimage_maximal_and_finite K (𝟙 X) rfl h𝒳₁ h𝒳₂
    ψ₂ hψ₂_over (by rw [Category.id_comp]; exact hj₂) hξ₁s htr1
  have hdeg_mult :=
    FiberMultiplicity.sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul K (𝟙 X) rfl
      h𝒳₁ h𝒳₂ ψ₂ hψ₂_over (by rw [Category.id_comp]; exact hj₂) hξ₁s htr1
  let _ : Fintype (ψ₂ ⁻¹' {ξ₁}) := hdeg_mult.1.fintype
  have hfib_eq : {ξ₂ ∈ M₂_top | ψ₂ ξ₂ = ξ₁} = hdeg_mult.1.toFinset := by
    ext ξ₂
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff, M₂_top, M₂]
    constructor
    · rintro ⟨_, rfl⟩; exact rfl
    · rintro rfl
      obtain ⟨hξ₂s, hmax₂, _⟩ := hpre.2.2 ξ₂ rfl
      exact ⟨⟨⟨hξ₂s, hmax₂⟩, ⟨hξ₁s, htr1⟩, hξs, htr⟩, rfl⟩
  rw [hfib_eq]
  obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳₁ hξ₁s
  have hVdim : V.varietyDim κ = d := by
    let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁s).toAlgebra
    exact Nat.cast_injective (htrV.trans htr1)
  let p₁ := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s htr1).choose
  have hp₁_spec := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s htr1).choose_spec
  have hp₁_mem : p₁ ∈ topDimReductionSet K h𝒳 := by
    have hred₁ : reductionCenter h𝒳 p₁ = ψ₁ ξ₁ := by
      have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳₁)
        ψ₁ hψ₁_over hj₁ p₁
      rw [hp₁_spec.2] at h; exact h.symm
    refine ⟨hred₁ ▸ maximal_of_trdeg_eq_varietyDim h𝒳 hξs htr,
      trdeg_congr_sf 𝒳 hred₁.symm hξs (reductionCenter_over_eq_closedPoint h𝒳 p₁) htr⟩
  have hterm : ∀ ξ₂ ∈ hdeg_mult.1.toFinset, separatingPtTerm K h𝒳₂ ℒs₂ ξ₂ =
      natDirac
        (p𝒳₂.fiberMultiplicity ξ₂ *
          Module.finrank (ψ₂.residueFieldMap ξ₂).hom.fieldRange (𝒳₂.residueField ξ₂) *
          (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁).toNat)
        p₁ := fun ξ₂ hξ₂ ↦ by
    have hξ₂_pre : ψ₂ ξ₂ = ξ₁ := hdeg_mult.1.mem_toFinset.mp hξ₂
    obtain ⟨hξ₂s, _, htr₂⟩ := hpre.2.2 ξ₂ hξ₂_pre
    dsimp only [separatingPtTerm]
    rw [dite_eq_left hξ₂s, dite_eq_left htr₂]
    let p₂ := (exists_shilovPoint_of_trdeg_eq h𝒳₂ hξ₂s htr₂).choose
    have hp₂_spec := (exists_shilovPoint_of_trdeg_eq h𝒳₂ hξ₂s htr₂).choose_spec
    have hp₂_red₁ : reductionCenter h𝒳₁ p₂ = ξ₁ := by
      have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳₁) (h𝒳' := h𝒳₂)
        ψ₂ hψ₂_over hj₂ p₂
      rw [hp₂_spec.2, hξ₂_pre] at h; exact h.symm
    have hp₂_mem : p₂ ∈ topDimReductionSet K h𝒳 := by
      have hred₂ : reductionCenter h𝒳 p₂ = ψ₁ ξ₁ := by
        have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳₁)
          ψ₁ hψ₁_over hj₁ p₂
        rw [hp₂_red₁] at h; exact h.symm
      refine ⟨hred₂ ▸ maximal_of_trdeg_eq_varietyDim h𝒳 hξs htr,
        trdeg_congr_sf 𝒳 hred₂.symm hξs
          (reductionCenter_over_eq_closedPoint h𝒳 p₂) htr⟩
    have hp_eq : p₂ = p₁ := hInj hp₂_mem hp₁_mem (hp₂_red₁.trans hp₁_spec.2.symm)
    obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
      exists_integral_specialFiber_component K 𝒳₂ hξ₂s
    have hWdim : W.varietyDim κ = d := by
      let _ := (specialFiberResidueFieldHom K 𝒳₂ hξ₂s).toAlgebra
      exact Nat.cast_injective (htrW.trans htr₂)
    obtain ⟨g, _, hdom_g, hsq, hdeg_g⟩ := exists_lift_specialFiber_component_sf
      ψ₂ hψ₂_over ιV ιW hfacV hfacW hgenV hgenW hξ₂_pre
    have hcomp_W : ∀ i,
        (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ₂).obj (ℒs₁ i)) ≅
          (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj (ℒs₁ i)) :=
      fun i ↦
        let eM := ((Scheme.Modules.pullbackComp ιW ψ₂).app (ℒs₁ i).obj) ≪≫
          ((Scheme.Modules.pullbackCongr hsq.symm).app (ℒs₁ i).obj) ≪≫
          ((Scheme.Modules.pullbackComp g ιV).app (ℒs₁ i).obj).symm
        ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
    have hsnap_eq : specialFiberPtSnapper K 𝒳₂ hξ₂s d ℒs₂ =
        (Module.finrank (ψ₂.residueFieldMap ξ₂).hom.fieldRange (𝒳₂.residueField ξ₂) :
            ℤ) *
          specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁ := by
      rw [specialFiberPtSnapper_eq h𝒳₂ hξ₂s ιW hpropW hfacW hgenW le_rfl _,
        snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm,
        snapperIntersection_pullback_eq_degree_mul κ g hWdim hVdim, hdeg_g,
        ← specialFiberPtSnapper_eq h𝒳₁ hξ₁s ιV hpropV hfacV hgenV le_rfl ℒs₁]
    have htoNat :
        (specialFiberPtSnapper K 𝒳₂ hξ₂s d ℒs₂).toNat =
          Module.finrank (ψ₂.residueFieldMap ξ₂).hom.fieldRange (𝒳₂.residueField ξ₂) *
            (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁).toNat := by
      set k :=
        Module.finrank (ψ₂.residueFieldMap ξ₂).hom.fieldRange (𝒳₂.residueField ξ₂)
      set s := specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁
      rw [hsnap_eq]
      rcases le_or_gt 0 s with hs | hs
      · zify [Int.toNat_of_nonneg hs, Int.toNat_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hs)]
      · have hk0 : (k : ℤ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hs.le
        rw [Int.toNat_of_nonpos hk0, Int.toNat_of_nonpos hs.le, mul_zero]
    change natDirac _ p₂ = _
    rw [hp_eq, htoNat, mul_assoc]
  rw [Finset.sum_congr rfl hterm, sum_natDirac]
  have hsum_nat : (∑ ξ₂ ∈ hdeg_mult.1.toFinset,
      p𝒳₂.fiberMultiplicity ξ₂ *
        Module.finrank (ψ₂.residueFieldMap ξ₂).hom.fieldRange (𝒳₂.residueField ξ₂) *
        (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁).toNat) =
      p𝒳₁.fiberMultiplicity ξ₁ *
        (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁).toNat := by
    rw [← Finset.sum_mul]
    congr 1
    have h1 := hdeg_mult.2
    rw [functionFieldDegree_id_sf X, one_mul] at h1
    rw [← Finset.sum_coe_sort hdeg_mult.1.toFinset]
    exact (Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun _ ↦ hdeg_mult.1.mem_toFinset) _ _ fun _ ↦ rfl).trans h1
  rw [hsum_nat]
  dsimp only [separatingPtTerm]
  rw [dite_eq_left hξ₁s, dite_eq_left htr1]

private lemma ext_of_comp_model_eq {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳']
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    {f g : 𝒳' ⟶ 𝒳} (h : j' ≫ f = j' ≫ g) : f = g := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let _ : 𝒳.IsSeparated := Scheme.IsSeparated.of_isSeparated
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  let _ : IsOpenImmersion j' := isOpenImmersion_of_isProperFlatModelOver K h𝒳'
  let _ : IsDominant j' := inferInstance
  exact AlgebraicGeometry.ext_of_isDominant j' h

private lemma separatingModelMeasure_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳₁ 𝒳₂ : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳₁] [IsIntegral 𝒳₂]
    [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒳₂ : IsProperFlatModelOver K X 𝒳₂ j₂)
    (ψ₁ : 𝒳₁ ⟶ 𝒳)
    (hψ₁_over : ψ₁ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) (hj₁ : j₁ ≫ ψ₁ = j)
    (hInj₁ : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳))
    (ψ₂ : 𝒳₂ ⟶ 𝒳)
    (hψ₂_over : ψ₂ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K))) (hj₂ : j₂ ≫ ψ₂ = j)
    (hInj₂ : Set.InjOn (reductionCenter h𝒳₂) (topDimReductionSet K h𝒳))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    separatingModelMeasure K h𝒳₁
        (fun i ↦ (InvertibleSheaf.pullback ψ₁).obj (ℒs i)) =
      separatingModelMeasure K h𝒳₂
        (fun i ↦ (InvertibleSheaf.pullback ψ₂).obj (ℒs i)) := by
  obtain ⟨𝒳', _, _, j', h𝒳', π₂, π₁, _, _, hover₂, hover₁, hj₂', hj₁'⟩ :=
    exists_dominating_integral_model_of_models K (𝟙 X) h𝒳₁ h𝒳₂
  have hj₁'' : j' ≫ π₁ = j₁ := by simpa [Category.id_comp] using hj₁'
  have hj₂'' : j' ≫ π₂ = j₂ := by simpa [Category.id_comp] using hj₂'
  have hdom₁ := separatingModelMeasure_dom h𝒳 h𝒳₁ h𝒳' ψ₁ hψ₁_over hj₁ hInj₁
    π₁ hover₁ hj₁'' ℒs
  have hdom₂ := separatingModelMeasure_dom h𝒳 h𝒳₂ h𝒳' ψ₂ hψ₂_over hj₂ hInj₂
    π₂ hover₂ hj₂'' ℒs
  have hpi_eq : π₁ ≫ ψ₁ = π₂ ≫ ψ₂ :=
    ext_of_comp_model_eq h𝒳 h𝒳' (by
      rw [← Category.assoc, hj₁'', hj₁, ← Category.assoc, hj₂'', hj₂])
  have heq_pb : ∀ i,
      (InvertibleSheaf.pullback (π₁ ≫ ψ₁)).obj (ℒs i) ≅
        (InvertibleSheaf.pullback (π₂ ≫ ψ₂)).obj (ℒs i) := fun i ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳')
      ((Scheme.Modules.pullbackCongr hpi_eq).app (ℒs i).obj)
  have hcongr := separatingModelMeasure_congr_iso K h𝒳' heq_pb
  exact hdom₁.symm.trans (hcongr.trans hdom₂)

end SeparatingMeasure

section ModelMeasureDef

/-- The canonical finite positive Borel measure on `X^{\mathrm{an}}` attached to an integral
proper flat model `(𝒳, j)` and a `d`-tuple of invertible sheaves
`ℒs : Fin d → InvertibleSheaf 𝒳`, constructed by passing to a separating dominating model. -/
noncomputable def modelMeasureOfModel (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    FiniteMeasure (X.BerkovichAnalytification K) :=
  let hfin := finite_topDim_reduction_points h𝒳
  let hsep := exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳) hfin.1 hfin.2
  let _ := hsep.choose_spec.choose
  let _ := hsep.choose_spec.choose_spec.choose
  let h𝒳' := hsep.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let π := hsep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  separatingModelMeasure K h𝒳' (fun i ↦ (InvertibleSheaf.pullback π).obj (ℒs i))

/-- On any integral dominating model `(𝒳₁, j₁, ψ₁)` separating the top-dimensional
reduction points of `𝒳`, `modelMeasureOfModel K h𝒳 ℒs` agrees with
`separatingModelMeasure`. -/
theorem modelMeasureOfModel_eq_separatingModelMeasure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳₁ : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳₁] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j₁ : X ⟶ 𝒳₁}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (ψ₁ : 𝒳₁ ⟶ 𝒳)
    (hψ₁_over : ψ₁ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) (hj₁ : j₁ ≫ ψ₁ = j)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    modelMeasureOfModel K h𝒳 ℒs =
      separatingModelMeasure K h𝒳₁
        (fun i ↦ (InvertibleSheaf.pullback ψ₁).obj (ℒs i)) := by
  let hfin := finite_topDim_reduction_points h𝒳
  let hsep := exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳) hfin.1 hfin.2
  let _ := hsep.choose_spec.choose
  let _ := hsep.choose_spec.choose_spec.choose
  let h𝒳' := hsep.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let π := hsep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := hsep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact separatingModelMeasure_eq h𝒳 h𝒳' h𝒳₁ π hspec.2.1 hspec.2.2.1 hspec.2.2.2
    ψ₁ hψ₁_over hj₁ hInj ℒs

/-- **Domination Invariance**: pulling back `ℒs` along a `K°`-morphism `ψ : 𝒳₁ ⟶ 𝒳`
between integral proper flat models preserves `modelMeasureOfModel`. -/
theorem modelMeasureOfModel_pullback (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳₁ : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳₁] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j₁ : X ⟶ 𝒳₁}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (ψ : 𝒳₁ ⟶ 𝒳)
    (_hψ_over : ψ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) (hj₁ : j₁ ≫ ψ = j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    modelMeasureOfModel K h𝒳₁ (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i)) =
      modelMeasureOfModel K h𝒳 ℒs := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  obtain ⟨𝒳₁', _, _, j₁', h𝒳₁', π₁, _, hπ₁_over, hπ₁_comm, hInj₁⟩ :=
    exists_separating_integral_model K h𝒳₁ (topDimReductionSet K h𝒳₁)
      (finite_topDim_reduction_points h𝒳₁).1 (finite_topDim_reduction_points h𝒳₁).2
  obtain ⟨𝒳₂, _, _, j₂, h𝒳₂, π₁', π₀, _, _, hover₁, hover₀, hj₁', hj₀⟩ :=
    exists_dominating_integral_model_of_models K (𝟙 X) h𝒳' h𝒳₁'
  have hj₀' : j₂ ≫ π₀ = j' := by simpa [Category.id_comp] using hj₀
  have hj₁'' : j₂ ≫ π₁' = j₁' := by simpa [Category.id_comp] using hj₁'
  have hdom₀ := separatingModelMeasure_dom h𝒳 h𝒳' h𝒳₂ π hπ_over hπ_comm hInj
    π₀ hover₀ hj₀' ℒs
  have hdom₁ := separatingModelMeasure_dom h𝒳₁ h𝒳₁' h𝒳₂ π₁ hπ₁_over hπ₁_comm
    hInj₁ π₁' hover₁ hj₁'' (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs i))
  have hpi_eq : π₀ ≫ π = (π₁' ≫ π₁) ≫ ψ :=
    ext_of_comp_model_eq h𝒳 h𝒳₂ (by
      rw [← Category.assoc, hj₀', hπ_comm, ← Category.assoc, ← Category.assoc, hj₁'',
        hπ₁_comm, hj₁])
  have heq_pb : ∀ i,
      (InvertibleSheaf.pullback (π₁' ≫ π₁)).obj
          ((InvertibleSheaf.pullback ψ).obj (ℒs i)) ≅
        (InvertibleSheaf.pullback (π₀ ≫ π)).obj (ℒs i) := fun i ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳₂)
      ((Scheme.Modules.pullbackComp (π₁' ≫ π₁) ψ).app (ℒs i).obj ≪≫
        (Scheme.Modules.pullbackCongr hpi_eq.symm).app (ℒs i).obj)
  have hcongr := separatingModelMeasure_congr_iso K h𝒳₂ heq_pb
  rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳₁ h𝒳₁' π₁
      hπ₁_over hπ₁_comm hInj₁,
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj]
  exact hdom₁.symm.trans (hcongr.trans hdom₀)

private lemma separatingModelMeasure_regular {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳') :
    (separatingModelMeasure K h𝒳' ℒs' :
      Measure (X.BerkovichAnalytification K)).Regular := by
  classical
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let S_all := (finite_maximal_specialFiber K 𝒳').toFinset
  let pred (ξ' : 𝒳') : Prop :=
    ∃ hξ' : (𝒳' ↘ Spec (.of R)) ξ' = IsLocalRing.closedPoint R,
      (let _ := (specialFiberResidueFieldHom K 𝒳' hξ').toAlgebra
       Algebra.trdeg κ (𝒳'.residueField ξ') = (X.varietyDim K : Cardinal))
  let S_top := S_all.filter pred
  have hsub_sum : separatingModelMeasure K h𝒳' ℒs' =
      ∑ ξ' ∈ S_top, separatingPtTerm K h𝒳' ℒs' ξ' := by
    rw [separatingModelMeasure, ← Finset.sum_subset (Finset.filter_subset pred S_all)]
    intro ξ' hξ'_mem hnot
    dsimp only [separatingPtTerm]
    split_ifs with hξ' htr'
    · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hξ'_mem, hξ', htr'⟩))
    · rfl
    · rfl
  let c : {ξ' : 𝒳' // ξ' ∈ S_top} → ℕ := fun x ↦
    let hx := (Finset.mem_filter.mp x.2).2
    (𝒳' ↘ Spec (.of R)).fiberMultiplicity x.1 *
      (specialFiberPtSnapper K 𝒳' hx.choose (X.varietyDim K) ℒs').toNat
  let p : {ξ' : 𝒳' // ξ' ∈ S_top} → X.BerkovichAnalytification K := fun x ↦
    let hx := (Finset.mem_filter.mp x.2).2
    (exists_shilovPoint_of_trdeg_eq h𝒳' hx.choose hx.choose_spec).choose
  have hattach :
      (∑ ξ' ∈ S_top, separatingPtTerm K h𝒳' ℒs' ξ') =
        ∑ x ∈ S_top.attach, natDirac (c x) (p x) := by
    rw [← Finset.sum_attach S_top]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := (Finset.mem_filter.mp x.2).2
    dsimp only [separatingPtTerm, c, p]
    rw [dite_eq_left hx.choose, dite_eq_left hx.choose_spec]
  rw [hsub_sum, hattach]
  exact finiteMeasure_nsmul_dirac_regular S_top.attach c p

/-- `modelMeasureOfModel K h𝒳 ℒs` is always Radon regular (`Measure.Regular`). -/
theorem modelMeasureOfModel_regular (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    (modelMeasureOfModel K h𝒳 ℒs : Measure (X.BerkovichAnalytification K)).Regular := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj ℒs]
  exact separatingModelMeasure_regular h𝒳' _

end ModelMeasureDef

section ModelMeasureProperties

private lemma separatingModelMeasure_perm {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳'] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (σ : Equiv.Perm (Fin (X.varietyDim K)))
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳') :
    separatingModelMeasure K h𝒳' (ℒs' ∘ σ) = separatingModelMeasure K h𝒳' ℒs' := by
  let _ := h𝒳'.isProper_model
  refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
  dsimp only [separatingPtTerm]
  split_ifs with hξ' htr'
  · obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, _⟩ :=
      exists_integral_specialFiber_component K 𝒳' hξ'
    have hsnap : specialFiberPtSnapper K 𝒳' hξ' (X.varietyDim K) (ℒs' ∘ σ) =
        specialFiberPtSnapper K 𝒳' hξ' (X.varietyDim K) ℒs' := by
      rw [specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl (ℒs' ∘ σ),
        specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl ℒs']
      exact snapperIntersection_perm _ σ fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs' i)
    rw [hsnap]
  · rfl
  · rfl

/-- **Permutation Invariance** of `modelMeasureOfModel`. -/
theorem modelMeasureOfModel_perm (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (σ : Equiv.Perm (Fin (X.varietyDim K)))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    modelMeasureOfModel K h𝒳 (ℒs ∘ σ) = modelMeasureOfModel K h𝒳 ℒs := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  rw [modelMeasureOfModel_eq_separatingModelMeasure
      K h𝒳 h𝒳' π hπ_over hπ_comm hInj (ℒs ∘ σ),
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj ℒs]
  exact separatingModelMeasure_perm h𝒳' σ fun i ↦ (InvertibleSheaf.pullback π).obj (ℒs i)

/-- **Isomorphism Invariance** of `modelMeasureOfModel`. -/
theorem modelMeasureOfModel_congr_iso (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ℒs₁ ℒs₂ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳}
    (e : ∀ i, ℒs₁ i ≅ ℒs₂ i) :
    modelMeasureOfModel K h𝒳 ℒs₁ = modelMeasureOfModel K h𝒳 ℒs₂ := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  rw [modelMeasureOfModel_eq_separatingModelMeasure
      K h𝒳 h𝒳' π hπ_over hπ_comm hInj ℒs₁,
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj ℒs₂]
  exact separatingModelMeasure_congr_iso K h𝒳' fun i ↦
    (InvertibleSheaf.pullback π).mapIso (e i)

private lemma real_univ_finset_sum {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → FiniteMeasure α) :
    ((∑ i ∈ S, f i : FiniteMeasure α) : Measure α).real Set.univ =
      ∑ i ∈ S, (f i : Measure α).real Set.univ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hadd : (((f a + ∑ i ∈ s, f i : FiniteMeasure α)) : Measure α) =
        (f a : Measure α) + ((∑ i ∈ s, f i : FiniteMeasure α) : Measure α) := rfl
    rw [hadd, measureReal_add_apply, ih]

private lemma real_univ_natDirac {α : Type*} [MeasurableSpace α] (n : ℕ) (p : α) :
    (natDirac n p : Measure α).real Set.univ = (n : ℝ) := by
  rw [coe_natDirac, measureReal_def, smul_apply, smul_eq_mul, Measure.dirac_apply' _
    MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ p), Pi.one_apply, mul_one,
    ENNReal.toReal_natCast]

private lemma separatingModelMeasure_totalMass {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳'] [X.IsProperVarietyOver K]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳')
    (hnef' : ∀ i, IsVerticallyNefOver K 𝒳' (ℒs' i)) :
    ((separatingModelMeasure K h𝒳' ℒs' :
      Measure (X.BerkovichAnalytification K)).real Set.univ) =
      (snapperIntersection K (X.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j').obj (ℒs' i)) : ℝ) := by
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  rw [separatingModelMeasure, real_univ_finset_sum]
  have hterm : ∀ ξ' : (finite_maximal_specialFiber K 𝒳').toFinset,
      (separatingPtTerm K h𝒳' ℒs' ξ'.1 :
          Measure (X.BerkovichAnalytification K)).real Set.univ =
        ((((𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ'.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒳'
            ((finite_maximal_specialFiber K 𝒳').mem_toFinset.mp ξ'.2).1 d ℒs' : ℝ)) := by
    intro ξ'
    have hξ' : (𝒳' ↘ Spec (.of R)) ξ'.1 = IsLocalRing.closedPoint R :=
      ((finite_maximal_specialFiber K 𝒳').mem_toFinset.mp ξ'.2).1
    dsimp only [separatingPtTerm]
    rw [dite_eq_left hξ']
    split_ifs with htr'
    · rw [real_univ_natDirac, Nat.cast_mul]
      have hnn : 0 ≤ specialFiberPtSnapper K 𝒳' hξ' d ℒs' :=
        specialFiberPtSnapper_nonneg_of_isVerticallyNefOver h𝒳' hξ' le_rfl ℒs' hnef'
      have htoNat : ((specialFiberPtSnapper K 𝒳' hξ' d ℒs').toNat : ℝ) =
          (specialFiberPtSnapper K 𝒳' hξ' d ℒs' : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [htoNat]
    · have hlt : let _ := (specialFiberResidueFieldHom K 𝒳' hξ').toAlgebra
          Algebra.trdeg κ (𝒳'.residueField ξ'.1) < (d : Cardinal) :=
        lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳' hξ') htr'
      rw [specialFiberPtSnapper_eq_zero_of_trdeg_lt h𝒳' hξ' le_rfl hlt ℒs', Int.cast_zero,
        mul_zero]
      simp
  rw [← Finset.sum_coe_sort (finite_maximal_specialFiber K 𝒳').toFinset]
  rw [Finset.sum_congr rfl fun ξ' _ ↦ hterm ξ']
  have hsf := snapperIntersection_eq_sum_specialFiber K h𝒳' ℒs'
  have hcast :
      (∑ ξ' : (finite_maximal_specialFiber K 𝒳').toFinset,
        ((𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ'.1 : ℝ) *
          (specialFiberPtSnapper K 𝒳'
            ((finite_maximal_specialFiber K 𝒳').mem_toFinset.mp ξ'.2).1 d ℒs' : ℝ)) =
      ((∑ ξ' : (finite_maximal_specialFiber K 𝒳').toFinset,
        (((𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ'.1 : ℕ) : ℤ) *
          specialFiberPtSnapper K 𝒳'
            ((finite_maximal_specialFiber K 𝒳').mem_toFinset.mp ξ'.2).1
            d ℒs' : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, ← hsf]

/-- **Total Mass Formula**: for vertically nef `ℒs`, the total mass of `modelMeasureOfModel`
equals `snapperIntersection K d (j^* ℒs)`. -/
theorem modelMeasureOfModel_totalMass (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) :
    ((modelMeasureOfModel K h𝒳 ℒs : Measure (X.BerkovichAnalytification K)).real Set.univ) =
      (snapperIntersection K (X.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback j).obj (ℒs i)) : ℝ) := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj ℒs,
    separatingModelMeasure_totalMass h𝒳' _ fun i ↦ (hnef i).pullback π hπ_over]
  have hpb_iso : ∀ i,
      (InvertibleSheaf.pullback j').obj ((InvertibleSheaf.pullback π).obj (ℒs i)) ≅
        (InvertibleSheaf.pullback j).obj (ℒs i) := fun i ↦
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X)
      ((Scheme.Modules.pullbackComp j' π).app (ℒs i).obj ≪≫
        (Scheme.Modules.pullbackCongr hπ_comm).app (ℒs i).obj)
  rw [snapperIntersection_congr_iso K hpb_iso]

private lemma separatingPtTerm_apply_compl_max {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳'] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳)
    (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) (hπ_comm : j' ≫ π = j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (ξ' : 𝒳') :
    (separatingPtTerm K h𝒳' (fun i ↦ (InvertibleSheaf.pullback π).obj (ℒs i)) ξ' :
      Measure (X.BerkovichAnalytification K))
      {p | Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (reductionCenter h𝒳 p))
        (reductionCenter h𝒳 p)}ᶜ = 0 := by
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  let _ := h𝒳.isProper_model
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  dsimp only [separatingPtTerm]
  split_ifs with hξ' htr'
  · have hξs : (𝒳 ↘ Spec (.of R)) (π ξ') = IsLocalRing.closedPoint R := by
      change (π ≫ (𝒳 ↘ Spec (.of R))) ξ' = IsLocalRing.closedPoint R
      rw [hπ_over]; exact hξ'
    by_cases htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
        Algebra.trdeg κ (𝒳.residueField (π ξ')) = (d : Cardinal)
    · let p := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ' htr').choose
      have hp_spec := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ' htr').choose_spec
      have hred : reductionCenter h𝒳 p = π ξ' := by
        have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳')
          π hπ_over hπ_comm p
        rw [hp_spec.2] at h; exact h.symm
      have hmax : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R))
          (reductionCenter h𝒳 p)) (reductionCenter h𝒳 p) := by
        rw [reductionCenter_over_eq_closedPoint h𝒳 p, hred]
        exact maximal_of_trdeg_eq_varietyDim h𝒳 hξs htr
      have hp_not : p ∉ {q | Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z =
          (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 q)) (reductionCenter h𝒳 q)}ᶜ := by
        simpa using hmax
      rw [coe_natDirac, smul_apply, smul_eq_mul, Measure.dirac_apply p _,
        Set.indicator_of_notMem hp_not, mul_zero]
    · have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
          Algebra.trdeg κ (𝒳.residueField (π ξ')) < (d : Cardinal) :=
        lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs) htr
      rw [specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳 h𝒳' π hπ_over hξ'
        hξs htr_lt ℒs, Int.toNat_zero, mul_zero, natDirac_zero]
      simp
  · simp
  · simp

private lemma separatingModelMeasure_real_fiber {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳'] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳)
    (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) (hπ_comm : j' ≫ π = j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i))
    {V : Scheme.{u}}
    [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
    [IsIntegral V] (ι : V ⟶ 𝒳) [IsClosedImmersion ι]
    (hfac : ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
        Spec.map (CommRingCat.ofHom
          (IsLocalRing.residue (NormedField.valuationSubring K)))) :
    ((separatingModelMeasure K h𝒳' (fun i ↦ (InvertibleSheaf.pullback π).obj (ℒs i)) :
      Measure (X.BerkovichAnalytification K)).real
        {p | reductionCenter h𝒳 p = ι (genericPoint V)}) =
      (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
          (ι (genericPoint V)) : ℕ) : ℝ) *
        (snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K))
          (X.varietyDim K) (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) : ℝ) := by
  classical
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  let _ := h𝒳.isProper_model
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let ℒs' : Fin d → InvertibleSheaf 𝒳' :=
    fun i ↦ (InvertibleSheaf.pullback π).obj (ℒs i)
  have hnef' : ∀ i, IsVerticallyNefOver K 𝒳' (ℒs' i) :=
    fun i ↦ (hnef i).pullback π hπ_over
  let ξ : 𝒳 := ι (genericPoint V)
  have hξs : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R := by
    have hcomm := congrArg (fun f : V ⟶ Spec (.of R) ↦ f (genericPoint V)) hfac
    change (𝒳 ↘ Spec (.of R)) ξ = _ at hcomm
    rw [hcomm]
    exact residue_map_pt_eq_closedPoint (V ↘ Spec (.of κ)) (genericPoint V)
  have hpropV : IsProper (V ↘ Spec (.of κ)) := by
    let iκ : Spec (.of κ) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    have _ : IsProper (ι ≫ (𝒳 ↘ Spec (.of R))) := inferInstance
    have _ : IsProper ((V ↘ Spec (.of κ)) ≫ iκ) := hfac ▸ ‹IsProper (ι ≫ _)›
    exact IsProper.of_comp (V ↘ Spec (.of κ)) iκ
  have hsnap_V : snapperIntersection κ d (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) =
      specialFiberPtSnapper K 𝒳 hξs d ℒs :=
    (specialFiberPtSnapper_eq h𝒳 hξs ι hpropV hfac rfl le_rfl ℒs).symm
  rw [hsnap_V]
  have hsum_real :
      (separatingModelMeasure K h𝒳' ℒs' : Measure (X.BerkovichAnalytification K)).real
        {p | reductionCenter h𝒳 p = ξ} =
      ∑ ξ' ∈ (finite_maximal_specialFiber K 𝒳').toFinset,
        (separatingPtTerm K h𝒳' ℒs' ξ' : Measure (X.BerkovichAnalytification K)).real
          {p | reductionCenter h𝒳 p = ξ} := by
    rw [separatingModelMeasure, measureReal_def, coe_finset_sum_apply, ENNReal.toReal_sum]
    · rfl
    · intro ξ' _
      exact measure_ne_top
        (separatingPtTerm K h𝒳' ℒs' ξ' : Measure (X.BerkovichAnalytification K)) _
  rw [hsum_real]
  by_cases htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
      Algebra.trdeg κ (𝒳.residueField ξ) = (d : Cardinal)
  · have hpre := GraphCompactification.preimage_maximal_and_finite K (𝟙 X) rfl h𝒳 h𝒳' π
      hπ_over (by rw [Category.id_comp]; exact hπ_comm) hξs htr
    have hdeg_mult :=
      FiberMultiplicity.sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul K (𝟙 X) rfl
        h𝒳 h𝒳' π hπ_over (by rw [Category.id_comp]; exact hπ_comm) hξs htr
    have hsub : hdeg_mult.1.toFinset ⊆ (finite_maximal_specialFiber K 𝒳').toFinset := by
      intro ξ' hξ'
      rw [Set.Finite.mem_toFinset] at hξ' ⊢
      obtain ⟨hξ's, hmax', _⟩ := hpre.2.2 ξ' hξ'
      exact ⟨hξ's, hmax'⟩
    rw [← Finset.sum_subset hsub]
    · obtain ⟨V₀, _, _, ι₀, _, hprop₀, hfac₀, hgen₀, htr₀⟩ :=
        exists_integral_specialFiber_component K 𝒳 hξs
      have hV₀dim : V₀.varietyDim κ = d := by
        let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
        exact Nat.cast_injective (htr₀.trans htr)
      have hterm : ∀ ξ' ∈ hdeg_mult.1.toFinset,
          (separatingPtTerm K h𝒳' ℒs' ξ' : Measure (X.BerkovichAnalytification K)).real
            {p | reductionCenter h𝒳 p = ξ} =
          (((𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ' *
            Module.finrank (π.residueFieldMap ξ').hom.fieldRange
              (𝒳'.residueField ξ') : ℕ) : ℝ) *
            (specialFiberPtSnapper K 𝒳 hξs d ℒs : ℝ) := fun ξ' hξ' ↦ by
        have hξ'_pre : π ξ' = ξ := hdeg_mult.1.mem_toFinset.mp hξ'
        obtain ⟨hξ's, _, htr'⟩ := hpre.2.2 ξ' hξ'_pre
        dsimp only [separatingPtTerm]
        rw [dite_eq_left hξ's, dite_eq_left htr']
        let p := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ's htr').choose
        have hp_spec := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ's htr').choose_spec
        have hp_mem : p ∈ {p | reductionCenter h𝒳 p = ξ} := by
          have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳')
            π hπ_over hπ_comm p
          rw [hp_spec.2, hξ'_pre] at h
          exact h.symm
        rw [coe_natDirac, measureReal_def, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem hp_mem, mul_one, ENNReal.toReal_natCast]
        obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
          exists_integral_specialFiber_component K 𝒳' hξ's
        have hWdim : W.varietyDim κ = d := by
          let _ := (specialFiberResidueFieldHom K 𝒳' hξ's).toAlgebra
          exact Nat.cast_injective (htrW.trans htr')
        obtain ⟨g, _, _, hsq, hdeg_g⟩ := exists_lift_specialFiber_component_sf
          π hπ_over ι₀ ιW hfac₀ hfacW hgen₀ hgenW hξ'_pre
        have hcomp_W : ∀ i,
            (InvertibleSheaf.pullback ιW).obj (ℒs' i) ≅
              (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ι₀).obj (ℒs i)) :=
          fun i ↦
            let eM := ((Scheme.Modules.pullbackComp ιW π).app (ℒs i).obj) ≪≫
              ((Scheme.Modules.pullbackCongr hsq.symm).app (ℒs i).obj) ≪≫
              ((Scheme.Modules.pullbackComp g ι₀).app (ℒs i).obj).symm
            ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
        have hsnap_eq : specialFiberPtSnapper K 𝒳' hξ's d ℒs' =
            (Module.finrank (π.residueFieldMap ξ').hom.fieldRange
                (𝒳'.residueField ξ') : ℤ) *
              specialFiberPtSnapper K 𝒳 hξs d ℒs := by
          rw [specialFiberPtSnapper_eq h𝒳' hξ's ιW hpropW hfacW hgenW le_rfl ℒs',
            snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm,
            snapperIntersection_pullback_eq_degree_mul κ g hWdim hV₀dim, hdeg_g,
            ← specialFiberPtSnapper_eq h𝒳 hξs ι₀ hprop₀ hfac₀ hgen₀ le_rfl ℒs]
        have hnn : 0 ≤ specialFiberPtSnapper K 𝒳' hξ's d ℒs' :=
          specialFiberPtSnapper_nonneg_of_isVerticallyNefOver h𝒳' hξ's le_rfl ℒs' hnef'
        have htoNat : ((specialFiberPtSnapper K 𝒳' hξ's d ℒs').toNat : ℝ) =
            (specialFiberPtSnapper K 𝒳' hξ's d ℒs' : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        push_cast
        rw [htoNat, hsnap_eq]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      let _ : Fintype (π ⁻¹' {ξ}) := hdeg_mult.1.fintype
      have h1 := hdeg_mult.2
      rw [functionFieldDegree_id_sf X, one_mul] at h1
      have hsum_nat :
          (∑ ξ' ∈ hdeg_mult.1.toFinset,
            (𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ' *
              Module.finrank (π.residueFieldMap ξ').hom.fieldRange (𝒳'.residueField ξ')) =
            (𝒳 ↘ Spec (.of R)).fiberMultiplicity ξ := by
        rw [← Finset.sum_coe_sort hdeg_mult.1.toFinset]
        exact (Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun _ ↦ hdeg_mult.1.mem_toFinset) _ _ fun _ ↦ rfl).trans
          h1
      exact_mod_cast hsum_nat
    · intro ξ' _ hnot
      dsimp only [separatingPtTerm]
      split_ifs with hξ's htr'
      · let p := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ's htr').choose
        have hp_spec := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ's htr').choose_spec
        have hp_not : p ∉ {p | reductionCenter h𝒳 p = ξ} := fun hp_mem ↦ by
          have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳')
            π hπ_over hπ_comm p
          rw [hp_spec.2, hp_mem] at h
          exact hnot (hdeg_mult.1.mem_toFinset.mpr h)
        rw [coe_natDirac, measureReal_def, smul_apply, smul_eq_mul,
          Measure.dirac_apply p _, Set.indicator_of_notMem hp_not, mul_zero,
          ENNReal.toReal_zero]
      · simp
      · simp
  · have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
        Algebra.trdeg κ (𝒳.residueField ξ) < (d : Cardinal) :=
      lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs) htr
    rw [specialFiberPtSnapper_eq_zero_of_trdeg_lt h𝒳 hξs le_rfl htr_lt ℒs, Int.cast_zero,
      mul_zero]
    refine Finset.sum_eq_zero fun ξ' _ ↦ ?_
    dsimp only [separatingPtTerm]
    split_ifs with hξ's htr'
    · let p := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ's htr').choose
      have hp_spec := (exists_shilovPoint_of_trdeg_eq h𝒳' hξ's htr').choose_spec
      by_cases hpre : π ξ' = ξ
      · have hξ's_p : (𝒳 ↘ Spec (.of R)) (π ξ') = IsLocalRing.closedPoint R := by
          change (π ≫ (𝒳 ↘ Spec (.of R))) ξ' = IsLocalRing.closedPoint R
          rw [hπ_over]; exact hξ's
        have htr_lt' : let _ := (specialFiberResidueFieldHom K 𝒳 hξ's_p).toAlgebra
            Algebra.trdeg κ (𝒳.residueField (π ξ')) < (d : Cardinal) :=
          trdeg_lt_congr_sf 𝒳 hpre.symm hξs hξ's_p htr_lt
        rw [specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳 h𝒳' π hπ_over hξ's
          hξ's_p htr_lt' ℒs, Int.toNat_zero, mul_zero, natDirac_zero]
        simp
      · have hp_not : p ∉ {p | reductionCenter h𝒳 p = ξ} := fun hp_mem ↦ by
          have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳')
            π hπ_over hπ_comm p
          rw [hp_spec.2, hp_mem] at h
          exact hpre h
        rw [coe_natDirac, measureReal_def, smul_apply, smul_eq_mul,
          Measure.dirac_apply p _, Set.indicator_of_notMem hp_not, mul_zero,
          ENNReal.toReal_zero]
    · simp
    · simp

/-- **Special-Fiber Localization**: for vertically nef `ℒs`, `modelMeasureOfModel K h𝒳 ℒs`
concentrates on maximal points of the special fiber `𝒳_s` and assigns to every special-fiber
component `V` the exact mass `mult(V, 𝒳_s) · snapperIntersection κ d (ℒs|_V)`. -/
theorem modelMeasureOfModel_localization (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) :
    ((modelMeasureOfModel K h𝒳 ℒs : Measure (X.BerkovichAnalytification K))
      {p | Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (reductionCenter h𝒳 p))
        (reductionCenter h𝒳 p)}ᶜ = 0) ∧
    (∀ (V : Scheme.{u})
      [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
      [IsIntegral V] (ι : V ⟶ 𝒳) [IsClosedImmersion ι],
      ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
          Spec.map (CommRingCat.ofHom
            (IsLocalRing.residue (NormedField.valuationSubring K))) →
      Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (ι (genericPoint V)))
        (ι (genericPoint V)) →
      ((modelMeasureOfModel K h𝒳 ℒs : Measure (X.BerkovichAnalytification K)).real
        {p | reductionCenter h𝒳 p = ι (genericPoint V)}) =
        (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
            (ι (genericPoint V)) : ℕ) : ℝ) *
          (snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K))
            (X.varietyDim K) (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) : ℝ)) := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj ℒs]
  refine ⟨?_, fun V _ _ ι _ hfac _ ↦
    separatingModelMeasure_real_fiber h𝒳 h𝒳' π hπ_over hπ_comm ℒs hnef ι hfac⟩
  rw [separatingModelMeasure, coe_finset_sum_apply]
  exact Finset.sum_eq_zero fun ξ' _ ↦
    separatingPtTerm_apply_compl_max h𝒳 h𝒳' π hπ_over hπ_comm ℒs ξ'

private noncomputable def pbTensorIso {X Y : Scheme.{u}} (φ : Y ⟶ X)
    (L₁ L₂ : InvertibleSheaf X) :
    (InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂) ≅
      ((InvertibleSheaf.pullback φ).obj L₁).tensorProduct
        ((InvertibleSheaf.pullback φ).obj L₂) :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    ((Scheme.Modules.pullback φ).mapIso (ContinuousMetric.tensorObjIso L₁ L₂) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) L₁.obj L₂.obj) ≪≫
      (ContinuousMetric.tensorObjIso
        ((InvertibleSheaf.pullback φ).obj L₁)
        ((InvertibleSheaf.pullback φ).obj L₂)).symm)

private noncomputable def pbUpdateIso {X Y : Scheme.{u}} (φ : Y ⟶ X) {d : ℕ}
    (ℒs : Fin d → InvertibleSheaf X) (i : Fin d) (A : InvertibleSheaf X) (k : Fin d) :
    (InvertibleSheaf.pullback φ).obj (Function.update ℒs i A k) ≅
      Function.update (fun j ↦ (InvertibleSheaf.pullback φ).obj (ℒs j)) i
        ((InvertibleSheaf.pullback φ).obj A) k := by
  by_cases hk : k = i
  · subst hk; simp only [Function.update_self]; exact Iso.refl _
  · simp only [Function.update_of_ne hk]; exact Iso.refl _

private lemma separatingModelMeasure_update_tensorProduct {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳'] [X.IsProperVarietyOver K]
    {j' : X ⟶ 𝒳'} (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳')
    (i : Fin (X.varietyDim K)) (A' B' : InvertibleSheaf 𝒳')
    (hnef' : ∀ k, IsVerticallyNefOver K 𝒳' (ℒs' k))
    (hA' : IsVerticallyNefOver K 𝒳' A') (hB' : IsVerticallyNefOver K 𝒳' B') :
    separatingModelMeasure K h𝒳' (Function.update ℒs' i (A'.tensorProduct B')) =
      separatingModelMeasure K h𝒳' (Function.update ℒs' i A') +
        separatingModelMeasure K h𝒳' (Function.update ℒs' i B') := by
  let _ := h𝒳'.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  rw [separatingModelMeasure, separatingModelMeasure, separatingModelMeasure,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
  dsimp only [separatingPtTerm]
  split_ifs with hξ' htr'
  · obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, htrV⟩ :=
      exists_integral_specialFiber_component K 𝒳' hξ'
    have hVdim : V.varietyDim κ = d := by
      let _ := (specialFiberResidueFieldHom K 𝒳' hξ').toAlgebra
      exact Nat.cast_injective (htrV.trans htr')
    have hVkrull : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hVdim]
    have hsnap_add :
        specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i (A'.tensorProduct B')) =
          specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i A') +
            specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i B') := by
      rw [specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl _,
        specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl
          (Function.update ℒs' i A'),
        specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl
          (Function.update ℒs' i B')]
      have eABV : ∀ k,
          (InvertibleSheaf.pullback ιV).obj (Function.update ℒs' i (A'.tensorProduct B') k) ≅
            Function.update (fun r ↦ (InvertibleSheaf.pullback ιV).obj (ℒs' r)) i
              (((InvertibleSheaf.pullback ιV).obj A').tensorProduct
                ((InvertibleSheaf.pullback ιV).obj B')) k := fun k ↦ by
        refine pbUpdateIso ιV ℒs' i (A'.tensorProduct B') k ≪≫ ?_
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact pbTensorIso ιV A' B'
        · simp only [Function.update_of_ne hk]; exact Iso.refl _
      have h1 := snapperIntersection_congr_iso κ eABV
      have h2 := snapperIntersection_congr_iso κ (pbUpdateIso ιV ℒs' i A')
      have h3 := snapperIntersection_congr_iso κ (pbUpdateIso ιV ℒs' i B')
      rw [← h1, ← h2, ← h3]
      exact snapperIntersection_update_tensorProduct κ hVkrull _ i _ _
    have hnnA : 0 ≤ specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i A') :=
      specialFiberPtSnapper_nonneg_of_isVerticallyNefOver h𝒳' hξ' le_rfl _ fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact hA'
        · simp only [Function.update_of_ne hk]; exact hnef' k
    have hnnB : 0 ≤ specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i B') :=
      specialFiberPtSnapper_nonneg_of_isVerticallyNefOver h𝒳' hξ' le_rfl _ fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact hB'
        · simp only [Function.update_of_ne hk]; exact hnef' k
    have htoNat :
        (specialFiberPtSnapper K 𝒳' hξ' d
            (Function.update ℒs' i (A'.tensorProduct B'))).toNat =
          (specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i A')).toNat +
            (specialFiberPtSnapper K 𝒳' hξ' d (Function.update ℒs' i B')).toNat := by
      rw [hsnap_add, Int.toNat_add hnnA hnnB]
    rw [htoNat, mul_add, natDirac_add]
  · simp
  · simp

/-- **Multilinear Tensor-Product Additivity** of `modelMeasureOfModel` on vertically nef
invertible sheaves. -/
theorem modelMeasureOfModel_update_tensorProduct (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (i : Fin (X.varietyDim K)) (A B : InvertibleSheaf 𝒳)
    (hnef : ∀ k, IsVerticallyNefOver K 𝒳 (ℒs k))
    (hA : IsVerticallyNefOver K 𝒳 A) (hB : IsVerticallyNefOver K 𝒳 B) :
    modelMeasureOfModel K h𝒳 (Function.update ℒs i (A.tensorProduct B)) =
      modelMeasureOfModel K h𝒳 (Function.update ℒs i A) +
        modelMeasureOfModel K h𝒳 (Function.update ℒs i B) := by
  obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
      (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
  rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj
      (Function.update ℒs i (A.tensorProduct B)),
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj
      (Function.update ℒs i A),
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj
      (Function.update ℒs i B)]
  let ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳' :=
    fun k ↦ (InvertibleSheaf.pullback π).obj (ℒs k)
  let A' := (InvertibleSheaf.pullback π).obj A
  let B' := (InvertibleSheaf.pullback π).obj B
  have heAB : ∀ k,
      (InvertibleSheaf.pullback π).obj (Function.update ℒs i (A.tensorProduct B) k) ≅
        Function.update ℒs' i (A'.tensorProduct B') k := fun k ↦ by
    refine pbUpdateIso π ℒs i (A.tensorProduct B) k ≪≫ ?_
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact pbTensorIso π A B
    · simp only [Function.update_of_ne hk]; exact Iso.refl _
  rw [separatingModelMeasure_congr_iso K h𝒳' heAB,
    separatingModelMeasure_congr_iso K h𝒳' (pbUpdateIso π ℒs i A),
    separatingModelMeasure_congr_iso K h𝒳' (pbUpdateIso π ℒs i B)]
  exact separatingModelMeasure_update_tensorProduct h𝒳' ℒs' i A' B'
    (fun k ↦ (hnef k).pullback π hπ_over) (hA.pullback π hπ_over) (hB.pullback π hπ_over)

/-- Scaling slot `i` by `A^{⊗ a}` scales `modelMeasureOfModel` by `(a : ℝ≥0)`. -/
theorem modelMeasureOfModel_update_npow (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (i : Fin (X.varietyDim K)) (A : InvertibleSheaf 𝒳) (a : ℕ)
    (hnef : ∀ k, IsVerticallyNefOver K 𝒳 (ℒs k))
    (hA : IsVerticallyNefOver K 𝒳 A) :
    modelMeasureOfModel K h𝒳 (Function.update ℒs i (A.npow a)) =
      (a : ℝ≥0) • modelMeasureOfModel K h𝒳 (Function.update ℒs i A) := by
  induction a with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    obtain ⟨𝒳', _, _, j', h𝒳', π, _, hπ_over, hπ_comm, hInj⟩ :=
      exists_separating_integral_model K h𝒳 (topDimReductionSet K h𝒳)
        (finite_topDim_reduction_points h𝒳).1 (finite_topDim_reduction_points h𝒳).2
    rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳 h𝒳' π hπ_over hπ_comm hInj
      (Function.update ℒs i (A.npow 0))]
    let _ := h𝒳'.isProper_model
    let κ := IsLocalRing.ResidueField (NormedField.valuationSubring K)
    let d := X.varietyDim K
    rw [separatingModelMeasure]
    refine Finset.sum_eq_zero fun ξ' _ ↦ ?_
    dsimp only [separatingPtTerm]
    split_ifs with hξ' htr'
    · obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, _⟩ :=
        exists_integral_specialFiber_component K 𝒳' hξ'
      have hsnap0 :
          specialFiberPtSnapper K 𝒳' hξ' d
              (fun k ↦ (InvertibleSheaf.pullback π).obj (Function.update ℒs i (A.npow 0) k)) =
            0 := by
        rw [specialFiberPtSnapper_eq h𝒳' hξ' ιV hpropV hfacV hgenV le_rfl _]
        have e0 : ∀ k,
            (InvertibleSheaf.pullback ιV).obj
                ((InvertibleSheaf.pullback π).obj (Function.update ℒs i (A.npow 0) k)) ≅
              Function.update (fun r ↦ (InvertibleSheaf.pullback ιV).obj
                  ((InvertibleSheaf.pullback π).obj (ℒs r))) i
                (InvertibleSheaf.trivial V) k := fun k ↦ by
          by_cases hk : k = i
          · subst hk
            simp only [Function.update_self, InvertibleSheaf.npow_zero]
            exact ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V)
              ((Scheme.Modules.pullback ιV).mapIso
                ((Scheme.Modules.pullback π).mapIso (InvertibleSheaf.trivialObjIsoUnit 𝒳) ≪≫
                  Scheme.Modules.pullbackObjUnitIso π ≪≫
                  (InvertibleSheaf.trivialObjIsoUnit 𝒳').symm) ≪≫
                (Scheme.Modules.pullback ιV).mapIso
                  (InvertibleSheaf.trivialObjIsoUnit 𝒳') ≪≫
                Scheme.Modules.pullbackObjUnitIso ιV ≪≫
                  (InvertibleSheaf.trivialObjIsoUnit V).symm)
          · simp only [Function.update_of_ne hk]; exact Iso.refl _
        have h0 := snapperIntersection_congr_iso κ e0
        rw [← h0, snapperIntersection_update_trivial]
      rw [hsnap0, Int.toNat_zero, mul_zero, natDirac_zero]
    · rfl
    · rfl
  | succ a ih =>
    rw [InvertibleSheaf.npow_succ,
      modelMeasureOfModel_update_tensorProduct K h𝒳 ℒs i (A.npow a) A hnef
        (IsVerticallyNefOver.pow K hA a) hA,
      ih, Nat.cast_succ, add_smul, one_smul]

/-- Scaling every coordinate `i` by `(ℒs i)^{⊗ a i}` scales `modelMeasureOfModel` by
`((∏ i, a i : ℕ) : ℝ≥0)`. -/
theorem modelMeasureOfModel_npow_all (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (a : Fin (X.varietyDim K) → ℕ)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) :
    modelMeasureOfModel K h𝒳 (fun i ↦ (ℒs i).npow (a i)) =
      ((∏ i : Fin (X.varietyDim K), a i : ℕ) : ℝ≥0) •
        modelMeasureOfModel K h𝒳 ℒs := by
  classical
  have hstep : ∀ S : Finset (Fin (X.varietyDim K)),
      modelMeasureOfModel K h𝒳 (fun i ↦ if i ∈ S then (ℒs i).npow (a i) else ℒs i) =
        ((∏ i ∈ S, a i : ℕ) : ℝ≥0) • modelMeasureOfModel K h𝒳 ℒs := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      let Ms : Fin (X.varietyDim K) → InvertibleSheaf 𝒳 :=
        fun k ↦ if k ∈ S then (ℒs k).npow (a k) else ℒs k
      have hMs_nef : ∀ k, IsVerticallyNefOver K 𝒳 (Ms k) := fun k ↦ by
        by_cases hk : k ∈ S
        · simp only [Ms, hk, ↓reduceIte]; exact IsVerticallyNefOver.pow K (hnef k) (a k)
        · simp only [Ms, hk, ↓reduceIte]; exact hnef k
      have heq : (fun k ↦ if k ∈ insert i S then (ℒs k).npow (a k) else ℒs k) =
          Function.update Ms i ((ℒs i).npow (a i)) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk, Ms]
      have hupd : Function.update Ms i (ℒs i) = Ms := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [Ms, hi]
        · simp [hk, Ms]
      rw [heq, modelMeasureOfModel_update_npow K h𝒳 Ms i (ℒs i) (a i) hMs_nef (hnef i),
        hupd, ih, Finset.prod_insert hi, Nat.cast_mul, mul_smul]
  simpa using hstep Finset.univ

end ModelMeasureProperties

end AlgebraicGeometry
