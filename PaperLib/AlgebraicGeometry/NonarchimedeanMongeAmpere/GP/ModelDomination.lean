module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelExistence
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Basic
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.ModelFunction
public import TauCeti.AlgebraicGeometry.Compactification.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Compactification.Closure
import TauCeti.AlgebraicGeometry.Compactification.Refinement
import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Common Refinements, Dominating Models, and Pullback of Model Metrics

We construct common integral proper flat models dominating finite families of models, integral
proper flat models of `Y` dominating a given model of `X` along a `K`-morphism `φ : Y ⟶ X`,
functoriality of the valuative-criterion reduction center, and pullback stability of vertically
nef line bundles, model-induced metrics, and algebraic semipositive model metrics.

## Main results

- `AlgebraicGeometry.compactificationOfProperFlatModel`
- `AlgebraicGeometry.exists_common_integral_model`
- `AlgebraicGeometry.exists_dominating_integral_model_of_models`
- `AlgebraicGeometry.exists_dominating_integral_model`
- `AlgebraicGeometry.reductionCenter_comp_of_modelHom`
- `AlgebraicGeometry.IsVerticallyNefOver.pullback`
- `AlgebraicGeometry.IsInducedByModel.pullback`
- `AlgebraicGeometry.IsInducedByModel.pullback_self`
- `AlgebraicGeometry.IsAlgebraicSemipositiveModelMetric.pullback`
- `AlgebraicGeometry.exists_common_model_of_algebraicSemipositiveModelMetrics`
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

section ModelDomination

/-! ### Part 1: Compactifications, Common Refinements, and Dominating Models -/

theorem isOpenImmersion_of_isProperFlatModelOver (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : IsOpenImmersion j :=
  MorphismProperty.of_isPullback h𝒳.isPullback.flip
    (gp_isOpenImmersion_specValuationSubringMap K)

theorem quasiCompact_of_isProperFlatModelOver (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : QuasiCompact j :=
  MorphismProperty.of_isPullback h𝒳.isPullback.flip
    (quasiCompact_of_compactSpace (NormedField.specValuationSubringMap K))

/-- Any proper flat model `(𝒳, j)` of `X` over `Spec K°` yields a `TauCeti.Compactification` of
`(X ↘ Spec K) ≫ specValuationSubringMap K`. -/
@[expose, implicit_reducible]
noncomputable def compactificationOfProperFlatModel (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    TauCeti.Compactification ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) :=
  @TauCeti.Compactification.ofHom _ _ _ _ j
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
    (isOpenImmersion_of_isProperFlatModelOver K h𝒳)
    (quasiCompact_of_isProperFlatModelOver K h𝒳)
    h𝒳.isProper_model h𝒳.isPullback.w

@[simp]
theorem compactificationOfProperFlatModel_Xbar (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    (compactificationOfProperFlatModel K h𝒳).Xbar = 𝒳 := rfl

@[simp]
theorem compactificationOfProperFlatModel_j (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    (compactificationOfProperFlatModel K h𝒳).j = j := rfl

@[simp]
theorem compactificationOfProperFlatModel_p (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    (compactificationOfProperFlatModel K h𝒳).p =
      𝒳 ↘ Spec (.of (NormedField.valuationSubring K)) := rfl

/-- Any finite family of proper flat models of an integral proper `K`-variety `X` is dominated by a
single integral proper flat model `(𝒳, j)` with proper domination morphisms over `Spec K°`. -/
theorem exists_common_integral_model (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {ι : Type*} [Finite ι]
    (𝒳s : ι → Scheme.{u})
    (hOver : ∀ i, Scheme.Over (𝒳s i) (Spec (.of (NormedField.valuationSubring K))))
    (js : ∀ i, X ⟶ 𝒳s i)
    (h𝒳s : ∀ i, @IsProperFlatModelOver K _ _ X _ (𝒳s i) (hOver i) (js i)) :
    ∃ (𝒳 : Scheme.{u})
      (_ : Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳) (j : X ⟶ 𝒳) (_ : IsProperFlatModelOver K X 𝒳 j)
      (π : ∀ i, 𝒳 ⟶ 𝒳s i),
      (∀ i, IsProper (π i)) ∧
      (∀ i, let _ := hOver i
        π i ≫ (𝒳s i ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
      (∀ i, j ≫ π i = js i) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    obtain ⟨𝒳, hOv, hInt, j, hMod⟩ := gp_exists_isProperFlatModelOver K X
    exact ⟨𝒳, hOv, hInt, j, hMod, fun i ↦ isEmptyElim i,
      fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  | inr _ =>
    let _ : Fintype ι := Fintype.ofFinite ι
    let C : ι → TauCeti.Compactification
        ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) := fun i ↦
      let _ := hOver i
      compactificationOfProperFlatModel K (h𝒳s i)
    obtain ⟨E, hE⟩ := TauCeti.Compactification.exists_forall_nonempty_hom C
    let _ : Scheme.Over E.obj.Xbar (Spec (.of (NormedField.valuationSubring K))) := ⟨E.obj.p⟩
    obtain ⟨hInt, hMod⟩ := gp_isProperFlatModelOver_of_denseCompactification K E
    let hhom : ∀ i, E.obj ⟶ C i := fun i ↦ Classical.choice (hE i)
    refine ⟨E.obj.Xbar, ⟨E.obj.p⟩, hInt, E.obj.j, hMod, fun i ↦ (hhom i).hom.h,
      fun i ↦ inferInstance, fun i ↦ (hhom i).hom.h_π, fun i ↦ (hhom i).hom.ι_h⟩

/-- Given a `K`-morphism `φ : Y ⟶ X` of integral proper `K`-varieties, a proper flat model
`(𝒴₀, jY0)` of `Y`, and a proper flat model `(𝒳, jX)` of `X`, there is an integral proper flat
model `(𝒴, jY)` of `Y` admitting proper morphisms `πY : 𝒴 ⟶ 𝒴₀` and `Φ : 𝒴 ⟶ 𝒳` over `Spec K°`
compatible with `jY0` and `φ ≫ jX`. -/
theorem exists_dominating_integral_model_of_models (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {𝒳 𝒴₀ : Scheme.{u}}
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴₀ (Spec (.of (NormedField.valuationSubring K)))]
    {jX : X ⟶ 𝒳} {jY0 : Y ⟶ 𝒴₀}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 jX) (h𝒴₀ : IsProperFlatModelOver K Y 𝒴₀ jY0) :
    ∃ (𝒴 : Scheme.{u})
      (_ : Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒴) (jY : Y ⟶ 𝒴) (_ : IsProperFlatModelOver K Y 𝒴 jY)
      (πY : 𝒴 ⟶ 𝒴₀) (Φ : 𝒴 ⟶ 𝒳),
      IsProper πY ∧ IsProper Φ ∧
      πY ≫ (𝒴₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒴 ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      Φ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒴 ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      jY ≫ πY = jY0 ∧ jY ≫ Φ = φ ≫ jX := by
  let pX : 𝒳 ⟶ Spec (.of (NormedField.valuationSubring K)) :=
    𝒳 ↘ Spec (.of (NormedField.valuationSubring K))
  let pY0 : 𝒴₀ ⟶ Spec (.of (NormedField.valuationSubring K)) :=
    𝒴₀ ↘ Spec (.of (NormedField.valuationSubring K))
  have _ : IsProper pX := h𝒳.isProper_model
  have _ : IsProper pY0 := h𝒴₀.isProper_model
  have _ : IsOpenImmersion jY0 := isOpenImmersion_of_isProperFlatModelOver K h𝒴₀
  have _ : QuasiCompact jY0 := quasiCompact_of_isProperFlatModelOver K h𝒴₀
  have hφ_over : φ ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K) :=
    (Scheme.Hom.isOver_iff (f := φ) (S := Spec (.of K))).mp inferInstance
  have hsq : jY0 ≫ pY0 = (φ ≫ jX) ≫ pX := by
    rw [h𝒴₀.isPullback.w, Category.assoc, h𝒳.isPullback.w, ← Category.assoc, hφ_over]
  let j_prod : Y ⟶ pullback pY0 pX := pullback.lift jY0 (φ ≫ jX) hsq
  have hj_fst : j_prod ≫ pullback.fst pY0 pX = jY0 := pullback.lift_fst _ _ _
  have hj_snd : j_prod ≫ pullback.snd pY0 pX = φ ≫ jX := pullback.lift_snd _ _ _
  have _ : IsImmersion j_prod := by
    have : IsImmersion (j_prod ≫ pullback.fst pY0 pX) := by rw [hj_fst]; infer_instance
    exact IsImmersion.of_comp j_prod (pullback.fst pY0 pX)
  have _ : QuasiCompact j_prod := by
    have : QuasiCompact (j_prod ≫ pullback.fst pY0 pX) := by rw [hj_fst]; infer_instance
    exact QuasiCompact.of_comp j_prod (pullback.fst pY0 pX)
  have hfac : j_prod ≫ (pullback.fst pY0 pX ≫ pY0) =
      (Y ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K := by
    rw [← Category.assoc, hj_fst, h𝒴₀.isPullback.w]
  let CY : TauCeti.DenseCompactification
      ((Y ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) :=
    TauCeti.DenseCompactification.ofImmersion j_prod (pullback.fst pY0 pX ≫ pY0) hfac
  let _ : Scheme.Over CY.obj.Xbar (Spec (.of (NormedField.valuationSubring K))) := ⟨CY.obj.p⟩
  obtain ⟨hIntY, hModY⟩ := gp_isProperFlatModelOver_of_denseCompactification K CY
  let πY : CY.obj.Xbar ⟶ 𝒴₀ := j_prod.imageι ≫ pullback.fst pY0 pX
  let Φ : CY.obj.Xbar ⟶ 𝒳 := j_prod.imageι ≫ pullback.snd pY0 pX
  have hπY_over : πY ≫ pY0 = CY.obj.p := by
    dsimp only [πY, CY]
    rw [Category.assoc]
    rfl
  have hΦ_over : Φ ≫ pX = CY.obj.p := by
    dsimp only [Φ, CY]
    rw [Category.assoc, ← pullback.condition]
    rfl
  have hπY_prop : IsProper πY := by
    have : IsProper (πY ≫ pY0) := by rw [hπY_over]; infer_instance
    exact IsProper.of_comp πY pY0
  have hΦ_prop : IsProper Φ := by
    have : IsProper (Φ ≫ pX) := by rw [hΦ_over]; infer_instance
    exact IsProper.of_comp Φ pX
  have hπY_comm : CY.obj.j ≫ πY = jY0 := by
    dsimp only [πY, CY]
    rw [← Category.assoc]
    change (j_prod.toImage ≫ j_prod.imageι) ≫ pullback.fst pY0 pX = jY0
    rw [Scheme.Hom.toImage_imageι, hj_fst]
  have hΦ_comm : CY.obj.j ≫ Φ = φ ≫ jX := by
    dsimp only [Φ, CY]
    rw [← Category.assoc]
    change (j_prod.toImage ≫ j_prod.imageι) ≫ pullback.snd pY0 pX = φ ≫ jX
    rw [Scheme.Hom.toImage_imageι, hj_snd]
  exact ⟨CY.obj.Xbar, ⟨CY.obj.p⟩, hIntY, CY.obj.j, hModY, πY, Φ,
    hπY_prop, hΦ_prop, hπY_over, hΦ_over, hπY_comm, hΦ_comm⟩

/-- Given a `K`-morphism `φ : Y ⟶ X` of integral proper `K`-varieties and any proper flat model
`(𝒳, jX)` of `X`, there exists an integral proper flat model `(𝒴, jY)` of `Y` admitting a proper
morphism `Φ : 𝒴 ⟶ 𝒳` over `Spec K°` satisfying `jY ≫ Φ = φ ≫ jX`. -/
theorem exists_dominating_integral_model (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {𝒳 : Scheme.{u}}
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {jX : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 jX) :
    ∃ (𝒴 : Scheme.{u})
      (_ : Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒴) (jY : Y ⟶ 𝒴) (_ : IsProperFlatModelOver K Y 𝒴 jY)
      (Φ : 𝒴 ⟶ 𝒳),
      IsProper Φ ∧
      Φ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒴 ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      jY ≫ Φ = φ ≫ jX := by
  obtain ⟨𝒴₀, _, _, jY0, h𝒴₀⟩ := gp_exists_isProperFlatModelOver K Y
  obtain ⟨𝒴, hOv, hInt, jY, hMod, _, Φ, _, hΦp, _, hΦov, _, hΦc⟩ :=
    exists_dominating_integral_model_of_models K φ h𝒳 h𝒴₀
  exact ⟨𝒴, hOv, hInt, jY, hMod, Φ, hΦp, hΦov, hΦc⟩

/-! ### Part 2: Functoriality of the Reduction Center -/

/-- The valuative-criterion reduction center is functorial with respect to model morphisms
`Φ : 𝒴 ⟶ 𝒳` over `Spec K°` extending a `K`-morphism `φ : Y ⟶ X`. -/
theorem reductionCenter_comp_of_modelHom {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X Y 𝒳 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {jX : X ⟶ 𝒳} {jY : Y ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 jX) (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (Φ : 𝒴 ⟶ 𝒳)
    (hΦ_over : Φ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : jY ≫ Φ = φ ≫ jX)
    (q : Y.BerkovichAnalytification K) :
    Φ (reductionCenter h𝒴 q) = reductionCenter h𝒳 (φ.berkovichMap K q) := by
  let p : X.BerkovichAnalytification K := φ.berkovichMap K q
  let rφ : p.valuationSubring →+* q.valuationSubring :=
    { toFun := fun a ↦ ⟨(φ.residueFieldMap q.point).hom a.1, a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) }
  have _ : IsLocalHom rφ := ⟨fun a ha ↦ by
    by_contra hna
    have hlt : p.seminorm (a : X.residueField p.point) < 1 :=
      p.mem_nonunits_valuationSubring_iff.mp (mem_nonunits_iff.mpr hna)
    have hlt' : q.seminorm ((rφ a : q.valuationSubring) : Y.residueField q.point) < 1 := hlt
    exact (q.mem_nonunits_valuationSubring_iff.mpr hlt') ha⟩
  let sq : ValuativeCommSq (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    { R := q.valuationSubring
      K := Y.residueField q.point
      i₁ := Y.fromSpecResidueField q.point ≫ jY ≫ Φ
      i₂ := Spec.map (CommRingCat.ofHom q.baseToValuationSubring)
      commSq := ⟨by
        rw [Category.assoc, Category.assoc, hΦ_over, ← Category.assoc,
          ← reductionLift_fac_left h𝒴 q, Category.assoc, reductionLift_fac_right h𝒴 q]⟩ }
  have hvc : ValuativeCriterion (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    (IsProper.eq_valuativeCriterion ▸ h𝒳.isProper_model).1.1.1
  let huniq := Classical.choice (hvc sq)
  let l₁ : sq.commSq.LiftStruct :=
    { l := reductionLift h𝒴 q ≫ Φ
      fac_left := by
        rw [← Category.assoc, reductionLift_fac_left h𝒴 q, Category.assoc]
      fac_right := by
        rw [Category.assoc, hΦ_over, reductionLift_fac_right h𝒴 q] }
  let l₂ : sq.commSq.LiftStruct :=
    { l := Spec.map (CommRingCat.ofHom rφ) ≫ reductionLift h𝒳 p
      fac_left := by
        let ιp : CommRingCat.of p.valuationSubring ⟶ X.residueField p.point :=
          CommRingCat.ofHom (algebraMap p.valuationSubring (X.residueField p.point))
        let ιq : CommRingCat.of q.valuationSubring ⟶ Y.residueField q.point :=
          CommRingCat.ofHom (algebraMap q.valuationSubring (Y.residueField q.point))
        have hcomp_ring : Spec.map ιq ≫ Spec.map (CommRingCat.ofHom rφ) =
            Spec.map (φ.residueFieldMap q.point) ≫ Spec.map ιp := by
          have hring : CommRingCat.ofHom rφ ≫ ιq = ιp ≫ φ.residueFieldMap q.point := by
            ext a; rfl
          exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map hring).trans (Spec.map_comp _ _))
        have hfacX : Spec.map ιp ≫ reductionLift h𝒳 p = X.fromSpecResidueField p.point ≫ jX :=
          reductionLift_fac_left h𝒳 p
        calc Spec.map ιq ≫ Spec.map (CommRingCat.ofHom rφ) ≫ reductionLift h𝒳 p
            = (Spec.map ιq ≫ Spec.map (CommRingCat.ofHom rφ)) ≫ reductionLift h𝒳 p := by
                rw [Category.assoc]
          _ = (Spec.map (φ.residueFieldMap q.point) ≫ Spec.map ιp) ≫ reductionLift h𝒳 p := by
                rw [hcomp_ring]
          _ = Spec.map (φ.residueFieldMap q.point) ≫ (Spec.map ιp ≫ reductionLift h𝒳 p) :=
                Category.assoc _ _ _
          _ = Spec.map (φ.residueFieldMap q.point) ≫ (X.fromSpecResidueField p.point ≫ jX) :=
                congrArg (Spec.map (φ.residueFieldMap q.point) ≫ ·) hfacX
          _ = (Spec.map (φ.residueFieldMap q.point) ≫ X.fromSpecResidueField (φ q.point)) ≫ jX :=
                (Category.assoc _ _ _).symm
          _ = (Y.fromSpecResidueField q.point ≫ φ) ≫ jX := by
                rw [φ.SpecMap_residueFieldMap_fromSpecResidueField q.point]
          _ = Y.fromSpecResidueField q.point ≫ jY ≫ Φ := by
                rw [Category.assoc, hcomm]
      fac_right := by
        rw [Category.assoc, reductionLift_fac_right h𝒳 p, ← Spec.map_comp]
        congr 1
        ext c
        change (φ.residueFieldMap q.point).hom (X.residueFieldFromBase K (φ q.point) c.1) =
          Y.residueFieldFromBase K q.point c.1
        exact Scheme.residueFieldFromBase_naturality K X φ q.point c.1 }
  have hl_eq : l₁.l = l₂.l :=
    congrArg CommSq.LiftStruct.l ((huniq.uniq l₁).trans (huniq.uniq l₂).symm)
  let zq : Spec (.of q.valuationSubring) := IsLocalRing.closedPoint q.valuationSubring
  have hpt : (reductionLift h𝒴 q ≫ Φ) zq =
      (Spec.map (CommRingCat.ofHom rφ) ≫ reductionLift h𝒳 p) zq :=
    congrArg (fun f : Spec (.of q.valuationSubring) ⟶ 𝒳 ↦ f zq) hl_eq
  have hL : (reductionLift h𝒴 q ≫ Φ) zq = Φ (reductionCenter h𝒴 q) := by
    rw [Scheme.Hom.comp_apply, reductionCenter_def]
  have hR : (Spec.map (CommRingCat.ofHom rφ) ≫ reductionLift h𝒳 p) zq = reductionCenter h𝒳 p := by
    rw [Scheme.Hom.comp_apply]
    change reductionLift h𝒳 p (PrimeSpectrum.comap rφ (IsLocalRing.closedPoint _)) = _
    rw [IsLocalRing.comap_closedPoint rφ, reductionCenter_def]
  exact hL.symm.trans (hpt.trans hR)

/-- Special case of `reductionCenter_comp_of_modelHom` for a domination morphism `π : 𝒳' ⟶ 𝒳`
between two models of the same variety `X`. -/
theorem reductionCenter_comp_of_modelHom_self {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 𝒳' : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳)
    (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : j' ≫ π = j)
    (p : X.BerkovichAnalytification K) :
    π (reductionCenter h𝒳' p) = reductionCenter h𝒳 p := by
  have h := reductionCenter_comp_of_modelHom (𝟙 X) h𝒳 h𝒳' π hπ_over (by simpa using hcomm) p
  simpa [Scheme.Hom.berkovichMap_id] using h

/-! ### Part 3: Pullback of Vertically Nef Line Bundles and Model Metrics -/

/-- Vertical nefness is preserved under pullback along any morphism `Φ : 𝒴 ⟶ 𝒳` over `Spec K°`. -/
theorem IsVerticallyNefOver.pullback {K : Type u} [NormedField K] [IsUltrametricDist K]
    {𝒳 𝒴 : Scheme.{u}}
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    (Φ : 𝒴 ⟶ 𝒳)
    (hΦ : Φ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    {ℒ : InvertibleSheaf 𝒳} (hℒ : IsVerticallyNefOver K 𝒳 ℒ) :
    IsVerticallyNefOver K 𝒴 ((InvertibleSheaf.pullback Φ).obj ℒ) := by
  rw [isVerticallyNefOver_def] at hℒ ⊢
  intro C _ _ _ _ hdim f hf
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_pullback]
  exact hℒ C hdim (f ≫ Φ) (by rw [Category.assoc, hΦ, hf])

private theorem mem_nonvanishingLocus_pullbackSections' {X Y : Scheme.{u}} (φ : Y ⟶ X)
    (L : InvertibleSheaf X) {V : X.Opens} (s : Γ(L.obj, V)) {y : Y}
    (hφy : φ y ∈ L.obj.nonvanishingLocus s) :
    y ∈ ((InvertibleSheaf.pullback φ).obj L).obj.nonvanishingLocus
      (φ.pullbackSections L.obj V s) := by
  let M : Y.Modules := (Scheme.Modules.pullback φ).obj L.obj
  obtain ⟨V_Y, t_Y, hyV⟩ := Scheme.Modules.exists_mem_trivialization M y
  let g_Y : Γ(M, V_Y) := Scheme.Modules.trivializationGenerator M t_Y
  obtain ⟨U_X, hUX, hφyUX, hUX_le⟩ := exists_isAffineOpen_mem_and_subset hφy
  obtain ⟨U_Y, hUY, hyUY, hUY_le⟩ :=
    exists_isAffineOpen_mem_and_subset (U := V_Y ⊓ φ ⁻¹ᵁ U_X) ⟨hyV, hφyUX⟩
  have hUY_VY : U_Y ≤ V_Y := hUY_le.trans inf_le_left
  have hUY_UX : U_Y ≤ φ ⁻¹ᵁ U_X := hUY_le.trans inf_le_right
  have hUX_V : U_X ≤ V := hUX_le.trans (L.obj.nonvanishingLocus_le s)
  have hspan_X : Submodule.span Γ(X, U_X) {L.obj.presheaf.map (homOfLE hUX_V).op s} = ⊤ :=
    (Submodule.span_singleton_eq_top_iff _ _).mpr <|
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hUX_le)
  let f : (U_Y : Scheme) ⟶ X := U_Y.ι ≫ φ
  have hf_pre : f ⁻¹ᵁ U_X = ⊤ := top_unique fun z _ ↦ hUY_UX z.2
  let _ : IsAffine U_Y := hUY
  have hspan_f := f.span_singleton_pullbackSections_eq_top L.obj hUX
    (by rw [hf_pre]; exact isAffineOpen_top _) hspan_X
  let g_top : Γ((Scheme.Modules.pullback U_Y.ι).obj M, ⊤) :=
    U_Y.ι.pullbackSectionsLE M U_Y ⊤ (by simp) (M.presheaf.map (homOfLE hUY_VY).op g_Y)
  have htop_le : ⊤ ≤ f ⁻¹ᵁ U_X := hf_pre.ge
  obtain ⟨c, hc⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hspan_f
    (((Scheme.Modules.pullback f).obj L.obj).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U_X ≤ ⊤)).op
      (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ g_top))
  have hc_top := congrArg (((Scheme.Modules.pullback f).obj L.obj).presheaf.map
    (homOfLE htop_le).op) hc
  rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    show homOfLE htop_le ≫ homOfLE (le_top : f ⁻¹ᵁ U_X ≤ ⊤) = 𝟙 ⊤ from Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hc_top
  have hinv := congrArg (((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤) hc_top
  rw [Scheme.Modules.Hom.app_smul] at hinv
  have hcomp_id : ((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤
      (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ g_top) = g_top := by
    change (((Scheme.Modules.pullbackComp U_Y.ι φ).hom.app L.obj).app ⊤ ≫
      ((Scheme.Modules.pullbackComp U_Y.ι φ).inv.app L.obj).app ⊤) g_top = g_top
    rw [← Scheme.Modules.Hom.comp_app, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
      Scheme.Modules.Hom.id_app]; rfl
  rw [hcomp_id, ← Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Hom.pullbackSectionsLE_comp φ L.obj U_X U_Y.ι U_Y hUY_UX (by simp),
    Scheme.Hom.pullbackSectionsLE_map φ L.obj V U_Y (hUY_UX.trans (Set.preimage_mono hUX_V))
      (homOfLE hUX_V) hUY_UX s] at hinv
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    (U_Y.ι.appLE U_Y ⊤ U_Y.ι_preimage_self.ge)).2
    (U_Y.toScheme.presheaf.map (homOfLE htop_le).op c)
  have hsmul : a • φ.pullbackSectionsLE L.obj V U_Y (hUY_UX.trans (Set.preimage_mono hUX_V)) s =
      M.presheaf.map (homOfLE hUY_VY).op g_Y :=
    (Scheme.Modules.bijective_pullbackSectionsLE_ι M U_Y ⊤ rfl).1
      (by rw [map_smulₛₗ, ha]; exact hinv)
  change y ∈ M.nonvanishingLocus (φ.pullbackSections L.obj V s)
  have hy_pre : y ∈ φ ⁻¹ᵁ V := L.obj.nonvanishingLocus_le s hφy
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hy_pre]
  have hgerm := congrArg (M.presheaf.germ U_Y y hyUY) hsmul
  rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply,
    Scheme.Hom.pullbackSectionsLE_apply, TopCat.Presheaf.germ_res_apply] at hgerm
  have hgY : y ∈ M.nonvanishingLocus g_Y := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hyV
  refine (Submodule.span_singleton_eq_top_iff _ _).mpr fun z ↦ ?_
  obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp
    ((Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hyV).mp hgY) z
  exact ⟨r * Y.presheaf.germ U_Y y hyUY a, by rw [mul_smul, hgerm, hr]⟩

/-- Given a commuting square `jY ≫ Φ = φ ≫ jX` of proper flat models and an isomorphism
`e : jX^* ℒ ≅ L` inducing `m`, the pullback metric `m.pullback φ` is induced by `Φ^* ℒ` on `𝒴`. -/
theorem IsInducedByModel.pullback {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X Y 𝒳 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {jX : X ⟶ 𝒳} {jY : Y ⟶ 𝒴}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 jX) (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (Φ : 𝒴 ⟶ 𝒳)
    (hΦ_over : Φ ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : jY ≫ Φ = φ ≫ jX)
    {ℒ : InvertibleSheaf 𝒳} {L : InvertibleSheaf X}
    (e : (InvertibleSheaf.pullback jX).obj ℒ ≅ L)
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ e m) :
    ∃ eY : (InvertibleSheaf.pullback jY).obj ((InvertibleSheaf.pullback Φ).obj ℒ) ≅
        (InvertibleSheaf.pullback φ).obj L,
      IsInducedByModel h𝒴 ((InvertibleSheaf.pullback Φ).obj ℒ) eY (m.pullback φ) := by
  let eMod0 : ((InvertibleSheaf.pullback jX).obj ℒ).obj ≅ L.obj :=
    Iso.mk e.hom.hom e.inv.hom (congrArg (fun f ↦ f.hom) e.hom_inv_id)
      (congrArg (fun f ↦ f.hom) e.inv_hom_id)
  let eMod : ((InvertibleSheaf.pullback jY).obj ((InvertibleSheaf.pullback Φ).obj ℒ)).obj ≅
      ((InvertibleSheaf.pullback φ).obj L).obj :=
    ((Scheme.Modules.pullbackComp jY Φ).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackCongr hcomm).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackComp φ jX).app ℒ.obj).symm ≪≫
    (Scheme.Modules.pullback φ).mapIso eMod0
  let eY : (InvertibleSheaf.pullback jY).obj ((InvertibleSheaf.pullback Φ).obj ℒ) ≅
      (InvertibleSheaf.pullback φ).obj L :=
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y) eMod
  refine ⟨eY, isInducedByModel_of_exists h𝒴 ((InvertibleSheaf.pullback Φ).obj ℒ) eY
    (m.pullback φ) fun q ↦ ?_⟩
  let p : X.BerkovichAnalytification K := φ.berkovichMap K q
  obtain ⟨𝒰, t, hx𝒰⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj (reductionCenter h𝒳 p)
  let s : Γ(ℒ.obj, 𝒰) := Scheme.Modules.trivializationGenerator ℒ.obj t
  have hs_nv : 𝒰 ≤ ℒ.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
  have hq_red : Φ (reductionCenter h𝒴 q) = reductionCenter h𝒳 p :=
    reductionCenter_comp_of_modelHom φ h𝒳 h𝒴 Φ hΦ_over hcomm q
  have hq_mem : reductionCenter h𝒴 q ∈ Φ ⁻¹ᵁ 𝒰 := by
    change Φ (reductionCenter h𝒴 q) ∈ 𝒰
    rw [hq_red]
    exact hx𝒰
  let sΦ : Γ(((InvertibleSheaf.pullback Φ).obj ℒ).obj, Φ ⁻¹ᵁ 𝒰) :=
    Φ.pullbackSections ℒ.obj 𝒰 s
  have hsΦ_nv : reductionCenter h𝒴 q ∈
      ((InvertibleSheaf.pullback Φ).obj ℒ).obj.nonvanishingLocus sΦ :=
    mem_nonvanishingLocus_pullbackSections' Φ ℒ s (hs_nv (hq_red ▸ hx𝒰))
  refine ⟨Φ ⁻¹ᵁ 𝒰, sΦ, hsΦ_nv, ?_⟩
  let W : Y.Opens := jY ⁻¹ᵁ (Φ ⁻¹ᵁ 𝒰)
  have hW_le : W ≤ φ ⁻¹ᵁ (jX ⁻¹ᵁ 𝒰) := by
    intro y hy
    change jX (φ y) ∈ 𝒰
    have h1 : (jY ≫ Φ) y = (φ ≫ jX) y := congrArg (fun g : Y ⟶ 𝒳 ↦ g y) hcomm
    exact h1 ▸ hy
  have hW_eq : W ≤ (jY ≫ Φ) ⁻¹ᵁ 𝒰 := le_rfl
  let sX : Γ(L.obj, jX ⁻¹ᵁ 𝒰) := e.hom.hom.app (jX ⁻¹ᵁ 𝒰) (jX.pullbackSections ℒ.obj 𝒰 s)
  have hsX_nv : jX ⁻¹ᵁ 𝒰 ≤ L.obj.nonvanishingLocus sX := by
    intro x hx
    have h1 : x ∈ ((Scheme.Modules.pullback jX).obj ℒ.obj).nonvanishingLocus
        (jX.pullbackSections ℒ.obj 𝒰 s) :=
      mem_nonvanishingLocus_pullbackSections' jX ℒ s (hs_nv hx)
    have h2 : ((Scheme.Modules.pullback jX).obj ℒ.obj).nonvanishingLocus
        (jX.pullbackSections ℒ.obj 𝒰 s) =
        L.obj.nonvanishingLocus
          (eMod0.hom.app (jX ⁻¹ᵁ 𝒰) (jX.pullbackSections ℒ.obj 𝒰 s)) :=
      (Scheme.Modules.nonvanishingLocus_hom_app eMod0 _).symm
    exact h2 ▸ h1
  have hsec : eY.hom.hom.app W (jY.pullbackSections ((InvertibleSheaf.pullback Φ).obj ℒ).obj
      (Φ ⁻¹ᵁ 𝒰) sΦ) =
      ((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map (homOfLE hW_le).op
        (φ.pullbackSections L.obj (jX ⁻¹ᵁ 𝒰) sX) := by
    have h1 : jY.pullbackSections ((Scheme.Modules.pullback Φ).obj ℒ.obj) (Φ ⁻¹ᵁ 𝒰)
        (Φ.pullbackSections ℒ.obj 𝒰 s) =
        jY.pullbackSectionsLE ((Scheme.Modules.pullback Φ).obj ℒ.obj) (Φ ⁻¹ᵁ 𝒰) W le_rfl
          (Φ.pullbackSectionsLE ℒ.obj 𝒰 (Φ ⁻¹ᵁ 𝒰) le_rfl s) := by
      rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self]
    change (((Scheme.Modules.pullback φ).map e.hom.hom).app W)
      ((((Scheme.Modules.pullbackComp φ jX).inv.app ℒ.obj).app W)
        ((((Scheme.Modules.pullbackCongr hcomm).hom.app ℒ.obj).app W)
          ((((Scheme.Modules.pullbackComp jY Φ).hom.app ℒ.obj).app W)
            (jY.pullbackSections ((Scheme.Modules.pullback Φ).obj ℒ.obj) (Φ ⁻¹ᵁ 𝒰)
              (Φ.pullbackSections ℒ.obj 𝒰 s))))) = _
    rw [h1, Scheme.Hom.pullbackSectionsLE_comp_hom Φ ℒ.obj 𝒰 jY (Φ ⁻¹ᵁ 𝒰) le_rfl le_rfl s,
      Scheme.Hom.pullbackSectionsLE_congr (jY ≫ Φ) ℒ.obj 𝒰 W hW_eq hcomm s,
      Scheme.Hom.pullbackSectionsLE_comp jX ℒ.obj 𝒰 φ (jX ⁻¹ᵁ 𝒰) le_rfl hW_le s]
    let fMod : (Scheme.Modules.pullback jX).obj ℒ.obj ⟶ L.obj := e.hom.hom
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality φ ((Scheme.Modules.pullback jX).obj ℒ.obj)
      (jX ⁻¹ᵁ 𝒰) W hW_le fMod (jX.pullbackSections ℒ.obj 𝒰 s)
    rw [Scheme.Hom.pullbackSectionsLE_self]
    exact hnat.trans (Scheme.Hom.pullbackSectionsLE_apply φ L.obj (jX ⁻¹ᵁ 𝒰) W hW_le sX)
  have hqW : q.point ∈ W := mem_of_reductionCenter_mem h𝒴 hq_mem
  have hp_mem : φ q.point ∈ jX ⁻¹ᵁ 𝒰 := hW_le hqW
  have hres : (m.pullback φ).norm W
      (((InvertibleSheaf.pullback φ).obj L).obj.presheaf.map (homOfLE hW_le).op
        (φ.pullbackSections L.obj (jX ⁻¹ᵁ 𝒰) sX)) q =
      (m.pullback φ).norm (φ ⁻¹ᵁ (jX ⁻¹ᵁ 𝒰)) (φ.pullbackSections L.obj (jX ⁻¹ᵁ 𝒰) sX) q :=
    ContinuousMetric.norm_res (m.pullback φ) hW_le (φ.pullbackSections L.obj (jX ⁻¹ᵁ 𝒰) sX) q hqW
  rw [hsec, hres, ContinuousMetric.pullback_norm_pullbackSections φ m sX hsX_nv hp_mem]
  exact (isInducedByModel_iff h𝒳 ℒ e m).mp hm p 𝒰 s (hs_nv hx𝒰)

/-- Pulling back a model-induced metric along a domination morphism `π : 𝒳' ⟶ 𝒳` between two
proper flat models of the same variety `X` induces the same metric `m` on `X`. -/
theorem IsInducedByModel.pullback_self {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 𝒳' : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (π : 𝒳' ⟶ 𝒳)
    (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : j' ≫ π = j)
    {ℒ : InvertibleSheaf 𝒳} {L : InvertibleSheaf X}
    (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ e m) :
    ∃ e' : (InvertibleSheaf.pullback j').obj ((InvertibleSheaf.pullback π).obj ℒ) ≅ L,
      IsInducedByModel h𝒳' ((InvertibleSheaf.pullback π).obj ℒ) e' m := by
  let eMod0 : ((InvertibleSheaf.pullback j).obj ℒ).obj ≅ L.obj :=
    Iso.mk e.hom.hom e.inv.hom (congrArg (fun f ↦ f.hom) e.hom_inv_id)
      (congrArg (fun f ↦ f.hom) e.inv_hom_id)
  let eMod : ((InvertibleSheaf.pullback j').obj ((InvertibleSheaf.pullback π).obj ℒ)).obj ≅ L.obj :=
    ((Scheme.Modules.pullbackComp j' π).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackCongr hcomm).app ℒ.obj) ≪≫ eMod0
  let e' : (InvertibleSheaf.pullback j').obj ((InvertibleSheaf.pullback π).obj ℒ) ≅ L :=
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X) eMod
  refine ⟨e', isInducedByModel_of_exists h𝒳' ((InvertibleSheaf.pullback π).obj ℒ) e' m fun p ↦ ?_⟩
  obtain ⟨𝒰, t, hx𝒰⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj (reductionCenter h𝒳 p)
  let s : Γ(ℒ.obj, 𝒰) := Scheme.Modules.trivializationGenerator ℒ.obj t
  have hs_nv : 𝒰 ≤ ℒ.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]
  have hp_red : π (reductionCenter h𝒳' p) = reductionCenter h𝒳 p :=
    reductionCenter_comp_of_modelHom_self h𝒳 h𝒳' π hπ_over hcomm p
  have hp_mem : reductionCenter h𝒳' p ∈ π ⁻¹ᵁ 𝒰 := by
    change π (reductionCenter h𝒳' p) ∈ 𝒰
    rw [hp_red]
    exact hx𝒰
  let sπ : Γ(((InvertibleSheaf.pullback π).obj ℒ).obj, π ⁻¹ᵁ 𝒰) := π.pullbackSections ℒ.obj 𝒰 s
  have hsπ_nv : reductionCenter h𝒳' p ∈
      ((InvertibleSheaf.pullback π).obj ℒ).obj.nonvanishingLocus sπ :=
    mem_nonvanishingLocus_pullbackSections' π ℒ s (hs_nv (hp_red ▸ hx𝒰))
  refine ⟨π ⁻¹ᵁ 𝒰, sπ, hsπ_nv, ?_⟩
  let W : X.Opens := j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰)
  have hW_le : W ≤ j ⁻¹ᵁ 𝒰 := by
    intro x hx
    change j x ∈ 𝒰
    have h1 : (j' ≫ π) x = j x := congrArg (fun g : X ⟶ 𝒳 ↦ g x) hcomm
    exact h1 ▸ hx
  have hsec : e'.hom.hom.app W (j'.pullbackSections ((InvertibleSheaf.pullback π).obj ℒ).obj
      (π ⁻¹ᵁ 𝒰) sπ) =
      L.obj.presheaf.map (homOfLE hW_le).op
        (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) := by
    have h1 : j'.pullbackSections ((Scheme.Modules.pullback π).obj ℒ.obj) (π ⁻¹ᵁ 𝒰)
        (π.pullbackSections ℒ.obj 𝒰 s) =
        j'.pullbackSectionsLE ((Scheme.Modules.pullback π).obj ℒ.obj) (π ⁻¹ᵁ 𝒰) W le_rfl
          (π.pullbackSectionsLE ℒ.obj 𝒰 (π ⁻¹ᵁ 𝒰) le_rfl s) := by
      rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self]
    change e.hom.hom.app W
      ((((Scheme.Modules.pullbackCongr hcomm).hom.app ℒ.obj).app W)
        ((((Scheme.Modules.pullbackComp j' π).hom.app ℒ.obj).app W)
          (j'.pullbackSections ((Scheme.Modules.pullback π).obj ℒ.obj) (π ⁻¹ᵁ 𝒰)
            (π.pullbackSections ℒ.obj 𝒰 s)))) = _
    rw [h1, Scheme.Hom.pullbackSectionsLE_comp_hom π ℒ.obj 𝒰 j' (π ⁻¹ᵁ 𝒰) le_rfl le_rfl s,
      Scheme.Hom.pullbackSectionsLE_congr (j' ≫ π) ℒ.obj 𝒰 W le_rfl hcomm s,
      Scheme.Hom.pullbackSectionsLE_apply]
    exact PresheafOfModules.naturality_apply e.hom.hom.val (homOfLE hW_le).op
      (j.pullbackSections ℒ.obj 𝒰 s)
  have hpW : p.point ∈ W := mem_of_reductionCenter_mem h𝒳' hp_mem
  rw [hsec, ContinuousMetric.norm_res m hW_le _ p hpW]
  exact (isInducedByModel_iff h𝒳 ℒ e m).mp hm p 𝒰 s (hs_nv hx𝒰)

/-- Algebraic semipositive model metrics pull back along any `K`-morphism `φ : Y ⟶ X` of integral
proper `K`-varieties. -/
theorem IsAlgebraicSemipositiveModelMetric.pullback {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsAlgebraicSemipositiveModelMetric K m) :
    IsAlgebraicSemipositiveModelMetric K (m.pullback φ) := by
  obtain ⟨𝒳, _, jX, h𝒳, ℒ, e, hnef, hind⟩ := (isAlgebraicSemipositiveModelMetric_iff K m).mp hm
  obtain ⟨𝒴, hOvY, _, jY, h𝒴, Φ, _, hΦ_over, hcomm⟩ :=
    exists_dominating_integral_model K φ h𝒳
  obtain ⟨eY, hindY⟩ := hind.pullback φ h𝒳 h𝒴 Φ hΦ_over hcomm
  exact (isAlgebraicSemipositiveModelMetric_iff K (m.pullback φ)).mpr
    ⟨𝒴, hOvY, jY, h𝒴, (InvertibleSheaf.pullback Φ).obj ℒ, eY, hnef.pullback Φ hΦ_over, hindY⟩

/-- Any finite family of algebraic semipositive model metrics on an integral proper `K`-variety `X`
is simultaneously induced by vertically nef line bundles on a single integral proper flat model
`(𝒳, j)` of `X`. -/
theorem exists_common_model_of_algebraicSemipositiveModelMetrics {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {n : ℕ} (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    ∃ (𝒳 : Scheme.{u})
      (_ : Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳) (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
      (ℒs : Fin n → InvertibleSheaf 𝒳)
      (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i),
      (∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) ∧
      (∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) := by
  have hex : ∀ i, ∃ (𝒳i : Scheme.{u})
      (_ : Scheme.Over 𝒳i (Spec (.of (NormedField.valuationSubring K))))
      (ji : X ⟶ 𝒳i) (h𝒳i : IsProperFlatModelOver K X 𝒳i ji)
      (ℒi : InvertibleSheaf 𝒳i) (ei : (InvertibleSheaf.pullback ji).obj ℒi ≅ Ls i),
      IsVerticallyNefOver K 𝒳i ℒi ∧ IsInducedByModel h𝒳i ℒi ei (ms i) := fun i ↦
    (isAlgebraicSemipositiveModelMetric_iff K (ms i)).mp (hms i)
  choose 𝒳s hOver js h𝒳s ℒs₀ es₀ hnefs hinds using hex
  obtain ⟨𝒳, hOv, hInt, j, h𝒳, π, _, hπ_over, hπ_comm⟩ :=
    exists_common_integral_model K 𝒳s hOver js h𝒳s
  have hind_pb : ∀ i, ∃ ei : (InvertibleSheaf.pullback j).obj
      ((InvertibleSheaf.pullback (π i)).obj (ℒs₀ i)) ≅ Ls i,
      IsInducedByModel h𝒳 ((InvertibleSheaf.pullback (π i)).obj (ℒs₀ i)) ei (ms i) := fun i ↦ by
    let _ := hOver i
    exact (hinds i).pullback_self (h𝒳s i) h𝒳 (π i) (hπ_over i) (hπ_comm i)
  choose es hes using hind_pb
  refine ⟨𝒳, hOv, hInt, j, h𝒳, fun i ↦ (InvertibleSheaf.pullback (π i)).obj (ℒs₀ i), es,
    fun i ↦ ?_, hes⟩
  let _ := hOver i
  exact (hnefs i).pullback (π i) (hπ_over i)

end ModelDomination

end AlgebraicGeometry
