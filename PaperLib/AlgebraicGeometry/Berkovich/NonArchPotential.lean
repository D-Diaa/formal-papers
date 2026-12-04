module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.MabuchiEnergy
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Non-Archimedean Potential Theory, Integrable Metrics, Aubin–Mabuchi Energies, and Adelic Heights

This module extends `PaperLib/AlgebraicGeometry/NonarchimedeanMongeAmpere/` with integrable
(DSP) continuous metrics and signed multilinear Chambert–Loir measures, Monge–Ampère tensor-power
homogeneity, geometric Aubin–Mabuchi `I` and `J` energy functionals, and Zhang adelic metrics,
global adelic Chambert–Loir energies, and product-formula logarithmic heights under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AlgebraicGeometry.IntegrableMetricDecomp`,
  `PaperLib.AlgebraicGeometry.IsIntegrableMetric`,
  `PaperLib.AlgebraicGeometry.IsContinuousSemipositive.isIntegrableMetric`,
  `PaperLib.AlgebraicGeometry.not_isIntegrableMetric_affineLine`
* `PaperLib.AlgebraicGeometry.signedChambertLoirMeasure`,
  `PaperLib.AlgebraicGeometry.signedMongeAmpereMeasure`,
  `PaperLib.AlgebraicGeometry.signedChambertLoirCoordDiff_eq`
* `PaperLib.AlgebraicGeometry.snapperIntersection_nonneg_of_semipositive`,
  `PaperLib.AlgebraicGeometry.chambertLoir_update_pow`,
  `PaperLib.AlgebraicGeometry.mongeAmpereMeasure_pow`,
  `PaperLib.AlgebraicGeometry.chambertLoirEnergy_twist_const_left`,
  `PaperLib.AlgebraicGeometry.abs_chambertLoirEnergy_le`
* `PaperLib.AlgebraicGeometry.metricAubinMabuchiI`,
  `PaperLib.AlgebraicGeometry.metricAubinMabuchiJ`,
  `PaperLib.AlgebraicGeometry.metricAubinMabuchiI_symm`,
  `PaperLib.AlgebraicGeometry.metricAubinMabuchiJ_add_symm`,
  `PaperLib.AlgebraicGeometry.metricAubinMabuchiI_twist_const`
* `PaperLib.AlgebraicGeometry.placeScheme`,
  `PaperLib.AlgebraicGeometry.placeInvertibleSheaf`,
  `PaperLib.AlgebraicGeometry.AdelicMetric`,
  `PaperLib.AlgebraicGeometry.IsQuasiAlgebraicAdelicMetric`,
  `PaperLib.AlgebraicGeometry.IsSemipositiveAdelicMetric`,
  `PaperLib.AlgebraicGeometry.adelicChambertLoirEnergy`,
  `PaperLib.AlgebraicGeometry.IsProductFormulaFamily`,
  `PaperLib.AlgebraicGeometry.adelicLogHeight_mul_scalar_eq`,
  `PaperLib.AlgebraicGeometry.exists_adelicLogHeight_ne_unitPlace`
-/

public section

universe u v

open CategoryTheory Filter Limits MonoidalCategory Opposite MeasureTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal TensorProduct

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### 1. Integrable (DSP) Continuous Metrics and Signed Chambert–Loir Measures -/

section IntegrableMetrics

private noncomputable def tensorComm {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    L₁.tensorProduct L₂ ≅ L₂.tensorProduct L₁ :=
  ModelMetric.invIsoMk (ContinuousMetric.tensorObjIso L₁ L₂ ≪≫
    (β_ L₂.obj L₁.obj).symm ≪≫ (ContinuousMetric.tensorObjIso L₂ L₁).symm)

private theorem tensorProduct_comm {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).ofIso (tensorComm L₁ L₂) = m₂.tensorProduct m₁ := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, s₂, s₁, h₂, h₁⟩ := ModelMetric.exists_localFramePair L₂ L₁ p.point
  refine ⟨W, ContinuousMetric.tensorSection W s₂ s₁,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem h₂ h₁, ?_⟩
  rw [ContinuousMetric.ofIso_norm, ContinuousMetric.tensorProduct_norm_tensorSection]
  have hinv : (tensorComm L₁ L₂).inv.hom.app W (ContinuousMetric.tensorSection W s₂ s₁) =
      ContinuousMetric.tensorSection W s₁ s₂ := by
    change (ContinuousMetric.tensorObjIso L₁ L₂).inv.app W
      ((β_ L₂.obj L₁.obj).hom.app W
        ((ContinuousMetric.tensorObjIso L₂ L₁).hom.app W
          (ContinuousMetric.tensorSection W s₂ s₁))) = _
    rw [ModelMetric.tensorObjIso_hom_tensorSection]
    let s₁' : (Scheme.Modules.sectionsFunctor W).obj L₁.obj := s₁
    let s₂' : (Scheme.Modules.sectionsFunctor W).obj L₂.obj := s₂
    have hbr := ConcreteCategory.congr_hom
      (Functor.LaxBraided.braided (F := Scheme.Modules.sectionsFunctor W) L₂.obj L₁.obj)
      (s₂' ⊗ₜ[Γ(X, W)] s₁')
    have hstep : ((β_ L₂.obj L₁.obj).hom.app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₁.obj
          (s₂' ⊗ₜ[Γ(X, W)] s₁')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
          (s₁' ⊗ₜ[Γ(X, W)] s₂') := by
      refine hbr.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
        ((β_ ((Scheme.Modules.sectionsFunctor W).obj L₂.obj)
          ((Scheme.Modules.sectionsFunctor W).obj L₁.obj)).hom (s₂' ⊗ₜ[Γ(X, W)] s₁')) = _
      rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
    rw [hstep, ← ContinuousMetric.tensorSection_eq_μ W s₁ s₂]
  rw [hinv, ContinuousMetric.tensorProduct_norm_tensorSection, mul_comm]

private theorem tensorProduct_assoc_eq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L₁ L₂ L₃ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) (m₃ : ContinuousMetric K L₃) :
    (m₁.tensorProduct m₂).tensorProduct m₃ =
      (m₁.tensorProduct (m₂.tensorProduct m₃)).ofIso (ModelMetric.tensorAssoc L₁ L₂ L₃).symm := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V₁, s₁, s₂, h₁, h₂⟩ := ModelMetric.exists_localFramePair L₁ L₂ p.point
  obtain ⟨V₃, t₃, hp₃⟩ := Scheme.Modules.exists_mem_trivialization L₃.obj p.point
  let W : X.Opens := V₁ ⊓ V₃
  let e₁ := L₁.obj.presheaf.map (homOfLE inf_le_left : W ⟶ V₁).op s₁
  let e₂ := L₂.obj.presheaf.map (homOfLE inf_le_left : W ⟶ V₁).op s₂
  let e₃ := L₃.obj.presheaf.map (homOfLE inf_le_right : W ⟶ V₃).op
    (Scheme.Modules.trivializationGenerator L₃.obj t₃)
  have he₁ : p.point ∈ L₁.obj.nonvanishingLocus e₁ := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact ⟨⟨L₁.obj.nonvanishingLocus_le s₁ h₁, hp₃⟩, h₁⟩
  have he₂ : p.point ∈ L₂.obj.nonvanishingLocus e₂ := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact ⟨⟨L₁.obj.nonvanishingLocus_le s₁ h₁, hp₃⟩, h₂⟩
  have he₃ : p.point ∈ L₃.obj.nonvanishingLocus e₃ := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨⟨L₁.obj.nonvanishingLocus_le s₁ h₁, hp₃⟩, hp₃⟩
  refine ⟨W, ContinuousMetric.tensorSection W (ContinuousMetric.tensorSection W e₁ e₂) e₃,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem
      (ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem he₁ he₂) he₃, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm]
  have hhom : (ModelMetric.tensorAssoc L₁ L₂ L₃).hom.hom.app W
      (ContinuousMetric.tensorSection W (ContinuousMetric.tensorSection W e₁ e₂) e₃) =
      ContinuousMetric.tensorSection W e₁ (ContinuousMetric.tensorSection W e₂ e₃) := by
    change (ContinuousMetric.tensorObjIso L₁ (L₂.tensorProduct L₃)).inv.app W
      ((L₁.obj ◁ (ContinuousMetric.tensorObjIso L₂ L₃).inv).app W
        ((α_ L₁.obj L₂.obj L₃.obj).hom.app W
          (((ContinuousMetric.tensorObjIso L₁ L₂).hom ▷ L₃.obj).app W
            ((ContinuousMetric.tensorObjIso (L₁.tensorProduct L₂) L₃).hom.app W
              (ContinuousMetric.tensorSection W
                (ContinuousMetric.tensorSection W e₁ e₂) e₃))))) = _
    rw [ModelMetric.tensorObjIso_hom_tensorSection,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
    let e₁' : (Scheme.Modules.sectionsFunctor W).obj L₁.obj := e₁
    let e₂' : (Scheme.Modules.sectionsFunctor W).obj L₂.obj := e₂
    let e₃' : (Scheme.Modules.sectionsFunctor W).obj L₃.obj := e₃
    let e₁₂' : (Scheme.Modules.sectionsFunctor W).obj (L₁.tensorProduct L₂).obj :=
      ContinuousMetric.tensorSection W e₁ e₂
    have hassoc := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.associativity (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj L₃.obj)
      ((e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃')
    have hnatL := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W)
        (ContinuousMetric.tensorObjIso L₁ L₂).hom (𝟙 L₃.obj))
      (e₁₂' ⊗ₜ[Γ(X, W)] e₃')
    have hnatR := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W)
        (𝟙 L₁.obj) (ContinuousMetric.tensorObjIso L₂ L₃).inv)
      (e₁' ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
        (e₂' ⊗ₜ[Γ(X, W)] e₃'))
    have hcancel12 := ModelMetric.tensorObjIso_hom_tensorSection W e₁ e₂
    have h1 : (((ContinuousMetric.tensorObjIso L₁ L₂).hom ⊗ₘ 𝟙 L₃.obj).app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.tensorProduct L₂).obj L₃.obj
          (e₁₂' ⊗ₜ[Γ(X, W)] e₃')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
            (e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃') := by
      refine hnatL.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
        ((show (Scheme.Modules.sectionsFunctor W).obj (L₁.obj ⊗ L₂.obj) from
          (ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
            (ContinuousMetric.tensorSection W e₁ e₂)) ⊗ₜ[Γ(X, W)] e₃') = _
      rw [hcancel12]
    rw [h1]
    have h2 : ((α_ L₁.obj L₂.obj L₃.obj).hom.app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
            (e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj (L₂.obj ⊗ L₃.obj)
          (e₁' ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')) := hassoc
    rw [h2, ContinuousMetric.tensorSection_eq_μ W e₁]
    refine congrArg ((ContinuousMetric.tensorObjIso L₁ (L₂.tensorProduct L₃)).inv.app W) ?_
    refine hnatR.symm.trans ?_
    change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj
      (L₂.tensorProduct L₃).obj
      (e₁' ⊗ₜ[Γ(X, W)] (show (Scheme.Modules.sectionsFunctor W).obj (L₂.tensorProduct L₃).obj from
        (ContinuousMetric.tensorObjIso L₂ L₃).inv.app W
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')))) = _
    rw [ContinuousMetric.tensorSection_eq_μ W e₂ e₃]
  change _ = (m₁.tensorProduct (m₂.tensorProduct m₃)).norm W
    ((ModelMetric.tensorAssoc L₁ L₂ L₃).hom.hom.app W _) p
  rw [hhom, ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection, mul_assoc]

private theorem ofIso_eq_of_heq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X} (h : L₁ = L₂)
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂} (hm : HEq m₁ m₂) :
    m₁.ofIso (eqToIso h) = m₂ := by
  subst h; cases hm; exact ContinuousMetric.ofIso_refl m₁

private theorem updateMetric_self_heq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} {Ls : Fin n → InvertibleSheaf X}
    (ms : ∀ k, ContinuousMetric K (Ls k)) (i : Fin n) {L' : InvertibleSheaf X}
    (m' : ContinuousMetric K L') : HEq (updateMetric ms i m' i) m' := by
  change HEq (dite (i = i) _ _) m'
  split_ifs with h
  · exact cast_heq _ m'
  · exact absurd rfl h

private theorem updateMetric_of_ne_heq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} {Ls : Fin n → InvertibleSheaf X}
    (ms : ∀ k, ContinuousMetric K (Ls k)) {i k : Fin n} (hk : k ≠ i)
    {L' : InvertibleSheaf X} (m' : ContinuousMetric K L') :
    HEq (updateMetric ms i m' k) (ms k) := by
  change HEq (dite (k = i) _ _) (ms k)
  split_ifs with h
  · exact absurd h hk
  · exact cast_heq _ (ms k)

private theorem chambertLoir_congr_heq {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {Ls₁ Ls₂ : Fin n → InvertibleSheaf X}
    {ms₁ : ∀ j, ContinuousMetric K (Ls₁ j)} {ms₂ : ∀ j, ContinuousMetric K (Ls₂ j)}
    (hL : ∀ j, Ls₁ j = Ls₂ j) (hm : ∀ j, HEq (ms₁ j) (ms₂ j)) :
    μ Ls₁ ms₁ = μ Ls₂ ms₂ := by
  rw [← hμ.2.1 Ls₁ Ls₂ (fun j ↦ eqToIso (hL j)) ms₁]
  congr 1; funext j
  exact ofIso_eq_of_heq (hL j) (hm j)

private theorem chambertLoir_update_ofIso {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) (Ls : Fin n → InvertibleSheaf X)
    (ms : ∀ j, ContinuousMetric K (Ls j)) (i : Fin n) {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) (m₁ : ContinuousMetric K L₁) :
    μ (Function.update Ls i L₂) (updateMetric ms i (m₁.ofIso e)) =
      μ (Function.update Ls i L₁) (updateMetric ms i m₁) := by
  let es : ∀ j : Fin n, Function.update Ls i L₁ j ≅ Function.update Ls i L₂ j :=
    fun j ↦ if hj : j = i then
      eqToIso (by simp [hj]) ≪≫ e ≪≫ eqToIso (by simp [hj])
    else eqToIso (by simp [hj])
  rw [← hμ.2.1 _ _ es (updateMetric ms i m₁)]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj
    simp only [es, ↓reduceDIte, ← ContinuousMetric.ofIso_ofIso]
    have h1 : (updateMetric ms j m₁ j).ofIso (eqToIso (Function.update_self j L₁ Ls)) = m₁ :=
      ofIso_eq_of_heq _ (updateMetric_self_heq ms j m₁)
    rw [h1]
    exact (ofIso_eq_of_heq _ (updateMetric_self_heq ms j (m₁.ofIso e)).symm).symm
  · simp only [es, hj, ↓reduceDIte]
    exact (ofIso_eq_of_heq _ ((updateMetric_of_ne_heq ms hj m₁).trans
      (updateMetric_of_ne_heq ms hj (m₁.ofIso e)).symm)).symm

private def condMetric {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (b : Bool) {L₁ L₂ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    ContinuousMetric K (cond b L₁ L₂) :=
  match b with
  | true => m₁
  | false => m₂

private theorem isContinuousSemipositive_condMetric {K : Type u} [NormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))] (b : Bool)
    {L₁ L₂ : InvertibleSheaf X} {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsContinuousSemipositive K m₁) (hm₂ : IsContinuousSemipositive K m₂) :
    IsContinuousSemipositive K (condMetric b m₁ m₂) := by
  cases b
  · exact hm₂
  · exact hm₁

private theorem condMetric_true_heq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {b : Bool} (hb : b = true) {L₁ L₂ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    HEq (condMetric b m₁ m₂) m₁ := by subst hb; rfl

private theorem condMetric_false_heq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {b : Bool} (hb : b = false) {L₁ L₂ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    HEq (condMetric b m₁ m₂) m₂ := by subst hb; rfl

private theorem condMetric_congr_heq {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {b₁ b₂ : Bool} (hb : b₁ = b₂) {L₁ L₂ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    HEq (condMetric b₁ m₁ m₂) (condMetric b₂ m₁ m₂) := by subst hb; rfl

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- A **semipositive difference decomposition** of a continuous metric `m` on an invertible sheaf
`L` over `X^{\mathrm{an}}`: expresses `(L, m)` as `(posSheaf, posMetric) ⊗ (negSheaf, negMetric)⁻¹`
for two Zhang continuous semipositive metrized line bundles via `iso : L ⊗ negSheaf ≅ posSheaf`. -/
structure IntegrableMetricDecomp {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) where
  /-- Positive numerator invertible sheaf `L⁺`. -/
  posSheaf : InvertibleSheaf X
  /-- Negative denominator invertible sheaf `L⁻`. -/
  negSheaf : InvertibleSheaf X
  /-- Continuous metric `m⁺` on `L⁺`. -/
  posMetric : ContinuousMetric K posSheaf
  /-- Continuous metric `m⁻` on `L⁻`. -/
  negMetric : ContinuousMetric K negSheaf
  /-- Zhang continuous semipositivity of `m⁺`. -/
  isSemipositive_pos : IsContinuousSemipositive K posMetric
  /-- Zhang continuous semipositivity of `m⁻`. -/
  isSemipositive_neg : IsContinuousSemipositive K negMetric
  /-- Line-bundle isomorphism `L ⊗ L⁻ ≅ L⁺`. -/
  iso : L.tensorProduct negSheaf ≅ posSheaf
  /-- Compatibility `(m ⊗ m⁻).ofIso iso = m⁺`. -/
  metric_eq : (m.tensorProduct negMetric).ofIso iso = posMetric

/-- A continuous metric `m` on `L` is **integrable** (or **DSP**, difference of semipositive
metrics) if it admits a semipositive difference decomposition `IntegrableMetricDecomp K m`. -/
def IsIntegrableMetric {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) : Prop :=
  Nonempty (IntegrableMetricDecomp K m)

/-- Definitional unfolding of `IsIntegrableMetric`. -/
theorem isIntegrableMetric_def {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    IsIntegrableMetric K m = Nonempty (IntegrableMetricDecomp K m) := by rfl

/-- Equivalence characterization of `IsIntegrableMetric`. -/
@[grind =]
theorem isIntegrableMetric_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    IsIntegrableMetric K m ↔ Nonempty (IntegrableMetricDecomp K m) := by rfl

variable {K}

/-- Canonical semipositive difference decomposition `(L^{⊗ 2}, m^2) ⊗ (L, m)⁻¹` of any continuous
semipositive metric `m` on an arbitrary `K`-scheme `X`. -/
noncomputable def IsContinuousSemipositive.toIntegrableMetricDecomp {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsContinuousSemipositive K m) : IntegrableMetricDecomp K m where
  posSheaf := L.npow 2
  negSheaf := L
  posMetric := m.pow 2
  negMetric := m
  isSemipositive_pos := hm.pow (by omega)
  isSemipositive_neg := hm
  iso := ModelMetric.tensorCongrLeft (ModelMetric.tensorTrivialLeft L).symm
  metric_eq := by
    change (m.tensorProduct m).ofIso
      (ModelMetric.tensorCongrLeft (ModelMetric.tensorTrivialLeft L).symm) =
      (m.pow 1).tensorProduct m
    rw [← ModelMetric.tensorProduct_ofIso_left, ← ModelMetric.pow_one_eq_ofIso]; rfl

/-- Every Zhang continuous semipositive metric is integrable. -/
theorem IsContinuousSemipositive.isIntegrableMetric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m) :
    IsIntegrableMetric K m :=
  ⟨IsContinuousSemipositive.toIntegrableMetricDecomp hm⟩

/-- Transport an integrable metric decomposition along an isomorphism `e : L₁ ≅ L₂`. -/
noncomputable def IntegrableMetricDecomp.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m : ContinuousMetric K L₁}
    (d : IntegrableMetricDecomp K m) (e : L₁ ≅ L₂) :
    IntegrableMetricDecomp K (m.ofIso e) where
  posSheaf := d.posSheaf
  negSheaf := d.negSheaf
  posMetric := d.posMetric
  negMetric := d.negMetric
  isSemipositive_pos := d.isSemipositive_pos
  isSemipositive_neg := d.isSemipositive_neg
  iso := ModelMetric.tensorCongrLeft e.symm ≪≫ d.iso
  metric_eq := by
    rw [← ContinuousMetric.ofIso_ofIso, ← ModelMetric.tensorProduct_ofIso_left,
      ContinuousMetric.ofIso_ofIso, Iso.self_symm_id, ContinuousMetric.ofIso_refl, d.metric_eq]

/-- Integrability of continuous metrics is preserved under invertible-sheaf isomorphisms. -/
theorem IsIntegrableMetric.ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m : ContinuousMetric K L₁}
    (hm : IsIntegrableMetric K m) (e : L₁ ≅ L₂) :
    IsIntegrableMetric K (m.ofIso e) :=
  let ⟨d⟩ := hm; ⟨d.ofIso e⟩

/-- Existence of an integrable metric on any invertible sheaf over `X` implies that `X` admits a
proper flat model over `Spec 𝒪_K`. -/
theorem IsIntegrableMetric.exists_isProperFlatModelOver {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsIntegrableMetric K m) :
    ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K)))) (j : X ⟶ 𝒳),
      IsProperFlatModelOver K X 𝒳 j :=
  let ⟨d⟩ := hm; d.isSemipositive_pos.exists_isProperFlatModelOver

end IntegrableMetrics

section IntegrableMetricsNontrivial

/-- Twist an integrable metric decomposition by a constant real shift `c` on compact
`X^{\mathrm{an}}`. -/
noncomputable def IntegrableMetricDecomp.twistConst {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (d : IntegrableMetricDecomp K m) (c : ℝ) :
    IntegrableMetricDecomp K (m.twist (ContinuousMap.const _ c)) where
  posSheaf := d.posSheaf
  negSheaf := d.negSheaf
  posMetric := d.posMetric.twist (ContinuousMap.const _ c)
  negMetric := d.negMetric
  isSemipositive_pos := d.isSemipositive_pos.twist_const c
  isSemipositive_neg := d.isSemipositive_neg
  iso := d.iso
  metric_eq := by
    have hrel := ContinuousMetric.relPotential_tensorProduct m
      (m.twist (ContinuousMap.const _ c)) d.negMetric d.negMetric
    rw [ContinuousMetric.relPotential_twist, ContinuousMetric.relPotential_self, add_zero] at hrel
    have htw := ContinuousMetric.twist_relPotential (m.tensorProduct d.negMetric)
      ((m.twist (ContinuousMap.const _ c)).tensorProduct d.negMetric)
    rw [hrel] at htw
    rw [← htw, ContinuousMetric.ofIso_twist, d.metric_eq]

/-- Integrability of continuous metrics is preserved under constant twists on compact
`X^{\mathrm{an}}`. -/
theorem IsIntegrableMetric.twist_const {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {L : InvertibleSheaf X}
    {m : ContinuousMetric K L} (hm : IsIntegrableMetric K m) (c : ℝ) :
    IsIntegrableMetric K (m.twist (ContinuousMap.const _ c)) :=
  let ⟨d⟩ := hm; ⟨d.twistConst c⟩

/-- Base-case witness: on `Spec K` over any nontrivially normed ultrametric field `K`, every
continuous metric on `𝒪_{Spec K}` is integrable. -/
theorem isIntegrableMetric_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    IsIntegrableMetric K m :=
  IsContinuousSemipositive.isIntegrableMetric (isContinuousSemipositive_spec_self K m)

/-- Sharpness witness: on the non-proper affine line `𝔸¹_K = Spec K[T]`, no continuous metric on
any invertible sheaf is integrable. -/
theorem not_isIntegrableMetric_affineLine (K : Type u) [NormedField K] [IsUltrametricDist K] :
    let _ : Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) :=
      { hom := Spec.map (CommRingCat.ofHom Polynomial.C) }
    ∀ {L : InvertibleSheaf (Spec (.of (Polynomial K)))} (m : ContinuousMetric K L),
      ¬ IsIntegrableMetric K m := by
  intro overAff _ m hm
  let _ : Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) := overAff
  obtain ⟨𝒳, _, j, h𝒳⟩ := hm.exists_isProperFlatModelOver
  exact not_isProperFlatModelOver_affineLine K 𝒳 j h𝒳

end IntegrableMetricsNontrivial

section SignedChambertLoir

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- Convert a `FiniteMeasure α` into a `SignedMeasure α`. -/
noncomputable def finiteMeasureToSignedMeasure {α : Type*} [MeasurableSpace α]
    (ν : FiniteMeasure α) : SignedMeasure α :=
  (ν : Measure α).toSignedMeasure

private theorem finiteMeasureToSignedMeasure_add {α : Type*} [MeasurableSpace α]
    (ν₁ ν₂ : FiniteMeasure α) :
    finiteMeasureToSignedMeasure (ν₁ + ν₂) =
      finiteMeasureToSignedMeasure ν₁ + finiteMeasureToSignedMeasure ν₂ :=
  Measure.toSignedMeasure_add (ν₁ : Measure α) (ν₂ : Measure α)

/-- Multilinear `2^n`-term **signed Chambert–Loir measure** `c_1(L_1, m_1) ∧ ⋯ ∧ c_1(L_n, m_n)`
associated to semipositive difference decompositions `D i` of an `n`-tuple of metrics. -/
noncomputable def signedChambertLoirMeasure {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {Ls : Fin n → InvertibleSheaf X}
    {ms : ∀ i, ContinuousMetric K (Ls i)}
    (D : ∀ i : Fin n, IntegrableMetricDecomp K (ms i)) :
    SignedMeasure (X.BerkovichAnalytification K) := by
  classical
  exact ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) •
    finiteMeasureToSignedMeasure
      (μ (fun i ↦ cond (decide (i ∈ S)) (D i).posSheaf (D i).negSheaf)
        (fun i ↦ condMetric (decide (i ∈ S)) (D i).posMetric (D i).negMetric))

/-- Pure **signed Monge–Ampère measure** `c_1(L, m)^{\wedge n}` of an integrable metric
decomposition `d`. -/
noncomputable def signedMongeAmpereMeasure {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (d : IntegrableMetricDecomp K m) :
    SignedMeasure (X.BerkovichAnalytification K) :=
  signedChambertLoirMeasure μ (fun _ ↦ d)

/-- **Single-Coordinate Decomposition Independence**: for any valid Chambert–Loir measure family
`μ` and continuous semipositive background tuple `ms`, replacing a semipositive difference
decomposition `(d₁.posMetric, d₁.negMetric)` of `m` in coordinate `i` by any second decomposition
`(d₂.posMetric, d₂.negMetric)` yields the exact same signed measure difference. -/
theorem signedChambertLoirCoordDiff_eq {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {μ : ChambertLoirFamily K X n} (hμ : IsChambertLoirMeasureFamily K n μ)
    {Ls : Fin n → InvertibleSheaf X} {ms : ∀ k, ContinuousMetric K (Ls k)}
    (hms : ∀ k, IsContinuousSemipositive K (ms k)) (i : Fin n)
    {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (d₁ d₂ : IntegrableMetricDecomp K m) :
    finiteMeasureToSignedMeasure (μ (Function.update Ls i d₁.posSheaf)
        (updateMetric ms i d₁.posMetric)) -
      finiteMeasureToSignedMeasure (μ (Function.update Ls i d₁.negSheaf)
        (updateMetric ms i d₁.negMetric)) =
    finiteMeasureToSignedMeasure (μ (Function.update Ls i d₂.posSheaf)
        (updateMetric ms i d₂.posMetric)) -
      finiteMeasureToSignedMeasure (μ (Function.update Ls i d₂.negSheaf)
        (updateMetric ms i d₂.negMetric)) := by
  let N₁ := d₁.negSheaf
  let N₂ := d₂.negSheaf
  let swapIso : (L.tensorProduct N₁).tensorProduct N₂ ≅
      (L.tensorProduct N₂).tensorProduct N₁ :=
    ModelMetric.tensorAssoc L N₁ N₂ ≪≫
      ModelMetric.tensorCongrRight (tensorComm N₁ N₂) ≪≫
      (ModelMetric.tensorAssoc L N₂ N₁).symm
  let crossIso : d₁.posSheaf.tensorProduct N₂ ≅ d₂.posSheaf.tensorProduct N₁ :=
    ModelMetric.tensorCongrLeft d₁.iso.symm ≪≫ swapIso ≪≫
      ModelMetric.tensorCongrLeft d₂.iso
  have hswap_metric : ((m.tensorProduct d₁.negMetric).tensorProduct d₂.negMetric).ofIso swapIso =
      (m.tensorProduct d₂.negMetric).tensorProduct d₁.negMetric := by
    dsimp only [swapIso, N₁, N₂]
    rw [← ContinuousMetric.ofIso_ofIso,
      tensorProduct_assoc_eq m d₁.negMetric d₂.negMetric]
    have hcancel : ((m.tensorProduct (d₁.negMetric.tensorProduct d₂.negMetric)).ofIso
        (ModelMetric.tensorAssoc L d₁.negSheaf d₂.negSheaf).symm).ofIso
        (ModelMetric.tensorAssoc L d₁.negSheaf d₂.negSheaf) =
        m.tensorProduct (d₁.negMetric.tensorProduct d₂.negMetric) := by
      rw [ContinuousMetric.ofIso_ofIso, Iso.symm_self_id, ContinuousMetric.ofIso_refl]
    rw [hcancel, ← ContinuousMetric.ofIso_ofIso, ← ModelMetric.tensorProduct_ofIso_right,
      tensorProduct_comm, ← tensorProduct_assoc_eq]
  have hcross_metric : (d₁.posMetric.tensorProduct d₂.negMetric).ofIso crossIso =
      d₂.posMetric.tensorProduct d₁.negMetric := by
    dsimp only [crossIso]
    rw [← ContinuousMetric.ofIso_ofIso, ← ModelMetric.tensorProduct_ofIso_left, ← d₁.metric_eq,
      ContinuousMetric.ofIso_ofIso, Iso.self_symm_id, ContinuousMetric.ofIso_refl,
      ← ContinuousMetric.ofIso_ofIso, hswap_metric,
      ← ModelMetric.tensorProduct_ofIso_left, d₂.metric_eq]
  have hadd₁ := hμ.2.2.1 Ls ms i d₁.posMetric d₂.negMetric hms d₁.isSemipositive_pos
    d₂.isSemipositive_neg
  have hadd₂ := hμ.2.2.1 Ls ms i d₂.posMetric d₁.negMetric hms d₂.isSemipositive_pos
    d₁.isSemipositive_neg
  have hiso_eq : μ (Function.update Ls i (d₂.posSheaf.tensorProduct N₁))
      (updateMetric ms i (d₂.posMetric.tensorProduct d₁.negMetric)) =
      μ (Function.update Ls i (d₁.posSheaf.tensorProduct N₂))
        (updateMetric ms i (d₁.posMetric.tensorProduct d₂.negMetric)) := by
    rw [← hcross_metric]
    exact chambertLoir_update_ofIso hμ Ls ms i crossIso _
  have hsum_eq : finiteMeasureToSignedMeasure
        (μ (Function.update Ls i d₁.posSheaf) (updateMetric ms i d₁.posMetric)) +
      finiteMeasureToSignedMeasure
        (μ (Function.update Ls i d₂.negSheaf) (updateMetric ms i d₂.negMetric)) =
      finiteMeasureToSignedMeasure
        (μ (Function.update Ls i d₂.posSheaf) (updateMetric ms i d₂.posMetric)) +
      finiteMeasureToSignedMeasure
        (μ (Function.update Ls i d₁.negSheaf) (updateMetric ms i d₁.negMetric)) := by
    rw [← finiteMeasureToSignedMeasure_add, ← finiteMeasureToSignedMeasure_add, ← hadd₁, ← hadd₂,
      hiso_eq]
  exact sub_eq_sub_iff_add_eq_add.mpr hsum_eq

end SignedChambertLoir

/-! ### 2. Monge–Ampère Homogeneity, Lipschitz Bounds, and Aubin–Mabuchi Functionals -/

section MongeAmpereAndEnergies

private theorem finiteMeasure_univ_coe_eq_real {α : Type*} [MeasurableSpace α]
    (ν : FiniteMeasure α) : ((ν Set.univ : ℝ≥0) : ℝ) = (ν : Measure α).real Set.univ := by
  rw [Measure.real, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- Whenever an `n`-tuple `Ls` of invertible sheaves admits Zhang continuous semipositive metrics
and `X` carries a valid Chambert–Loir measure family, `snapperIntersection K n Ls` is nonnegative.
-/
theorem snapperIntersection_nonneg_of_semipositive {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) (Ls : Fin n → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i)) (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    0 ≤ snapperIntersection K n Ls := by
  have hmass := hμ.2.2.2.1 Ls ms hms
  have hreal_nonneg : 0 ≤ (μ Ls ms : Measure (X.BerkovichAnalytification K)).real Set.univ :=
    ENNReal.toReal_nonneg
  rw [hmass] at hreal_nonneg
  exact_mod_cast hreal_nonneg

/-- Slotwise tensor-power homogeneity of Chambert–Loir measures: replacing `(L, m)` by
`(L^{⊗ k}, m^k)` (`k ≥ 1`) in slot `i` scales the measure by `k`. -/
theorem chambertLoir_update_pow {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {Ls : Fin n → InvertibleSheaf X}
    {ms : ∀ j, ContinuousMetric K (Ls j)} (hms : ∀ j, IsContinuousSemipositive K (ms j))
    (i : Fin n) {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsContinuousSemipositive K m) :
    ∀ {k : ℕ}, 0 < k →
      μ (Function.update Ls i (L.npow k)) (updateMetric ms i (m.pow k)) =
        (k : ℝ≥0) • μ (Function.update Ls i L) (updateMetric ms i m) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk_pos
    · rw [Nat.cast_one, one_smul, ModelMetric.pow_one_eq_ofIso]
      exact chambertLoir_update_ofIso hμ Ls ms i (ModelMetric.tensorTrivialLeft L).symm m
    · have hadd := hμ.2.2.1 Ls ms i (m.pow k) m hms (hm.pow hk_pos) hm
      change μ (Function.update Ls i ((L.npow k).tensorProduct L))
        (updateMetric ms i ((m.pow k).tensorProduct m)) = _
      rw [hadd, ih hk_pos, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- Pure **Monge–Ampère Tensor-Power Homogeneity**: for `k ≥ 1` and continuous semipositive `m`,
`c_1(L^{⊗ k}, m^k)^{\wedge n} = k^n • c_1(L, m)^{\wedge n}`. -/
theorem mongeAmpereMeasure_pow {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsContinuousSemipositive K m) {k : ℕ} (hk : 0 < k) :
    mongeAmpereMeasure μ (m.pow k) = (k ^ n : ℝ≥0) • mongeAmpereMeasure μ m := by
  have hstep : ∀ r : ℕ, r ≤ n →
      μ (fun i : Fin n ↦ cond (decide ((i : ℕ) < r)) (L.npow k) L)
        (fun i : Fin n ↦ condMetric (decide ((i : ℕ) < r)) (m.pow k) m) =
      (k ^ r : ℝ≥0) • mongeAmpereMeasure μ m := by
    intro r hr
    induction r with
    | zero =>
      simp only [pow_zero, one_smul]
      rfl
    | succ r ihr =>
      have hrlt : r < n := Nat.lt_of_succ_le hr
      let idx : Fin n := ⟨r, hrlt⟩
      let Ls_r : Fin n → InvertibleSheaf X :=
        fun i ↦ cond (decide ((i : ℕ) < r)) (L.npow k) L
      let ms_r : ∀ i : Fin n, ContinuousMetric K (Ls_r i) :=
        fun i ↦ condMetric (decide ((i : ℕ) < r)) (m.pow k) m
      have hms_r : ∀ i : Fin n, IsContinuousSemipositive K (ms_r i) := fun i ↦
        isContinuousSemipositive_condMetric (decide ((i : ℕ) < r)) (hm.pow hk) hm
      have h1 : μ (fun i : Fin n ↦ cond (decide ((i : ℕ) < r + 1)) (L.npow k) L)
          (fun i : Fin n ↦ condMetric (decide ((i : ℕ) < r + 1)) (m.pow k) m) =
          μ (Function.update Ls_r idx (L.npow k)) (updateMetric ms_r idx (m.pow k)) := by
        refine chambertLoir_congr_heq hμ (fun i ↦ ?_) (fun i ↦ ?_)
        · by_cases hi : i = idx
          · subst hi; simp [idx]
          · have hne : (i : ℕ) ≠ r := fun heq ↦ hi (Fin.ext heq)
            have hiff : (i : ℕ) < r + 1 ↔ (i : ℕ) < r := by omega
            simp [Ls_r, hi, hiff]
        · by_cases hi : i = idx
          · subst hi
            exact (condMetric_true_heq (decide_eq_true (Nat.lt_succ_self r)) (m.pow k) m).trans
              (updateMetric_self_heq ms_r idx (m.pow k)).symm
          · have hne : (i : ℕ) ≠ r := fun heq ↦ hi (Fin.ext heq)
            have hbeq : decide ((i : ℕ) < r + 1) = decide ((i : ℕ) < r) :=
              decide_eq_decide.mpr (by omega)
            exact (condMetric_congr_heq hbeq (m.pow k) m).trans
              (updateMetric_of_ne_heq ms_r hi (m.pow k)).symm
      have h2 : μ (Function.update Ls_r idx L) (updateMetric ms_r idx m) = μ Ls_r ms_r := by
        refine chambertLoir_congr_heq hμ (fun i ↦ ?_) (fun i ↦ ?_)
        · by_cases hi : i = idx
          · subst hi; simp [idx, Ls_r]
          · simp [hi]
        · by_cases hi : i = idx
          · subst hi
            exact (updateMetric_self_heq ms_r idx m).trans
              (condMetric_false_heq (decide_eq_false (Nat.lt_irrefl r)) (m.pow k) m).symm
          · exact updateMetric_of_ne_heq ms_r hi m
      rw [h1, chambertLoir_update_pow hμ hms_r idx hm hk, h2, ihr (Nat.le_of_succ_le hr),
        smul_smul, pow_succ']
  have hfin := hstep n le_rfl
  rw [← hfin, mongeAmpereMeasure_apply]
  refine chambertLoir_congr_heq hμ (fun i ↦ by simp [i.is_lt]) (fun i ↦ ?_)
  exact (condMetric_true_heq (decide_eq_true i.is_lt) (m.pow k) m).symm

end MongeAmpereAndEnergies

section MongeAmpereTwistConst1

private theorem chambertLoir_mixed_twist_const {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {L : InvertibleSheaf X}
    {m₁ m₂ : ContinuousMetric K L} (hm₁ : IsContinuousSemipositive K m₁)
    (hm₂ : IsContinuousSemipositive K m₂) (j : ℕ) (c : ℝ) :
    μ (fun _ ↦ L) (fun i : Fin n ↦
      if (i : ℕ) < j then m₁.twist (ContinuousMap.const _ c) else m₂) =
      μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < j then m₁ else m₂) := by
  have hstep : ∀ r : ℕ, r ≤ min j n →
      μ (fun _ ↦ L) (fun i : Fin n ↦
        if (i : ℕ) < r then m₁.twist (ContinuousMap.const _ c)
        else if (i : ℕ) < j then m₁ else m₂) =
      μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < j then m₁ else m₂) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      have hr_lt_n : r < n := lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans (min_le_right j n))
      have hr_lt_j : r < j := lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans (min_le_left j n))
      let idx : Fin n := ⟨r, hr_lt_n⟩
      let ms : Fin n → ContinuousMetric K L := fun i ↦
        if (i : ℕ) < r then m₁.twist (ContinuousMap.const _ c)
        else if (i : ℕ) < j then m₁ else m₂
      have hms : ∀ i : Fin n, IsContinuousSemipositive K (ms i) := fun i ↦ by
        dsimp only [ms]; split_ifs
        · exact hm₁.twist_const c
        · exact hm₁
        · exact hm₂
      have hcongr : (fun i : Fin n ↦
            if (i : ℕ) < r + 1 then m₁.twist (ContinuousMap.const _ c)
            else if (i : ℕ) < j then m₁ else m₂) =
          (fun i : Fin n ↦ if i = idx then (ms i).twist (ContinuousMap.const _ c) else ms i) := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [idx, ms, hr_lt_j]
        · have hne : (i : ℕ) ≠ r := fun heq ↦ hi (Fin.ext heq)
          have hiff : (i : ℕ) < r + 1 ↔ (i : ℕ) < r := by omega
          simp [ms, hi, hiff]
      rw [hcongr, hμ.2.2.2.2.1 (fun _ ↦ L) ms idx c hms, ihr (Nat.le_of_succ_le hr)]
  have hfin := hstep (min j n) le_rfl
  convert hfin using 2
  funext i
  by_cases hij : (i : ℕ) < j
  · simp [hij, lt_min hij i.is_lt]
  · simp [hij, show ¬ (i : ℕ) < min j n from fun h ↦ hij (lt_of_lt_of_le h (min_le_left j n))]

/-- **Constant-Twist Shift Formula for Chambert–Loir Energy**: twisting `m₁` by a constant `c`
shifts `chambertLoirEnergy μ m₁ m₂` by `-c * (L^n)` (`relPotential` of `m₁.twist c` vs `m₂` is
`m₁.relPotential m₂ - c`). -/
theorem chambertLoirEnergy_twist_const_left {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {L : InvertibleSheaf X}
    {m₁ m₂ : ContinuousMetric K L} (hm₁ : IsContinuousSemipositive K m₁)
    (hm₂ : IsContinuousSemipositive K m₂) (c : ℝ) :
    chambertLoirEnergy μ (m₁.twist (ContinuousMap.const _ c)) m₂ =
      chambertLoirEnergy μ m₁ m₂ - c * (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
  have hpot : (m₁.twist (ContinuousMap.const _ c)).relPotential m₂ =
      m₁.relPotential m₂ + ContinuousMap.const _ (-c) := by
    have h := ContinuousMetric.relPotential_add_relPotential
      (m₁.twist (ContinuousMap.const _ c)) m₁ m₂
    have h1 : (m₁.twist (ContinuousMap.const _ c)).relPotential m₁ =
        ContinuousMap.const _ (-c) := by
      rw [ContinuousMetric.relPotential_symm m₁, ContinuousMetric.relPotential_twist]
      ext p; simp
    rw [← h, h1, add_comm]
  rw [chambertLoirEnergy_def, chambertLoirEnergy_def]
  have hsum : (∑ j : Fin (n + 1),
      (μ (fun _ ↦ L) (fun i : Fin n ↦
        if (i : ℕ) < (j : ℕ) then m₁.twist (ContinuousMap.const _ c) else m₂)).integralContinuous
        ((m₁.twist (ContinuousMap.const _ c)).relPotential m₂)) =
      (∑ j : Fin (n + 1),
        (μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
          (m₁.relPotential m₂)) +
      ((n : ℝ) + 1) * (-c * (snapperIntersection K n (fun _ ↦ L) : ℝ)) := by
    have hcongr : ∀ j : Fin (n + 1),
        (μ (fun _ ↦ L) (fun i : Fin n ↦
          if (i : ℕ) < (j : ℕ) then m₁.twist (ContinuousMap.const _ c) else m₂)).integralContinuous
          ((m₁.twist (ContinuousMap.const _ c)).relPotential m₂) =
        (μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
          (m₁.relPotential m₂) + (-c * (snapperIntersection K n (fun _ ↦ L) : ℝ)) := by
      intro j
      rw [chambertLoir_mixed_twist_const hμ hm₁ hm₂ (j : ℕ) c, hpot,
        FiniteMeasure.integralContinuous_add_right, FiniteMeasure.integralContinuous_const,
        finiteMeasure_univ_coe_eq_real]
      have hsp : ∀ i : Fin n,
          IsContinuousSemipositive K (if (i : ℕ) < (j : ℕ) then m₁ else m₂) := fun i ↦ by
        split_ifs <;> assumption
      rw [hμ.2.2.2.1 (fun _ ↦ L) _ hsp]
    simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hsum, mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  ring

end MongeAmpereTwistConst1

section AubinMabuchiEnergies

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- **Uniform Lipschitz Bound for Chambert–Loir Energy**: on compact `X^{\mathrm{an}}`, for
continuous semipositive metrics `m₁, m₂`, `|E(L, m₁, m₂)| ≤ d(m₁, m₂) * (L^n)`. -/
theorem abs_chambertLoirEnergy_le [CompactSpace (X.BerkovichAnalytification K)] {n : ℕ}
    {μ : ChambertLoirFamily K X n} (hμ : IsChambertLoirMeasureFamily K n μ)
    {L : InvertibleSheaf X} {m₁ m₂ : ContinuousMetric K L}
    (hm₁ : IsContinuousSemipositive K m₁) (hm₂ : IsContinuousSemipositive K m₂) :
    |chambertLoirEnergy μ m₁ m₂| ≤
      m₁.metricDist m₂ * (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
  rw [chambertLoirEnergy_def, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hnorm_le : ‖m₁.relPotential m₂‖ ≤ m₁.metricDist m₂ :=
    (ContinuousMap.norm_le _ (m₁.metricDist_nonneg m₂)).mpr fun p ↦
      m₁.abs_relPotential_le_metricDist m₂ p
  have hterm : ∀ j : Fin (n + 1),
      |(μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
        (m₁.relPotential m₂)| ≤
        m₁.metricDist m₂ * (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
    intro j
    let ν := μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)
    have hsp : ∀ i : Fin n, IsContinuousSemipositive K (if (i : ℕ) < (j : ℕ) then m₁ else m₂) :=
      fun i ↦ by split_ifs <;> assumption
    have hmass : ((ν Set.univ : ℝ≥0) : ℝ) = (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
      rw [finiteMeasure_univ_coe_eq_real]
      exact hμ.2.2.2.1 (fun _ ↦ L) _ hsp
    calc |ν.integralContinuous (m₁.relPotential m₂)|
        ≤ ‖m₁.relPotential m₂‖ * (ν Set.univ : ℝ) := ν.abs_integralContinuous_le _
      _ ≤ m₁.metricDist m₂ * (ν Set.univ : ℝ) :=
          mul_le_mul_of_nonneg_right hnorm_le (NNReal.coe_nonneg _)
      _ = m₁.metricDist m₂ * (snapperIntersection K n (fun _ ↦ L) : ℝ) := by rw [hmass]
  calc ((n : ℝ) + 1)⁻¹ * |∑ j : Fin (n + 1),
        (μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
          (m₁.relPotential m₂)|
      ≤ ((n : ℝ) + 1)⁻¹ * ∑ j : Fin (n + 1),
          |(μ (fun _ ↦ L) (fun i : Fin n ↦
            if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous (m₁.relPotential m₂)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _j : Fin (n + 1),
          (m₁.metricDist m₂ * (snapperIntersection K n (fun _ ↦ L) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = m₁.metricDist m₂ * (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Geometric **Aubin–Mabuchi `I`-functional** on pairs of continuous metrics:
`I(m₁, m₂) = ∫ (m₁.relPotential m₂) d c_1(L, m₂)^n - ∫ (m₁.relPotential m₂) d c_1(L, m₁)^n`. -/
noncomputable def metricAubinMabuchiI {n : ℕ} (μ : ChambertLoirFamily K X n)
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) : ℝ :=
  (mongeAmpereMeasure μ m₂).integralContinuous (m₁.relPotential m₂) -
    (mongeAmpereMeasure μ m₁).integralContinuous (m₁.relPotential m₂)

/-- Geometric **Aubin–Mabuchi `J`-functional** on pairs of continuous metrics:
`J(m₁, m₂) = ∫ (m₂.relPotential m₁) d c_1(L, m₁)^n - E(L, m₂, m₁)`. -/
noncomputable def metricAubinMabuchiJ {n : ℕ} (μ : ChambertLoirFamily K X n)
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) : ℝ :=
  (mongeAmpereMeasure μ m₁).integralContinuous (m₂.relPotential m₁) -
    chambertLoirEnergy μ m₂ m₁

omit [IsUltrametricDist K] in
/-- `metricAubinMabuchiI` vanishes on the diagonal. -/
@[simp, grind =]
theorem metricAubinMabuchiI_self {n : ℕ} (μ : ChambertLoirFamily K X n)
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    metricAubinMabuchiI μ m m = 0 := by
  simp [metricAubinMabuchiI, ContinuousMetric.relPotential_self,
    FiniteMeasure.integralContinuous_zero_fun]

omit [IsUltrametricDist K] in
/-- `metricAubinMabuchiJ` vanishes on the diagonal. -/
@[simp, grind =]
theorem metricAubinMabuchiJ_self {n : ℕ} (μ : ChambertLoirFamily K X n)
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    metricAubinMabuchiJ μ m m = 0 := by
  simp [metricAubinMabuchiJ, ContinuousMetric.relPotential_self, chambertLoirEnergy_self,
    FiniteMeasure.integralContinuous_zero_fun]

omit [IsUltrametricDist K] in
/-- Symmetry `I(m₁, m₂) = I(m₂, m₁)` of `metricAubinMabuchiI`. -/
theorem metricAubinMabuchiI_symm {n : ℕ} (μ : ChambertLoirFamily K X n)
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) :
    metricAubinMabuchiI μ m₁ m₂ = metricAubinMabuchiI μ m₂ m₁ := by
  have hneg : ∀ (ν : FiniteMeasure (X.BerkovichAnalytification K))
      (f : C(X.BerkovichAnalytification K, ℝ)),
      ν.integralContinuous (-f) = -ν.integralContinuous f := fun ν f ↦ by
    simpa using ν.integralContinuous_smul_right f (-1 : ℝ)
  rw [metricAubinMabuchiI, metricAubinMabuchiI, ContinuousMetric.relPotential_symm m₁ m₂,
    hneg, hneg]
  ring

/-- Fundamental identity `J(m₁, m₂) + J(m₂, m₁) = I(m₁, m₂)` for any valid Chambert–Loir measure
family. -/
theorem metricAubinMabuchiJ_add_symm {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {L : InvertibleSheaf X}
    (m₁ m₂ : ContinuousMetric K L) :
    metricAubinMabuchiJ μ m₁ m₂ + metricAubinMabuchiJ μ m₂ m₁ =
      metricAubinMabuchiI μ m₁ m₂ := by
  have hneg : ∀ (ν : FiniteMeasure (X.BerkovichAnalytification K))
      (f : C(X.BerkovichAnalytification K, ℝ)),
      ν.integralContinuous (-f) = -ν.integralContinuous f := fun ν f ↦ by
    simpa using ν.integralContinuous_smul_right f (-1 : ℝ)
  rw [metricAubinMabuchiJ, metricAubinMabuchiJ, metricAubinMabuchiI,
    chambertLoirEnergy_symm hμ m₁ m₂, ContinuousMetric.relPotential_symm m₁ m₂, hneg]
  ring

end AubinMabuchiEnergies

section MongeAmpereTwistConst2

/-- Invariance of `metricAubinMabuchiI` under independent constant twists `(c₁, c₂)` of
continuous semipositive metrics `m₁, m₂` on compact `X^{\mathrm{an}}`. -/
theorem metricAubinMabuchiI_twist_const {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)] {n : ℕ} {μ : ChambertLoirFamily K X n}
    (hμ : IsChambertLoirMeasureFamily K n μ) {L : InvertibleSheaf X}
    {m₁ m₂ : ContinuousMetric K L} (hm₁ : IsContinuousSemipositive K m₁)
    (hm₂ : IsContinuousSemipositive K m₂) (c₁ c₂ : ℝ) :
    metricAubinMabuchiI μ (m₁.twist (ContinuousMap.const _ c₁))
      (m₂.twist (ContinuousMap.const _ c₂)) = metricAubinMabuchiI μ m₁ m₂ := by
  have hma₁ : mongeAmpereMeasure μ (m₁.twist (ContinuousMap.const _ c₁)) =
      mongeAmpereMeasure μ m₁ := by
    simpa only [Fin.is_lt, ↓reduceIte, mongeAmpereMeasure_apply] using
      chambertLoir_mixed_twist_const hμ hm₁ hm₁ n c₁
  have hma₂ : mongeAmpereMeasure μ (m₂.twist (ContinuousMap.const _ c₂)) =
      mongeAmpereMeasure μ m₂ := by
    simpa only [Fin.is_lt, ↓reduceIte, mongeAmpereMeasure_apply] using
      chambertLoir_mixed_twist_const hμ hm₂ hm₂ n c₂
  have hpot : (m₁.twist (ContinuousMap.const _ c₁)).relPotential
      (m₂.twist (ContinuousMap.const _ c₂)) =
      m₁.relPotential m₂ + ContinuousMap.const _ (c₂ - c₁) := by
    have ha := ContinuousMetric.relPotential_add_relPotential
      (m₁.twist (ContinuousMap.const _ c₁)) m₁ (m₂.twist (ContinuousMap.const _ c₂))
    have hb := ContinuousMetric.relPotential_add_relPotential
      m₁ m₂ (m₂.twist (ContinuousMap.const _ c₂))
    have hc₁ : (m₁.twist (ContinuousMap.const _ c₁)).relPotential m₁ =
        ContinuousMap.const _ (-c₁) := by
      rw [ContinuousMetric.relPotential_symm m₁, ContinuousMetric.relPotential_twist]
      ext p; simp
    rw [ContinuousMetric.relPotential_twist] at hb
    rw [← ha, ← hb, hc₁]; ext p; simp; ring
  have hmass₁ : ((mongeAmpereMeasure μ m₁ Set.univ : ℝ≥0) : ℝ) =
      (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
    rw [finiteMeasure_univ_coe_eq_real, mongeAmpereMeasure_apply]
    exact hμ.2.2.2.1 (fun _ ↦ L) (fun _ ↦ m₁) (fun _ ↦ hm₁)
  have hmass₂ : ((mongeAmpereMeasure μ m₂ Set.univ : ℝ≥0) : ℝ) =
      (snapperIntersection K n (fun _ ↦ L) : ℝ) := by
    rw [finiteMeasure_univ_coe_eq_real, mongeAmpereMeasure_apply]
    exact hμ.2.2.2.1 (fun _ ↦ L) (fun _ ↦ m₂) (fun _ ↦ hm₂)
  rw [metricAubinMabuchiI, metricAubinMabuchiI, hma₁, hma₂, hpot,
    FiniteMeasure.integralContinuous_add_right, FiniteMeasure.integralContinuous_add_right,
    FiniteMeasure.integralContinuous_const, FiniteMeasure.integralContinuous_const, hmass₁, hmass₂]
  ring

end MongeAmpereTwistConst2

/-! ### 3. Zhang Adelic Metrics, Adelic Energies, and Product-Formula Heights -/

section AdelicMetricsAndHeights

variable (F : Type u) [Field F] {Ω : Type v}
variable (K : Ω → Type u) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
  [∀ v, Algebra F (K v)]

/-- Base-changed scheme `X_{K_v} = X ×_{Spec F} Spec K_v` at place `v : Ω`. -/
noncomputable abbrev placeScheme (X : Scheme.{u}) [X.Over (Spec (.of F))] (v : Ω) : Scheme.{u} :=
  pullback (X ↘ Spec (.of F)) (Spec.map (CommRingCat.ofHom (algebraMap F (K v))))

/-- Canonical `Scheme.Over (placeScheme F K X v) (Spec (.of (K v)))` via `pullback.snd`. -/
noncomputable instance instOverPlaceScheme (X : Scheme.{u}) [X.Over (Spec (.of F))] (v : Ω) :
    (placeScheme F K X v).Over (Spec (.of (K v))) where
  hom := pullback.snd (X ↘ Spec (.of F)) (Spec.map (CommRingCat.ofHom (algebraMap F (K v))))

/-- Projection `placeScheme F K X v ⟶ X` onto the first pullback factor. -/
noncomputable def placeProj (X : Scheme.{u}) [X.Over (Spec (.of F))] (v : Ω) :
    placeScheme F K X v ⟶ X :=
  pullback.fst (X ↘ Spec (.of F)) (Spec.map (CommRingCat.ofHom (algebraMap F (K v))))

/-- Base-changed invertible sheaf `L_{K_v}` on `placeScheme F K X v` at place `v : Ω`. -/
noncomputable def placeInvertibleSheaf {X : Scheme.{u}} [X.Over (Spec (.of F))]
    (L : InvertibleSheaf X) (v : Ω) : InvertibleSheaf (placeScheme F K X v) :=
  (InvertibleSheaf.pullback (placeProj F K X v)).obj L

/-- A **Zhang adelic metric** on `L : InvertibleSheaf X` over a place family `K : Ω → Type u`
assigns a continuous metric on `L_{K_v}` over `(X_{K_v})^{\mathrm{an}}` at each place `v : Ω`. -/
abbrev AdelicMetric {X : Scheme.{u}} [X.Over (Spec (.of F))] (L : InvertibleSheaf X) :
    Type (max u v) :=
  ∀ v : Ω, ContinuousMetric (K v) (placeInvertibleSheaf F K L v)

/-- Trivial adelic metric on `InvertibleSheaf.trivial X` induced by the placewise trivial metrics.
-/
noncomputable def trivialAdelicMetric (X : Scheme.{u}) [X.Over (Spec (.of F))] :
    AdelicMetric F K (InvertibleSheaf.trivial X) :=
  fun v ↦ (ContinuousMetric.trivialMetric (K v) (placeScheme F K X v)).ofIso
    (ModelMetric.pullbackTrivialIso (placeProj F K X v)).symm

/-- An adelic metric `m` is **quasi-algebraic** if `m v` is an algebraic model metric at all but
finitely many places `v : Ω`. -/
def IsQuasiAlgebraicAdelicMetric {X : Scheme.{u}} [X.Over (Spec (.of F))] {L : InvertibleSheaf X}
    (m : AdelicMetric F K L) : Prop :=
  ∀ᶠ v in Filter.cofinite, IsAlgebraicModelMetric (K v) (m v)

/-- Definitional unfolding of `IsQuasiAlgebraicAdelicMetric`. -/
theorem isQuasiAlgebraicAdelicMetric_def {X : Scheme.{u}} [X.Over (Spec (.of F))]
    {L : InvertibleSheaf X} (m : AdelicMetric F K L) :
    IsQuasiAlgebraicAdelicMetric F K m =
      ∀ᶠ v in Filter.cofinite, IsAlgebraicModelMetric (K v) (m v) := by rfl

/-- An adelic metric `m` is **(Zhang) semipositive** with respect to place weights `w : Ω → ℝ` if
every `m v` is Zhang continuous semipositive and `m` has `w`-summable uniform distance from some
quasi-algebraic adelic metric `m₀` on `L`. -/
def IsSemipositiveAdelicMetric (w : Ω → ℝ) {X : Scheme.{u}} [X.Over (Spec (.of F))]
    {L : InvertibleSheaf X} (m : AdelicMetric F K L) : Prop :=
  (∀ v : Ω, IsContinuousSemipositive (K v) (m v)) ∧
    ∃ m₀ : AdelicMetric F K L, IsQuasiAlgebraicAdelicMetric F K m₀ ∧
      Summable fun v ↦ w v * (m₀ v).metricDist (m v)

/-- Definitional unfolding of `IsSemipositiveAdelicMetric`. -/
theorem isSemipositiveAdelicMetric_def (w : Ω → ℝ) {X : Scheme.{u}} [X.Over (Spec (.of F))]
    {L : InvertibleSheaf X} (m : AdelicMetric F K L) :
    IsSemipositiveAdelicMetric F K w m =
      ((∀ v : Ω, IsContinuousSemipositive (K v) (m v)) ∧
        ∃ m₀ : AdelicMetric F K L, IsQuasiAlgebraicAdelicMetric F K m₀ ∧
          Summable fun v ↦ w v * (m₀ v).metricDist (m v)) := by rfl

/-- On `Spec F`, `trivialAdelicMetric F K (Spec (.of F))` is a Zhang semipositive adelic metric for
every weight function `w : Ω → ℝ`. -/
theorem isSemipositiveAdelicMetric_spec_trivial (w : Ω → ℝ) :
    IsSemipositiveAdelicMetric F K w (trivialAdelicMetric F K (Spec (.of F))) := by
  have halg_all : ∀ v : Ω,
      IsAlgebraicSemipositiveModelMetric (K v) (trivialAdelicMetric F K (Spec (.of F)) v) := by
    intro v
    have hf_iso : IsIso (Spec (.of F) ↘ Spec (.of F)) := by
      have hid : (Spec (.of F) ↘ Spec (.of F)) = 𝟙 (Spec (.of F)) := by
        rw [specOverSpec_over]; exact Spec.map_id _
      rw [hid]; infer_instance
    have hsnd_iso : IsIso (placeScheme F K (Spec (.of F)) v ↘ Spec (.of (K v))) := by
      change IsIso (pullback.snd (Spec (.of F) ↘ Spec (.of F))
        (Spec.map (CommRingCat.ofHom (algebraMap F (K v)))))
      infer_instance
    let eS : placeScheme F K (Spec (.of F)) v ≅ Spec (.of (K v)) :=
      asIso (placeScheme F K (Spec (.of F)) v ↘ Spec (.of (K v)))
    let R := NormedField.valuationSubring (K v)
    let jv : placeScheme F K (Spec (.of F)) v ⟶ Spec (.of R) :=
      eS.hom ≫ NormedField.specValuationSubringMap (K v)
    have hjv : IsProperFlatModelOver (K v) (placeScheme F K (Spec (.of F)) v) (Spec (.of R))
        jv := by
      rw [isProperFlatModelOver_iff]
      have h0 := isProperFlatModelOver_spec_self (K v)
      rw [isProperFlatModelOver_iff] at h0
      refine ⟨h0.1, h0.2.1, ?_⟩
      have hp1 : IsPullback eS.hom (placeScheme F K (Spec (.of F)) v ↘ Spec (.of (K v)))
          (Spec (.of (K v)) ↘ Spec (.of (K v))) (𝟙 _) := by
        have hid : (Spec (.of (K v)) ↘ Spec (.of (K v))) = 𝟙 _ := by
          rw [specOverSpec_over]; exact Spec.map_id _
        exact IsPullback.of_horiz_isIso ⟨by simp [eS, hid]⟩
      simpa [jv] using hp1.paste_horiz h0.2.2
    obtain ⟨e_triv, hm_triv⟩ := IsInducedByModel.trivialMetric hjv
    have halg0 : IsAlgebraicSemipositiveModelMetric (K v)
        (ContinuousMetric.trivialMetric (K v) (placeScheme F K (Spec (.of F)) v)) :=
      (isAlgebraicSemipositiveModelMetric_iff (K v) _).mpr
        ⟨Spec (.of R), inferInstance, jv, hjv, InvertibleSheaf.trivial (Spec (.of R)),
          e_triv, isVerticallyNefOver_trivial (K v) _, hm_triv⟩
    exact halg0.ofIso (ModelMetric.pullbackTrivialIso (placeProj F K (Spec (.of F)) v)).symm
  refine ⟨fun v ↦ IsSemipositiveModelMetric.isContinuousSemipositive
      (halg_all v).isSemipositiveModelMetric,
    trivialAdelicMetric F K (Spec (.of F)),
    Filter.Eventually.of_forall fun v ↦ (halg_all v).isAlgebraicModelMetric, ?_⟩
  simp [ContinuousMetric.metricDist_self]

/-- **Global Adelic Chambert–Loir Energy**: weighted series of local relative Chambert–Loir
energies across all places `v : Ω`. -/
noncomputable def adelicChambertLoirEnergy (w : Ω → ℝ) {X : Scheme.{u}} [X.Over (Spec (.of F))]
    {n : ℕ} (μ : ∀ v : Ω, ChambertLoirFamily (K v) (placeScheme F K X v) n)
    {L : InvertibleSheaf X} (m₁ m₂ : AdelicMetric F K L) : ℝ :=
  ∑' v : Ω, w v * chambertLoirEnergy (μ v) (m₁ v) (m₂ v)

omit [∀ v, IsUltrametricDist (K v)] in
/-- `adelicChambertLoirEnergy` vanishes when `m₁ = m₂`. -/
@[simp, grind =]
theorem adelicChambertLoirEnergy_self (w : Ω → ℝ) {X : Scheme.{u}} [X.Over (Spec (.of F))]
    {n : ℕ} (μ : ∀ v : Ω, ChambertLoirFamily (K v) (placeScheme F K X v) n)
    {L : InvertibleSheaf X} (m : AdelicMetric F K L) :
    adelicChambertLoirEnergy F K w μ m m = 0 := by
  simp [adelicChambertLoirEnergy, chambertLoirEnergy_self]

/-- Antisymmetry `E_adelic(m₂, m₁) = -E_adelic(m₁, m₂)` for placewise valid Chambert–Loir measure
families. -/
theorem adelicChambertLoirEnergy_symm (w : Ω → ℝ) {X : Scheme.{u}} [X.Over (Spec (.of F))]
    {n : ℕ} {μ : ∀ v : Ω, ChambertLoirFamily (K v) (placeScheme F K X v) n}
    (hμ : ∀ v : Ω, IsChambertLoirMeasureFamily (K v) n (μ v))
    {L : InvertibleSheaf X} (m₁ m₂ : AdelicMetric F K L) :
    adelicChambertLoirEnergy F K w μ m₂ m₁ = -adelicChambertLoirEnergy F K w μ m₁ m₂ := by
  have hterm : (fun v ↦ w v * chambertLoirEnergy (μ v) (m₂ v) (m₁ v)) =
      fun v ↦ -(w v * chambertLoirEnergy (μ v) (m₁ v) (m₂ v)) := by
    funext v; rw [chambertLoirEnergy_symm (hμ v) (m₁ v) (m₂ v), mul_neg]
  rw [adelicChambertLoirEnergy, adelicChambertLoirEnergy, hterm, tsum_neg]

/-- **Absolute Summability of Global Adelic Chambert–Loir Energy** under `w`-summable metric
distance and uniformly bounded Snapper–Kleiman degree. -/
theorem summable_adelicChambertLoirEnergy {w : Ω → ℝ} (hw : ∀ v, 0 ≤ w v)
    {X : Scheme.{u}} [X.Over (Spec (.of F))]
    [∀ v, CompactSpace ((placeScheme F K X v).BerkovichAnalytification (K v))]
    {n : ℕ} {μ : ∀ v : Ω, ChambertLoirFamily (K v) (placeScheme F K X v) n}
    (hμ : ∀ v, IsChambertLoirMeasureFamily (K v) n (μ v))
    {L : InvertibleSheaf X} {m₁ m₂ : AdelicMetric F K L}
    (hm₁ : ∀ v, IsContinuousSemipositive (K v) (m₁ v))
    (hm₂ : ∀ v, IsContinuousSemipositive (K v) (m₂ v))
    (hdist : Summable fun v ↦ w v * (m₁ v).metricDist (m₂ v))
    {B : ℝ} (hdeg : ∀ v : Ω,
      (snapperIntersection (K v) n (fun _ ↦ placeInvertibleSheaf F K L v) : ℝ) ≤ B) :
    Summable fun v ↦ |w v * chambertLoirEnergy (μ v) (m₁ v) (m₂ v)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun v ↦ ?_) (hdist.mul_right B)
  rw [abs_mul, abs_of_nonneg (hw v), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw v)
  exact (abs_chambertLoirEnergy_le (hμ v) (hm₁ v) (hm₂ v)).trans
    (mul_le_mul_of_nonneg_left (hdeg v) ((m₁ v).metricDist_nonneg (m₂ v)))

omit [∀ v, IsUltrametricDist (K v)] in
/-- **Artin–Whaples / Adelic Product-Formula Condition** on a place-indexed family `K` with weights
`w : Ω → ℝ`: `w ≥ 0` and `∑' v, w v * log ‖c‖_v = 0` (summably) for every `c ∈ F \ {0}`. -/
def IsProductFormulaFamily (w : Ω → ℝ) : Prop :=
  (∀ v : Ω, 0 ≤ w v) ∧
    ∀ c : F, c ≠ 0 →
      Summable (fun v ↦ w v * Real.log ‖algebraMap F (K v) c‖) ∧
        (∑' v : Ω, w v * Real.log ‖algebraMap F (K v) c‖) = 0

omit [∀ v, IsUltrametricDist (K v)] in
/-- Definitional unfolding of `IsProductFormulaFamily`. -/
theorem isProductFormulaFamily_def (w : Ω → ℝ) :
    IsProductFormulaFamily F K w =
      ((∀ v : Ω, 0 ≤ w v) ∧
        ∀ c : F, c ≠ 0 →
          Summable (fun v ↦ w v * Real.log ‖algebraMap F (K v) c‖) ∧
            (∑' v : Ω, w v * Real.log ‖algebraMap F (K v) c‖) = 0) := by rfl

/-- Global adelic logarithmic height sum `∑' v, w v * (-log r_v)` of a family of positive local
section norms `r : Ω → ℝ`. -/
noncomputable def adelicLogHeight (w : Ω → ℝ) (r : Ω → ℝ) : ℝ :=
  ∑' v : Ω, w v * (-Real.log (r v))

omit [∀ v, IsUltrametricDist (K v)] in
/-- **Zhang Product-Formula Scalar-Gauge Invariance**: under `IsProductFormulaFamily F K w`,
rescaling positive local section norms `r v > 0` by `‖algebraMap F (K v) c‖` for any nonzero scalar
`c ∈ F \ {0}` leaves `adelicLogHeight w` invariant whenever `w v * (-log (r v))` is summable. -/
theorem adelicLogHeight_mul_scalar_eq {w : Ω → ℝ} (hpf : IsProductFormulaFamily F K w)
    {r : Ω → ℝ} (hr_pos : ∀ v, 0 < r v)
    (hsum : Summable fun v ↦ w v * (-Real.log (r v))) {c : F} (hc : c ≠ 0) :
    adelicLogHeight w (fun v ↦ ‖algebraMap F (K v) c‖ * r v) = adelicLogHeight w r := by
  obtain ⟨hc_sum, hc_zero⟩ := hpf.2 c hc
  have hterm : (fun v ↦ w v * (-Real.log (‖algebraMap F (K v) c‖ * r v))) =
      fun v ↦ -(w v * Real.log ‖algebraMap F (K v) c‖) + w v * (-Real.log (r v)) := by
    funext v
    have hcv : ‖algebraMap F (K v) c‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
      hc ((RingHom.injective (algebraMap F (K v))) (h0.trans (map_zero _).symm))
    rw [Real.log_mul hcv (hr_pos v).ne']; ring
  rw [adelicLogHeight, adelicLogHeight, hterm, hc_sum.neg.tsum_add hsum, tsum_neg, hc_zero,
    neg_zero, zero_add]

/-- **Sharpness of the Product-Formula Hypothesis**: on a single nontrivially normed field
place (`Ω = Unit`, weight `1`), `IsProductFormulaFamily` fails and scalar rescaling alters
`adelicLogHeight`. -/
theorem exists_adelicLogHeight_ne_unitPlace (E : Type u) [NontriviallyNormedField E] :
    ¬ IsProductFormulaFamily E (fun _ : Unit ↦ E) (fun _ ↦ (1 : ℝ)) ∧
      ∃ c : E, c ≠ 0 ∧
        adelicLogHeight (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ ‖c‖ * (1 : ℝ)) ≠
          adelicLogHeight (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨c, hc_gt⟩ := NormedField.exists_one_lt_norm E
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc_gt; linarith
  have hlog_pos : 0 < Real.log ‖c‖ := Real.log_pos hc_gt
  refine ⟨fun hpf ↦ ?_, ⟨c, hc_ne, ?_⟩⟩
  · have h0 := (hpf.2 c hc_ne).2
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_mul, tsum_fintype,
      Finset.univ_unique, Finset.sum_singleton] at h0
    exact hlog_pos.ne' h0
  · simp only [adelicLogHeight, mul_one, one_mul, Real.log_one, neg_zero, tsum_fintype,
      Finset.univ_unique, Finset.sum_singleton, ne_eq, neg_eq_zero]
    exact hlog_pos.ne'

end AdelicMetricsAndHeights

end PaperLib.AlgebraicGeometry
