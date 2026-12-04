/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveLelongEval

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultFinal
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultScheme
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveWeilCurve
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Model-Metric Power Evaluations and Pair Determinants on Curves

Develops model-induced metric identities on `tensorPowLeft` and `npow`, global-section
tensor-power calculus, closedness of reduction centers outside sections avoiding maximal
special-fiber points, and the pair-determinant evaluation formula `neg_log_norm_det_of_pair`
bridging `-Real.log ‖det‖` to `specialFiberComponentDeg` via `quotient_sectionRatio_equiv`,
`det_mulLeft_quot_pow`, and `horizontal_multiplicity_identity` (used downstream in
`CurveLelongMain` to establish the Weil reciprocity logarithmic identity). All public
declarations live in `PaperLib.AlgebraicGeometry.CurveLelongWeil` and are proved under
standard Lean axioms.

## Main definitions

* `leftMulPowIso`: canonical left-multiplication isomorphism `L ⊗ L^k ≅ L^(k + 1)` for
  invertible sheaves.
* `tensorPowSection`: iterated tensor-power section `s^{⊗ k} ∈ Γ((L.npow k).obj, U)`.
* `pullbackNpowIso`: canonical monoidal pullback isomorphism `j^* (N^r) ≅ (j^* N)^r` for
  invertible sheaves.

## Main results

* `exists_iso_twist_tensorPowLeft_npow`: identifies the model-induced continuous metric on
  `(A.tensorPowLeft M m₀).npow p₀` as `(m_A.pow (m₀ * p₀)).twist ((p₀ : ℝ) • φ)`.
* `isInducedByModel_global_norm` and `neg_log_evalNorm_sectionRatio`: unit-norm and
  logarithmic section-ratio evaluations for model-induced metrics.
* `isClosed_reductionCenter_of_notMem`: closedness of reduction centers lying outside sections
  nonvanishing at all maximal special-fiber points.
* `pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection`: compatibility of `pullbackNpowIso`
  with pulled-back tensor-power sections.
* `neg_log_norm_det_of_pair`: evaluates `-Real.log ‖det‖` on chart quotients `B_U ⧸ (t_L / u_L)`
  as a multiplicity- and degree-weighted sum over top special-fiber points.

## References

* Walter Gubler and Florent Martin, *On Zhang's Semipositive Metrics*, Documenta Mathematica,
  2019, DOI `10.4171/dm/683`.
* Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*,
  J. Reine Angew. Math., 2006, DOI `10.1515/crelle.2006.049`.
* Antoine Chambert-Loir, *Heights and measures on analytic spaces. A survey of recent
  results, and some remarks*, in *Motivic Integration and its Interactions with Model Theory
  and Non-Archimedean Geometry*, Cambridge University Press, 2011,
  DOI `10.1017/cbo9780511984433.002`.
* Matthew Baker and Robert Rumely, *Potential Theory and Dynamics on the Berkovich
  Projective Line*, Mathematical Surveys and Monographs, vol. 159, American Mathematical
  Society, 2010, DOI `10.1090/surv/159`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveBranchSep AlgebraicGeometry.CurveDegree
open AlgebraicGeometry.CurveHorizontalMult AlgebraicGeometry.CurveHorizontalMultBridge
open AlgebraicGeometry.CurveHorizontalMultFinal
open AlgebraicGeometry.CurveHorizontalMultLocal AlgebraicGeometry.CurveHorizontalMultScheme
open AlgebraicGeometry.CurveLelong AlgebraicGeometry.CurveLelongEval
open AlgebraicGeometry.CurveLelongProof AlgebraicGeometry.CurvePunctured
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification AlgebraicGeometry.ModelMetric
open scoped BigOperators TensorProduct

namespace PaperLib.AlgebraicGeometry.CurveLelongWeil

section ModelMetricTwistEval

private lemma tensorProduct_trivialRight' {K : Type u} [NormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    m.tensorProduct (ContinuousMetric.trivialMetric K X) =
      m.ofIso (tensorTrivialRight L).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V, t, hpV⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj t
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hpV
  refine ⟨V, ContinuousMetric.tensorSection V s (trivialOneSection V),
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem hs
      (trivialOneSection_nonvanishing V hpV), ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection,
    trivialMetric_norm_trivialOneSection V hpV, mul_one, ContinuousMetric.ofIso_norm]
  have hhom : (tensorTrivialRight L).hom.hom.app V
      (ContinuousMetric.tensorSection V s (trivialOneSection V)) = s := by
    change (ρ_ L.obj).hom.app V
      ((L.obj ◁ (InvertibleSheaf.trivialObjIsoUnit X).hom).app V
        ((ContinuousMetric.tensorObjIso L (InvertibleSheaf.trivial X)).hom.app V
          (ContinuousMetric.tensorSection V s (trivialOneSection V)))) = s
    rw [tensorObjIso_hom_tensorSection, ← MonoidalCategory.id_tensorHom]
    let s' : (Scheme.Modules.sectionsFunctor V).obj L.obj := s
    let t1' : (Scheme.Modules.sectionsFunctor V).obj (InvertibleSheaf.trivial X).obj :=
      trivialOneSection V
    have hru := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.right_unitality (Scheme.Modules.sectionsFunctor V) L.obj)
      (s' ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)))
    have hnat := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor V)
        (𝟙 L.obj) (InvertibleSheaf.trivialObjIsoUnit X).hom)
      (s' ⊗ₜ[Γ(X, V)] t1')
    have he1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSection V) =
        (show Γ(𝟙_ X.Modules, V) from
          Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V))) :=
      app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) V _
    have hstep : ((𝟙 L.obj ⊗ₘ (InvertibleSheaf.trivialObjIsoUnit X).hom).app V)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V)
          L.obj (InvertibleSheaf.trivial X).obj (s' ⊗ₜ[Γ(X, V)] t1')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L.obj (𝟙_ X.Modules)
          (s' ⊗ₜ[Γ(X, V)]
            Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V))) := by
      refine hnat.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L.obj (𝟙_ X.Modules)
        (s' ⊗ₜ[Γ(X, V)] (show (Scheme.Modules.sectionsFunctor V).obj (𝟙_ X.Modules) from
          (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSection V))) = _
      rw [he1]
    rw [hstep]
    have hru' : (ρ_ L.obj).hom.app V
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L.obj (𝟙_ X.Modules)
          (s' ⊗ₜ[Γ(X, V)]
            Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V)))) =
        (1 : Γ(X, V)) • s := hru.symm
    exact hru'.trans (one_smul Γ(X, V) s)
  exact congrArg (fun x ↦ m.norm V x p) hhom.symm

private lemma tensorProduct_assoc' {K : Type u} [NormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₃ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂)
    (m₃ : ContinuousMetric K L₃) :
    (m₁.tensorProduct m₂).tensorProduct m₃ =
      (m₁.tensorProduct (m₂.tensorProduct m₃)).ofIso (tensorAssoc L₁ L₂ L₃).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V₁, s₁, s₂, h₁, h₂⟩ := exists_localFramePair L₁ L₂ p.point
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
  have hhom : (tensorAssoc L₁ L₂ L₃).hom.hom.app W
      (ContinuousMetric.tensorSection W (ContinuousMetric.tensorSection W e₁ e₂) e₃) =
      ContinuousMetric.tensorSection W e₁ (ContinuousMetric.tensorSection W e₂ e₃) := by
    change (ContinuousMetric.tensorObjIso L₁ (L₂.tensorProduct L₃)).inv.app W
      ((L₁.obj ◁ (ContinuousMetric.tensorObjIso L₂ L₃).inv).app W
        ((α_ L₁.obj L₂.obj L₃.obj).hom.app W
          (((ContinuousMetric.tensorObjIso L₁ L₂).hom ▷ L₃.obj).app W
            ((ContinuousMetric.tensorObjIso (L₁.tensorProduct L₂) L₃).hom.app W
              (ContinuousMetric.tensorSection W
                (ContinuousMetric.tensorSection W e₁ e₂) e₃))))) = _
    rw [tensorObjIso_hom_tensorSection,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
    let e₁' : (Scheme.Modules.sectionsFunctor W).obj L₁.obj := e₁
    let e₂' : (Scheme.Modules.sectionsFunctor W).obj L₂.obj := e₂
    let e₃' : (Scheme.Modules.sectionsFunctor W).obj L₃.obj := e₃
    let e₁₂' : (Scheme.Modules.sectionsFunctor W).obj (L₁.tensorProduct L₂).obj :=
      ContinuousMetric.tensorSection W e₁ e₂
    have hassoc := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.associativity
        (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj L₃.obj)
      ((e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃')
    have hnatL := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W)
        (ContinuousMetric.tensorObjIso L₁ L₂).hom (𝟙 L₃.obj))
      (e₁₂' ⊗ₜ[Γ(X, W)] e₃')
    have hnatR := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W)
        (𝟙 L₁.obj) (ContinuousMetric.tensorObjIso L₂ L₃).inv)
      (e₁' ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.μ
        (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj (e₂' ⊗ₜ[Γ(X, W)] e₃'))
    have hcancel12 : (ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
        (ContinuousMetric.tensorSection W e₁ e₂) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
          (e₁' ⊗ₜ[Γ(X, W)] e₂') :=
      tensorObjIso_hom_tensorSection W e₁ e₂
    have h1 : (((ContinuousMetric.tensorObjIso L₁ L₂).hom ⊗ₘ 𝟙 L₃.obj).app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
          (L₁.tensorProduct L₂).obj L₃.obj (e₁₂' ⊗ₜ[Γ(X, W)] e₃')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
            (e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃') := by
      refine hnatL.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
        (L₁.obj ⊗ L₂.obj) L₃.obj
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
          (e₁' ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.μ
            (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')) := hassoc
    rw [h2, ContinuousMetric.tensorSection_eq_μ W e₁]
    refine congrArg ((ContinuousMetric.tensorObjIso L₁ (L₂.tensorProduct L₃)).inv.app W) ?_
    refine hnatR.symm.trans ?_
    change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W)
      L₁.obj (L₂.tensorProduct L₃).obj
      (e₁' ⊗ₜ[Γ(X, W)] (show (Scheme.Modules.sectionsFunctor W).obj
          (L₂.tensorProduct L₃).obj from
        (ContinuousMetric.tensorObjIso L₂ L₃).inv.app W
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')))) = _
    rw [ContinuousMetric.tensorSection_eq_μ W e₂ e₃]
  change _ = (m₁.tensorProduct (m₂.tensorProduct m₃)).norm W
    ((tensorAssoc L₁ L₂ L₃).hom.hom.app W _) p
  rw [hhom, ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection, mul_assoc]

/-- Left multiplication isomorphism `L ⊗ L^k ≅ L^(k + 1)` for invertible sheaves. -/
def leftMulPowIso {X : Scheme.{u}} (L : InvertibleSheaf X) :
    ∀ k : ℕ, L.tensorProduct (L.npow k) ≅ L.npow (k + 1)
  | 0 => tensorTrivialRight L ≪≫ (tensorTrivialLeft L).symm
  | k + 1 => (tensorAssoc L (L.npow k) L).symm ≪≫ tensorCongrLeft (leftMulPowIso L k)

lemma pow_leftMul_eq_ofIso {K : Type u} [NormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    ∀ k : ℕ, (m.tensorProduct (m.pow k)).ofIso (leftMulPowIso L k) = m.pow (k + 1)
  | 0 => by
    change (m.tensorProduct (ContinuousMetric.trivialMetric K X)).ofIso
      (tensorTrivialRight L ≪≫ (tensorTrivialLeft L).symm) =
      (ContinuousMetric.trivialMetric K X).tensorProduct m
    rw [tensorProduct_trivialRight', ContinuousMetric.ofIso_ofIso,
      ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans, tensorProduct_trivialLeft]
  | k + 1 => by
    change (m.tensorProduct ((m.pow k).tensorProduct m)).ofIso
      ((tensorAssoc L (L.npow k) L).symm ≪≫ tensorCongrLeft (leftMulPowIso L k)) =
      (m.pow (k + 1)).tensorProduct m
    rw [← ContinuousMetric.ofIso_ofIso, ← tensorProduct_assoc',
      ← tensorProduct_ofIso_left, pow_leftMul_eq_ofIso m k]

/-- Tensor-power section `s^{⊗ k}` defined via `trivialOneSection` and
`ContinuousMetric.tensorSection`. -/
@[expose] def tensorPowSection {X : Scheme.{u}} (L : InvertibleSheaf X) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ((L.npow k).obj, U)
  | 0, U, _ => trivialOneSection U
  | k + 1, U, s => ContinuousMetric.tensorSection U (tensorPowSection L k U s) s

@[simp, grind =]
lemma tensorPowSection_zero {X : Scheme.{u}} (L : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) :
    tensorPowSection L 0 U s = trivialOneSection U := by rfl

@[simp, grind =]
lemma tensorPowSection_succ {X : Scheme.{u}} (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (s : Γ(L.obj, U)) :
    tensorPowSection L (k + 1) U s =
      ContinuousMetric.tensorSection U (tensorPowSection L k U s) s := by rfl

lemma tensorSection_smul_left {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) (U : X.Opens)
    (r : Γ(X, U)) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    ContinuousMetric.tensorSection U (r • s₁) s₂ =
      r • ContinuousMetric.tensorSection U s₁ s₂ := by
  rw [ContinuousMetric.tensorSection_eq_μ, ContinuousMetric.tensorSection_eq_μ]
  let s₁' : (Scheme.Modules.sectionsFunctor U).obj L₁.obj := s₁
  let s₂' : (Scheme.Modules.sectionsFunctor U).obj L₂.obj := s₂
  have h1 : ((r • s₁') ⊗ₜ[Γ(X, U)] s₂') = r • (s₁' ⊗ₜ[Γ(X, U)] s₂') :=
    TensorProduct.smul_tmul' r s₁' s₂'
  have h2 : Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁.obj L₂.obj
      ((r • s₁') ⊗ₜ[Γ(X, U)] s₂') =
      r • Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁.obj L₂.obj
        (s₁' ⊗ₜ[Γ(X, U)] s₂') := by
    rw [h1, map_smul]
  exact (congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app U) h2).trans
    (Scheme.Modules.Hom.app_smul (ContinuousMetric.tensorObjIso L₁ L₂).inv r _)

lemma tensorSection_smul_right {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) (U : X.Opens)
    (r : Γ(X, U)) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    ContinuousMetric.tensorSection U s₁ (r • s₂) =
      r • ContinuousMetric.tensorSection U s₁ s₂ := by
  rw [ContinuousMetric.tensorSection_eq_μ, ContinuousMetric.tensorSection_eq_μ]
  let s₁' : (Scheme.Modules.sectionsFunctor U).obj L₁.obj := s₁
  let s₂' : (Scheme.Modules.sectionsFunctor U).obj L₂.obj := s₂
  have h1 : (s₁' ⊗ₜ[Γ(X, U)] (r • s₂')) = r • (s₁' ⊗ₜ[Γ(X, U)] s₂') :=
    TensorProduct.tmul_smul r s₁' s₂'
  have h2 : Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁.obj L₂.obj
      (s₁' ⊗ₜ[Γ(X, U)] (r • s₂')) =
      r • Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁.obj L₂.obj
        (s₁' ⊗ₜ[Γ(X, U)] s₂') := by
    rw [h1, map_smul]
  exact (congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app U) h2).trans
    (Scheme.Modules.Hom.app_smul (ContinuousMetric.tensorObjIso L₁ L₂).inv r _)

lemma map_tensorSection {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) {U V : X.Opens}
    (h : V ⟶ U) (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    (L₁.tensorProduct L₂).obj.presheaf.map h.op
        (ContinuousMetric.tensorSection U s₁ s₂) =
      ContinuousMetric.tensorSection V (L₁.obj.presheaf.map h.op s₁)
        (L₂.obj.presheaf.map h.op s₂) := by
  rw [ContinuousMetric.tensorSection_eq_μ, ContinuousMetric.tensorSection_eq_μ]
  have hnat := (ContinuousMetric.tensorObjIso L₁ L₂).inv.mapPresheaf.naturality_apply h.op
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L₁.obj L₂.obj
      ((s₁ : (Scheme.Modules.sectionsFunctor U).obj L₁.obj) ⊗ₜ[Γ(X, U)] s₂))
  exact hnat.symm.trans (congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app V)
    (Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul L₁.obj L₂.obj h s₁ s₂))

lemma nonvanishingLocus_tensorSection {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) (U : X.Opens)
    (s₁ : Γ(L₁.obj, U)) (s₂ : Γ(L₂.obj, U)) :
    (L₁.tensorProduct L₂).obj.nonvanishingLocus (ContinuousMetric.tensorSection U s₁ s₂) =
      L₁.obj.nonvanishingLocus s₁ ⊓ L₂.obj.nonvanishingLocus s₂ := by
  rw [ContinuousMetric.tensorSection_eq_μ]
  refine (Scheme.Modules.nonvanishingLocus_hom_app
    (ContinuousMetric.tensorObjIso L₁ L₂).symm _).trans ?_
  exact Scheme.Modules.nonvanishingLocus_sectionsFunctor_μ_tmul L₁.obj L₂.obj U s₁ s₂

lemma nonvanishingLocus_tensorPowSection_of_pos {X : Scheme.{u}} (L : InvertibleSheaf X)
    {k : ℕ} (hk : 0 < k) (U : X.Opens) (s : Γ(L.obj, U)) :
    (L.npow k).obj.nonvanishingLocus (tensorPowSection L k U s) =
      L.obj.nonvanishingLocus s := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    change (InvertibleSheaf.tensorProduct (L.npow k) L).obj.nonvanishingLocus
      (ContinuousMetric.tensorSection U (tensorPowSection L k U s) s) = L.obj.nonvanishingLocus s
    rw [nonvanishingLocus_tensorSection]
    rcases k.eq_zero_or_pos with rfl | hk'
    · have h0 : (L.npow 0).obj.nonvanishingLocus (tensorPowSection L 0 U s) = U := by
        ext x
        constructor
        · intro hx; exact Scheme.Modules.nonvanishingLocus_le _ hx
        · intro hx; exact trivialOneSection_nonvanishing U hx
      rw [h0]
      exact inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le s)
    · rw [ih hk', inf_idem]

@[simp, grind =]
lemma map_tensorPowSection {X : Scheme.{u}} (L : InvertibleSheaf X) (k : ℕ) {U V : X.Opens}
    (h : V ⟶ U) (s : Γ(L.obj, U)) :
    (L.npow k).obj.presheaf.map h.op (tensorPowSection L k U s) =
      tensorPowSection L k V (L.obj.presheaf.map h.op s) := by
  induction k with
  | zero =>
    change (InvertibleSheaf.trivial X).obj.presheaf.map h.op (trivialOneSection U) =
      trivialOneSection V
    have hnat := (InvertibleSheaf.trivialObjIsoUnit X).inv.mapPresheaf.naturality_apply h.op
      (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U)))
    refine hnat.symm.trans (congrArg ((InvertibleSheaf.trivialObjIsoUnit X).inv.app V) ?_)
    have heU := ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε U) (1 : Γ(X, U))
    have heV := ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε V) (1 : Γ(X, V))
    change (𝟙_ X.Modules).presheaf.map h.op _ = _
    rw [heU, heV]
    exact map_one (X.presheaf.map h.op).hom
  | succ k ih =>
    change ((L.npow k).tensorProduct L).obj.presheaf.map h.op
        (ContinuousMetric.tensorSection U (tensorPowSection L k U s) s) =
      ContinuousMetric.tensorSection V
        (tensorPowSection L k V (L.obj.presheaf.map h.op s))
        (L.obj.presheaf.map h.op s)
    rw [map_tensorSection, ih]

lemma tensorPowSection_smul {X : Scheme.{u}} (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    tensorPowSection L k U (r • s) = (r ^ k) • tensorPowSection L k U s := by
  induction k with
  | zero =>
    change trivialOneSection U = (r ^ 0) • trivialOneSection U
    rw [pow_zero, one_smul]
  | succ k ih =>
    change ContinuousMetric.tensorSection U (tensorPowSection L k U (r • s)) (r • s) =
      (r ^ (k + 1)) • ContinuousMetric.tensorSection U (tensorPowSection L k U s) s
    rw [ih, tensorSection_smul_left, tensorSection_smul_right, smul_smul, pow_succ, mul_comm]

lemma pow_norm_tensorPowSection {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} (m : ContinuousMetric K L)
    (U : X.Opens) (s : Γ(L.obj, U)) (p : X.BerkovichAnalytification K) (hp : p.point ∈ U) :
    ∀ k : ℕ, (m.pow k).norm U (tensorPowSection L k U s) p = (m.norm U s p) ^ k
  | 0 => by
    change (ContinuousMetric.trivialMetric K X).norm U (trivialOneSection U) p = _
    rw [trivialMetric_norm_trivialOneSection U hp, pow_zero]
  | k + 1 => by
    change (ContinuousMetric.tensorProduct (m.pow k) m).norm U
      (ContinuousMetric.tensorSection U (tensorPowSection L k U s) s) p = (m.norm U s p) ^ (k + 1)
    rw [ContinuousMetric.tensorProduct_norm_tensorSection,
      pow_norm_tensorPowSection m U s p hp k, pow_succ]

lemma norm_pow_tensorPowSection_powMulIso {K : Type u} [NormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (k r : ℕ) (U : X.Opens)
    (s : Γ((L.npow k).obj, U)) (p : X.BerkovichAnalytification K) (hp : p.point ∈ U) :
    (m.pow (k * r)).norm U
      ((powMulIso L k r).hom.hom.app U (tensorPowSection (L.npow k) r U s)) p =
      ((m.pow k).norm U s p) ^ r := by
  rw [← pow_mul_eq_ofIso m k r, ContinuousMetric.ofIso_norm]
  have hid : (powMulIso L k r).inv.hom.app U
      ((powMulIso L k r).hom.hom.app U (tensorPowSection (L.npow k) r U s)) =
      tensorPowSection (L.npow k) r U s :=
    app_hom_inv_self ((SheafOfModules.isInvertible X).ι.mapIso (powMulIso L k r)) U _
  rw [hid]
  exact pow_norm_tensorPowSection (m.pow k) U s p hp r

/-- On a model `(𝒳, j)` with `A` inducing `m_A` and `M` inducing `trivialMetric.twist φ`,
`N := (A.tensorPowLeft M m₀).npow p₀` induces `(m_A.pow (m₀ * p₀)).twist ((p₀ : ℝ) • φ)`. -/
theorem exists_iso_twist_tensorPowLeft_npow {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {A M : InvertibleSheaf 𝒳} {L_A : InvertibleSheaf X}
    {e_A : (InvertibleSheaf.pullback j).obj A ≅ L_A} {m_A : ContinuousMetric K L_A}
    (hm_A : IsInducedByModel h𝒳 A e_A m_A)
    {e_M : (InvertibleSheaf.pullback j).obj M ≅ InvertibleSheaf.trivial X}
    {φ : C(X.BerkovichAnalytification K, ℝ)}
    (hm_M : IsInducedByModel h𝒳 M e_M ((ContinuousMetric.trivialMetric K X).twist φ))
    (m₀ p₀ : ℕ) :
    ∃ e_N : (InvertibleSheaf.pullback j).obj ((A.tensorPowLeft M m₀).npow p₀) ≅
        L_A.npow (m₀ * p₀),
      IsInducedByModel h𝒳 ((A.tensorPowLeft M m₀).npow p₀) e_N
        ((m_A.pow (m₀ * p₀)).twist ((p₀ : ℝ) • φ)) := by
  have hstep : ∀ k : ℕ, ∃ e_k : (InvertibleSheaf.pullback j).obj (A.tensorPowLeft M k) ≅
      L_A.npow k, IsInducedByModel h𝒳 (A.tensorPowLeft M k) e_k ((m_A.pow k).twist φ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨e_M, ?_⟩
      change IsInducedByModel h𝒳 M e_M ((ContinuousMetric.trivialMetric K X).twist φ)
      exact hm_M
    | succ k ih =>
      obtain ⟨e_k, hm_k⟩ := ih
      obtain ⟨e_tp, hm_tp⟩ := IsInducedByModel.tensorProduct hm_A hm_k
      have hof : (m_A.tensorProduct ((m_A.pow k).twist φ)).ofIso (leftMulPowIso L_A k) =
          (m_A.pow (k + 1)).twist φ := by
        have hrel := ContinuousMetric.relPotential_tensorProduct
          m_A m_A (m_A.pow k) ((m_A.pow k).twist φ)
        rw [ContinuousMetric.relPotential_self, zero_add,
          ContinuousMetric.relPotential_twist] at hrel
        have htw : m_A.tensorProduct ((m_A.pow k).twist φ) =
            (m_A.tensorProduct (m_A.pow k)).twist φ := by
          rw [← ContinuousMetric.twist_relPotential
            (m_A.tensorProduct (m_A.pow k)) (m_A.tensorProduct ((m_A.pow k).twist φ)), hrel]
        rw [htw, ContinuousMetric.ofIso_twist, pow_leftMul_eq_ofIso m_A k]
      exact ⟨e_tp ≪≫ leftMulPowIso L_A k, hof ▸ hm_tp.ofIso (leftMulPowIso L_A k)⟩
  obtain ⟨e_m, hm_m⟩ := hstep m₀
  obtain ⟨e_pow, hm_pow⟩ := hm_m.pow p₀
  have hpow : (((m_A.pow m₀).twist φ).pow p₀).ofIso (powMulIso L_A m₀ p₀) =
      (m_A.pow (m₀ * p₀)).twist ((p₀ : ℝ) • φ) := by
    rw [ContinuousMetric.pow_twist, ← Nat.cast_smul_eq_nsmul ℝ, ContinuousMetric.ofIso_twist,
      pow_mul_eq_ofIso]
  exact ⟨e_pow ≪≫ powMulIso L_A m₀ p₀, hpow ▸ hm_pow.ofIso (powMulIso L_A m₀ p₀)⟩

lemma isInducedByModel_global_norm {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {N : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj N ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 N e m)
    (u : Γ(N.obj, ⊤)) {q : X.BerkovichAnalytification K}
    (hq : reductionCenter h𝒳 q ∈ N.obj.nonvanishingLocus u) :
    m.norm ⊤ (e.hom.hom.app ⊤ (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top u)) q = 1 := by
  have h1 := (isInducedByModel_iff h𝒳 N e m).mp hm q ⊤ u hq
  have hle : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤ := le_top
  rw [← m.norm_res hle _ q trivial] at h1
  have hnat := e.hom.hom.mapPresheaf.naturality_apply
    (homOfLE hle).op (j.pullbackSections N.obj ⊤ u)
  have hpb : L.obj.presheaf.map (homOfLE hle).op
      (e.hom.hom.app (j ⁻¹ᵁ ⊤) (j.pullbackSections N.obj ⊤ u)) =
      e.hom.hom.app ⊤ (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top u) :=
    hnat.symm.trans (congrArg (e.hom.hom.app ⊤)
      (Scheme.Hom.pullbackSectionsLE_apply j N.obj ⊤ ⊤ le_top u)).symm
  rw [hpb] at h1
  exact h1

lemma neg_log_evalNorm_sectionRatio {K : Type u} [NormedField K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L)
    (w y : Γ(L.obj, ⊤)) {c_w c_y : ℝ}
    {q : X.BerkovichAnalytification K}
    (hq_w : q.point ∈ L.obj.nonvanishingLocus w)
    (hm_w : m.norm ⊤ w q = Real.exp c_w)
    (hm_y : m.norm ⊤ y q = Real.exp c_y) :
    -Real.log (X.evalNorm K (L.obj.nonvanishingLocus w)
      (InvertibleSheaf.sectionRatio L w y le_rfl) q) = c_w - c_y := by
  let U := L.obj.nonvanishingLocus w
  let r : Γ(X, U) := InvertibleSheaf.sectionRatio L w y le_rfl
  have hsmul : r • L.obj.presheaf.map U.leTop.op w = L.obj.presheaf.map U.leTop.op y :=
    InvertibleSheaf.sectionRatio_smul L w y le_rfl
  have hnorm : X.evalNorm K U r q * m.norm ⊤ w q = m.norm ⊤ y q := by
    rw [← m.norm_res U.leTop.le w q hq_w, ← m.norm_res U.leTop.le y q hq_w]
    erw [← hsmul, m.norm_smul U r _ q]
    rfl
  rw [hm_w, hm_y] at hnorm
  have hev_eq : X.evalNorm K U r q = Real.exp (c_y - c_w) := by
    rw [Real.exp_sub]
    exact eq_div_of_mul_eq (Real.exp_pos c_w).ne' hnorm
  rw [hev_eq, Real.log_exp]
  ring

end ModelMetricTwistEval

section PairDeterminantEval

private lemma algEquiv_spectralNorm {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K]
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    [FiniteDimensional K F₁] [FiniteDimensional K F₂]
    (e : F₁ ≃ₐ[K] F₂) (x : F₁) :
    spectralNorm K F₂ (e x) = spectralNorm K F₁ x := by
  let _ : Algebra.IsAlgebraic K F₁ := Algebra.IsAlgebraic.of_finite K F₁
  let _ : Algebra.IsAlgebraic K F₂ := Algebra.IsAlgebraic.of_finite K F₂
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := F₂) (e x),
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := F₁) x,
    minpoly.algEquiv_eq e x]

/-- If a global section `s` of an invertible sheaf `N` on a proper flat curve model `(𝒳, j)`
is nonvanishing at every maximal point of the special fiber, then any reduction center outside
`N.obj.nonvanishingLocus s` is a closed point of `𝒳`. -/
lemma isClosed_reductionCenter_of_notMem {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (N : InvertibleSheaf 𝒳) (s : Γ(N.obj, ⊤))
    (hs : ∀ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ →
      ξ ∈ N.obj.nonvanishingLocus s)
    {q : X.BerkovichAnalytification K}
    (hq_red : reductionCenter h𝒳 q ∉ N.obj.nonvanishingLocus s) :
    IsClosed ({reductionCenter h𝒳 q} : Set 𝒳) := by
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  let z := reductionCenter h𝒳 q
  have hzs : (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R :=
    reductionCenter_over_eq_closedPoint h𝒳 q
  obtain ⟨ξ, hξs, hξm, hz_cl⟩ := exists_maximal_specialFiber_specializes K 𝒳 hzs
  obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξs
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
  have hV_le : V.varietyDim κ ≤ 1 := by
    have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
      rw [hdimV]
      exact trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs
    rw [hdim] at h1
    exact Nat.cast_le.mp h1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV_le with hV0 | hV1
  · have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
    have hcl_sub : closure ({ξ} : Set 𝒳) ⊆ Set.range ιV :=
      ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
    obtain ⟨v, hv⟩ := hcl_sub hz_cl
    have hz_eq : z = ξ := by
      rw [← hv, Subsingleton.elim v (genericPoint V), hgenV]
    exact absurd (by change z ∈ _; rw [hz_eq]; exact hs ξ hξs hξm) hq_red
  · have hcl_sub : closure ({ξ} : Set 𝒳) ⊆ Set.range ιV :=
      ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
    obtain ⟨v, hv⟩ := hcl_sub hz_cl
    have hv_ne : v ≠ genericPoint V := fun h ↦
      hq_red (by change z ∈ _; rw [← hv, h, hgenV]; exact hs ξ hξs hξm)
    have hv_cl : IsClosed ({v} : Set V) := closed_singleton_of_ne_genericPoint_curve hV1 hv_ne
    simpa [hv, Set.image_singleton] using ιV.isClosedEmbedding.isClosedMap {v} hv_cl

/-- Canonical monoidal pullback isomorphism `j^* (N^r) ≅ (j^* N)^r` for invertible sheaves. -/
def pullbackNpowIso {X 𝒳 : Scheme.{u}} (j : X ⟶ 𝒳) (N : InvertibleSheaf 𝒳) :
    ∀ r : ℕ, (InvertibleSheaf.pullback j).obj (N.npow r) ≅
      ((InvertibleSheaf.pullback j).obj N).npow r
  | 0 => pullbackTrivialIso j
  | r + 1 => pullbackTensorIso j (N.npow r) N ≪≫ tensorCongrLeft (pullbackNpowIso j N r)

/-- `pullbackNpowIso j N r` sends the pulled-back tensor-power section `j^* (s^{⊗ r})` on `⊤`
to the `r`-th tensor power `(j^* s)^{⊗ r}` of the pulled-back section. -/
theorem pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection {X 𝒳 : Scheme.{u}}
    (j : X ⟶ 𝒳) (N : InvertibleSheaf 𝒳) (r : ℕ) (s : Γ(N.obj, ⊤)) :
    (pullbackNpowIso j N r).hom.hom.app ⊤
        (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top (tensorPowSection N r ⊤ s)) =
      tensorPowSection ((InvertibleSheaf.pullback j).obj N) r ⊤
        (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s) := by
  induction r with
  | zero =>
    have h1 := pullbackTrivialIso_hom_pullbackSections_trivialOneSection j ⊤
    have hnat := (pullbackTrivialIso j).hom.hom.mapPresheaf.naturality_apply
      (homOfLE (by simp : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤)).op
      (j.pullbackSections (InvertibleSheaf.trivial 𝒳).obj ⊤ (trivialOneSection ⊤))
    have hpb : j.pullbackSectionsLE (InvertibleSheaf.trivial 𝒳).obj ⊤ ⊤ le_top
        (trivialOneSection ⊤) =
        ((InvertibleSheaf.pullback j).obj (InvertibleSheaf.trivial 𝒳)).obj.presheaf.map
          (homOfLE (by simp : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤)).op
          (j.pullbackSections (InvertibleSheaf.trivial 𝒳).obj ⊤ (trivialOneSection ⊤)) :=
      Scheme.Hom.pullbackSectionsLE_apply j (InvertibleSheaf.trivial 𝒳).obj ⊤ ⊤ le_top _
    change (pullbackTrivialIso j).hom.hom.app ⊤
      (j.pullbackSectionsLE (InvertibleSheaf.trivial 𝒳).obj ⊤ ⊤ le_top
        (trivialOneSection ⊤)) = trivialOneSection ⊤
    rw [hpb]
    change ((pullbackTrivialIso j).hom.hom.mapPresheaf.app (op ⊤)) _ = _
    rw [hnat]
    change (InvertibleSheaf.trivial X).obj.presheaf.map
      (homOfLE (by simp : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤)).op
      ((pullbackTrivialIso j).hom.hom.app (j ⁻¹ᵁ ⊤)
        (j.pullbackSections (InvertibleSheaf.trivial 𝒳).obj ⊤ (trivialOneSection ⊤))) =
      trivialOneSection ⊤
    rw [h1]
    have heps : (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤
        ((InvertibleSheaf.trivial X).obj.presheaf.map
          (homOfLE (by simp : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤)).op
          (trivialOneSection (j ⁻¹ᵁ ⊤))) =
        (1 : Γ(X, ⊤)) := by
      let hle : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤ := le_top
      have hnat2 := (InvertibleSheaf.trivialObjIsoUnit X).hom.mapPresheaf.naturality_apply
        (homOfLE hle).op (trivialOneSection (j ⁻¹ᵁ ⊤))
      have hc1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ ⊤)
          (trivialOneSection (j ⁻¹ᵁ ⊤)) = (1 : Γ(X, j ⁻¹ᵁ ⊤)) :=
        (app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) (j ⁻¹ᵁ ⊤) _).trans
          (ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε (j ⁻¹ᵁ ⊤)) _)
      change ((InvertibleSheaf.trivialObjIsoUnit X).hom.mapPresheaf.app (op ⊤)) _ = _
      rw [hnat2]
      change ((𝟙_ X.Modules).presheaf.map (homOfLE hle).op)
        ((InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ ⊤)
          (trivialOneSection (j ⁻¹ᵁ ⊤))) = (1 : Γ(X, ⊤))
      rw [hc1]
      exact map_one (X.presheaf.map (homOfLE hle).op).hom
    apply (ConcreteCategory.bijective_of_isIso
      ((InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤)).1
    rw [heps]
    exact ((app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) ⊤ _).trans
      (ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε ⊤) _)).symm
  | succ r ih =>
    let er := pullbackNpowIso j N r
    let Nr := N.npow r
    let N_X := (InvertibleSheaf.pullback j).obj N
    let hle : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤ := le_top
    have hnat1 := (pullbackTensorIso j Nr N).hom.hom.mapPresheaf.naturality_apply
      (homOfLE hle).op
      (j.pullbackSections (Nr.tensorProduct N).obj ⊤
        (ContinuousMetric.tensorSection ⊤ (tensorPowSection N r ⊤ s) s))
    have hnat2 := (tensorCongrLeft (L₂ := N_X) er).hom.hom.mapPresheaf.naturality_apply
      (homOfLE hle).op
      (ContinuousMetric.tensorSection (j ⁻¹ᵁ ⊤)
        (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))
        (j.pullbackSections N.obj ⊤ s))
    have hpb : j.pullbackSectionsLE (Nr.tensorProduct N).obj ⊤ ⊤ le_top
        (ContinuousMetric.tensorSection ⊤ (tensorPowSection N r ⊤ s) s) =
        ((InvertibleSheaf.pullback j).obj (Nr.tensorProduct N)).obj.presheaf.map
          (homOfLE hle).op
          (j.pullbackSections (Nr.tensorProduct N).obj ⊤
            (ContinuousMetric.tensorSection ⊤ (tensorPowSection N r ⊤ s) s)) :=
      Scheme.Hom.pullbackSectionsLE_apply j (Nr.tensorProduct N).obj ⊤ ⊤ le_top _
    change (tensorCongrLeft (L₂ := N_X) er).hom.hom.app ⊤
      ((pullbackTensorIso j Nr N).hom.hom.app ⊤
        (j.pullbackSectionsLE (Nr.tensorProduct N).obj ⊤ ⊤ le_top
          (ContinuousMetric.tensorSection ⊤ (tensorPowSection N r ⊤ s) s))) =
      ContinuousMetric.tensorSection ⊤ (tensorPowSection N_X r ⊤
        (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s)) (j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s)
    rw [hpb]
    have hnat1' : (pullbackTensorIso j Nr N).hom.hom.app ⊤
        (((InvertibleSheaf.pullback j).obj (Nr.tensorProduct N)).obj.presheaf.map
          (homOfLE hle).op
          (j.pullbackSections (Nr.tensorProduct N).obj ⊤
            (ContinuousMetric.tensorSection ⊤ (tensorPowSection N r ⊤ s) s))) =
        (((InvertibleSheaf.pullback j).obj Nr).tensorProduct N_X).obj.presheaf.map
          (homOfLE hle).op
          ((pullbackTensorIso j Nr N).hom.hom.app (j ⁻¹ᵁ ⊤)
            (j.pullbackSections (Nr.tensorProduct N).obj ⊤
              (ContinuousMetric.tensorSection ⊤ (tensorPowSection N r ⊤ s) s))) := hnat1
    rw [hnat1', pullbackTensorIso_hom_pullbackSections_tensorSection]
    have hnat2' : (tensorCongrLeft (L₂ := N_X) er).hom.hom.app ⊤
        ((((InvertibleSheaf.pullback j).obj Nr).tensorProduct N_X).obj.presheaf.map
          (homOfLE hle).op
          (ContinuousMetric.tensorSection (j ⁻¹ᵁ ⊤)
            (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))
            (j.pullbackSections N.obj ⊤ s))) =
        ((N_X.npow r).tensorProduct N_X).obj.presheaf.map
          (homOfLE hle).op
          ((tensorCongrLeft (L₂ := N_X) er).hom.hom.app (j ⁻¹ᵁ ⊤)
            (ContinuousMetric.tensorSection (j ⁻¹ᵁ ⊤)
              (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))
              (j.pullbackSections N.obj ⊤ s))) := hnat2
    have hstep : (tensorCongrLeft (L₂ := N_X) er).hom.hom.app ⊤
        ((((InvertibleSheaf.pullback j).obj Nr).tensorProduct N_X).obj.presheaf.map
          (homOfLE hle).op
          (ContinuousMetric.tensorSection (j ⁻¹ᵁ ⊤)
            (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))
            (j.pullbackSections N.obj ⊤ s))) =
        ContinuousMetric.tensorSection ⊤
          (((N_X.npow r).obj.presheaf.map (homOfLE hle).op)
            (er.hom.hom.app (j ⁻¹ᵁ ⊤)
              (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))))
          ((N_X.obj.presheaf.map (homOfLE hle).op)
            (j.pullbackSections N.obj ⊤ s)) :=
      hnat2'.trans ((congrArg (((N_X.npow r).tensorProduct N_X).obj.presheaf.map
        (homOfLE hle).op) (tensorCongrLeft_hom_tensorSection er _ _ _)).trans
        (map_tensorSection (N_X.npow r) N_X (homOfLE hle) _ _))
    have hpb_Nr : ((N_X.npow r).obj.presheaf.map (homOfLE hle).op)
        (er.hom.hom.app (j ⁻¹ᵁ ⊤) (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))) =
        er.hom.hom.app ⊤ (j.pullbackSectionsLE Nr.obj ⊤ ⊤ le_top
          (tensorPowSection N r ⊤ s)) := by
      have hn := er.hom.hom.mapPresheaf.naturality_apply (homOfLE hle).op
        (j.pullbackSections Nr.obj ⊤ (tensorPowSection N r ⊤ s))
      exact hn.symm.trans (congrArg (er.hom.hom.app ⊤)
        (Scheme.Hom.pullbackSectionsLE_apply j Nr.obj ⊤ ⊤ le_top _)).symm
    have hpb_N : (N_X.obj.presheaf.map (homOfLE hle).op)
        (j.pullbackSections N.obj ⊤ s) = j.pullbackSectionsLE N.obj ⊤ ⊤ le_top s :=
      (Scheme.Hom.pullbackSectionsLE_apply j N.obj ⊤ ⊤ le_top s).symm
    exact hstep.trans (by rw [hpb_Nr, hpb_N, ih])

private lemma quot_mk_eq_factor {B : Type*} [CommRing B] (I J : Ideal B) (h : I ≤ J) (x : B) :
    Ideal.Quotient.factor h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := rfl

private lemma algEquiv_spectralNorm_quot_of_algHom {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {A B : Type u} [CommRing A] [Algebra K A]
    [Module.Finite K A] [CommRing B] [Algebra K B] [Module.Finite K B]
    (𝔪A : MaximalSpectrum A) (𝔪B : MaximalSpectrum B)
    (φ : A →ₐ[K] (B ⧸ 𝔪B.asIdeal))
    (hker : RingHom.ker φ.toRingHom = 𝔪A.asIdeal)
    (hsurj : Function.Surjective φ)
    (a : A) (b : B) (hab : φ a = Ideal.Quotient.mk 𝔪B.asIdeal b) :
    (let _ := Ideal.Quotient.field 𝔪B.asIdeal
     spectralNorm K (B ⧸ 𝔪B.asIdeal) (Ideal.Quotient.mk 𝔪B.asIdeal b)) =
    (let _ := Ideal.Quotient.field 𝔪A.asIdeal
     spectralNorm K (A ⧸ 𝔪A.asIdeal) (Ideal.Quotient.mk 𝔪A.asIdeal a)) := by
  let _ : Field (B ⧸ 𝔪B.asIdeal) := Ideal.Quotient.field 𝔪B.asIdeal
  let _ : Field (A ⧸ 𝔪A.asIdeal) := Ideal.Quotient.field 𝔪A.asIdeal
  have _ : Module.Finite K (B ⧸ 𝔪B.asIdeal) := Module.Finite.quotient K _
  have _ : Module.Finite K (A ⧸ 𝔪A.asIdeal) := Module.Finite.quotient K _
  let e_ker : (A ⧸ 𝔪A.asIdeal) ≃ₐ[K] (A ⧸ RingHom.ker φ.toRingHom) :=
    { __ := Ideal.quotEquivOfEq hker.symm
      commutes' := fun _ ↦ rfl }
  let e_field : (A ⧸ 𝔪A.asIdeal) ≃ₐ[K] (B ⧸ 𝔪B.asIdeal) :=
    e_ker.trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have he_val :
      e_field (Ideal.Quotient.mk 𝔪A.asIdeal a) = Ideal.Quotient.mk 𝔪B.asIdeal b := by
    rw [← hab]
    rfl
  rw [← he_val]
  exact algEquiv_spectralNorm e_field (Ideal.Quotient.mk 𝔪A.asIdeal a)

/-- Pair-determinant evaluation formula: for a basepoint-free pair `(t₀, t₁)` on an ample
model sheaf `N` avoiding all maximal special-fiber points and `Z_bad`, and sections `(u_L, t_L)`
of `L ≅ j^* (N^r)` with `t_L = eN(j^* t₀^r)`, `D(t_L) ⊔ D(u_L) = ⊤`, and `U := D(u_L)` affine,
the quotient `Q_U := Γ(X, U) ⧸ (t_L / u_L)` is finite-dimensional over `K` and
`-Real.log ‖det_K(· ḡ on Q_U)‖` equals the multiplicity- and `N`-degree-weighted sum of `val`
over `topSpecialFiberPoints K 𝒳`. -/
lemma neg_log_norm_det_of_pair {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (Z_bad : Finset 𝒳)
    (hZ_inter : ∀ η₁ η₂ : topSpecialFiberPoints K 𝒳, η₁ ≠ η₂ →
      closure ({η₁.1} : Set 𝒳) ∩ closure ({η₂.1} : Set 𝒳) ⊆ (Z_bad : Set 𝒳))
    (N : InvertibleSheaf 𝒳) (hN_ample : (LineBundleClass.mk N).IsAmple)
    (t₀ t₁ : Γ(N.obj, ⊤))
    (ht_ms : ∀ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ →
      ξ ∈ N.obj.nonvanishingLocus t₀ ∧ ξ ∈ N.obj.nonvanishingLocus t₁)
    (ht_Zbad : ∀ z ∈ Z_bad,
      z ∈ N.obj.nonvanishingLocus t₀ ∧ z ∈ N.obj.nonvanishingLocus t₁)
    (ht_cov : N.obj.nonvanishingLocus t₀ ⊔ N.obj.nonvanishingLocus t₁ = ⊤)
    {L : InvertibleSheaf X} {r : ℕ} (hr : 1 ≤ r)
    (eN : (InvertibleSheaf.pullback j).obj (N.npow r) ≅ L)
    (u_L t_L : Γ(L.obj, ⊤))
    (ht_L_eq : t_L = eN.hom.hom.app ⊤ (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top
      (tensorPowSection N r ⊤ t₀)))
    (hcov_u : L.obj.nonvanishingLocus t_L ⊔ L.obj.nonvanishingLocus u_L = ⊤)
    (hU_aff : IsAffineOpen (L.obj.nonvanishingLocus u_L))
    (g : Γ(X, L.obj.nonvanishingLocus u_L))
    (hg_unit :
      IsUnit (Ideal.Quotient.mk (Ideal.span {InvertibleSheaf.sectionRatio L u_L t_L le_rfl}) g))
    (val : topSpecialFiberPoints K 𝒳 → ℝ)
    (hg_eval : ∀ (η : topSpecialFiberPoints K 𝒳) (q : X.BerkovichAnalytification K),
      q.point ∉ L.obj.nonvanishingLocus t_L →
      reductionCenter h𝒳 q ∈ closure ({η.1} : Set 𝒳) \ (Z_bad : Set 𝒳) →
      -Real.log (X.evalNorm K (L.obj.nonvanishingLocus u_L) g q) = val η) :
    let R := NormedField.valuationSubring K
    let U := L.obj.nonvanishingLocus u_L
    let B_U := Γ(X, U)
    let _ : Algebra K B_U :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
    let q_U : B_U := InvertibleSheaf.sectionRatio L u_L t_L le_rfl
    let Q_U := B_U ⧸ Ideal.span {q_U}
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    let _ : Fintype (topSpecialFiberPoints K 𝒳) :=
      (finite_topSpecialFiberPoints h𝒳 hdim).fintype
    Module.Finite K Q_U ∧
    -Real.log ‖(LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q_U}) g)).det‖ =
      (r : ℝ) * ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N : ℝ) * val η := by
  classical
  intro R U B_U _ q_U Q_U _ _
  let κ := IsLocalRing.ResidueField R
  let N_X := (InvertibleSheaf.pullback j).obj N
  let t₀_X : Γ(N_X.obj, ⊤) := j.pullbackSectionsLE N.obj ⊤ ⊤ le_top t₀
  let t₁_X : Γ(N_X.obj, ⊤) := j.pullbackSectionsLE N.obj ⊤ ⊤ le_top t₁
  let V₁_X : X.Opens := N_X.obj.nonvanishingLocus t₁_X
  let t₀_V₁ : Γ(X, V₁_X) := InvertibleSheaf.sectionRatio N_X t₁_X t₀_X le_rfl
  let Q₁ := Γ(X, V₁_X) ⧸ Ideal.span {t₀_V₁}
  let _ : Algebra K Γ(X, V₁_X) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ V₁_X le_top).hom.toAlgebra
  have hfin : IsFinite (pairToProjectiveLine R N t₀ t₁ ht_cov) :=
    isFinite_pairToProjectiveLine_model h𝒳 hdim N hN_ample t₀ t₁ ht_cov
  have ht₀_avoid : ∀ ξ₁ ξ₂ : 𝒳,
      (𝒳 ↘ Spec (.of R)) ξ₁ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ₁ →
      (𝒳 ↘ Spec (.of R)) ξ₂ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ₂ →
      ξ₁ ≠ ξ₂ →
      closure ({ξ₁} : Set 𝒳) ∩ closure ({ξ₂} : Set 𝒳) ⊆
        (N.obj.nonvanishingLocus t₀ : Set 𝒳) := by
    intro ξ₁ ξ₂ h₁s h₁m h₂s h₂m hne z hz
    have htr : ∀ {ξ : 𝒳} (hξs : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R),
        (let _ : Algebra κ (𝒳.residueField ξ) :=
          (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
         Algebra.trdeg κ (𝒳.residueField ξ) = (1 : Cardinal) → False) →
        closure ({ξ} : Set 𝒳) = {ξ} := by
      intro ξ hξs hne1
      obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
        exists_integral_specialFiber_component K 𝒳 hξs
      let _ : Algebra κ (𝒳.residueField ξ) :=
        (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
      have hV_le : V.varietyDim κ ≤ 1 := by
        have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
          rw [hdimV]
          exact trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs
        rw [hdim] at h1
        exact Nat.cast_le.mp h1
      have hV0 : V.varietyDim κ = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV_le with h0 | h1
        · exact h0
        · exfalso; apply hne1; rw [← hdimV, h1, Nat.cast_one]
      have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
      have hcl_sub : closure ({ξ} : Set 𝒳) ⊆ Set.range ιV :=
        ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
      ext w
      constructor
      · intro hw
        obtain ⟨v, rfl⟩ := hcl_sub hw
        rw [Subsingleton.elim v (genericPoint V), hgenV]
        exact Set.mem_singleton _
      · intro hw
        rw [Set.mem_singleton_iff.mp hw]
        exact subset_closure (Set.mem_singleton ξ)
    let _ : Algebra κ (𝒳.residueField ξ₁) :=
      (specialFiberResidueFieldHom K 𝒳 h₁s).toAlgebra
    let _ : Algebra κ (𝒳.residueField ξ₂) :=
      (specialFiberResidueFieldHom K 𝒳 h₂s).toAlgebra
    by_cases h1 : Algebra.trdeg κ (𝒳.residueField ξ₁) = (1 : Cardinal)
    · by_cases h2 : Algebra.trdeg κ (𝒳.residueField ξ₂) = (1 : Cardinal)
      · exact (ht_Zbad z (hZ_inter ⟨ξ₁, h₁s, h1⟩ ⟨ξ₂, h₂s, h2⟩
          (fun h ↦ hne (congrArg Subtype.val h)) hz)).1
      · have hcl2 := htr h₂s h2
        have hzeq : z = ξ₂ := by simpa [hcl2] using hz.2
        exact hzeq ▸ (ht_ms ξ₂ h₂s h₂m).1
    · have hcl1 := htr h₁s h1
      have hzeq : z = ξ₁ := by simpa [hcl1] using hz.1
      exact hzeq ▸ (ht_ms ξ₁ h₁s h₁m).1
  obtain ⟨hV₁_aff, hQ₁_fin, hmult_id⟩ :=
    horizontal_multiplicity_identity h𝒳 hdim N t₀ t₁ ht_cov hfin ht₀_avoid
  let e_npow := pullbackNpowIso j N r
  have he_npow := pullbackNpowIso_hom_pullbackSectionsLE_tensorPowSection j N r
  let α : N_X.npow r ≅ L := e_npow.symm ≪≫ eN
  let t₁_L : Γ(L.obj, ⊤) := eN.hom.hom.app ⊤
    (j.pullbackSectionsLE (N.npow r).obj ⊤ ⊤ le_top (tensorPowSection N r ⊤ t₁))
  have ht_L_α : t_L = α.hom.hom.app ⊤ (tensorPowSection N_X r ⊤ t₀_X) := by
    rw [ht_L_eq, ← he_npow t₀]
    exact congrArg (eN.hom.hom.app ⊤)
      (app_hom_inv_self ((SheafOfModules.isInvertible X).ι.mapIso e_npow) ⊤ _).symm
  have ht₁_L_α : t₁_L = α.hom.hom.app ⊤ (tensorPowSection N_X r ⊤ t₁_X) := by
    rw [← he_npow t₁]
    exact congrArg (eN.hom.hom.app ⊤)
      (app_hom_inv_self ((SheafOfModules.isInvertible X).ι.mapIso e_npow) ⊤ _).symm
  have hloc₀ : L.obj.nonvanishingLocus t_L = N_X.obj.nonvanishingLocus t₀_X := by
    rw [ht_L_α]
    let eMod : (N_X.npow r).obj ≅ L.obj := (SheafOfModules.isInvertible X).ι.mapIso α
    have h1 := Scheme.Modules.nonvanishingLocus_hom_app eMod (tensorPowSection N_X r ⊤ t₀_X)
    change L.obj.nonvanishingLocus (α.hom.hom.app ⊤ (tensorPowSection N_X r ⊤ t₀_X)) =
      (N_X.npow r).obj.nonvanishingLocus (tensorPowSection N_X r ⊤ t₀_X) at h1
    rw [h1, nonvanishingLocus_tensorPowSection_of_pos N_X hr ⊤ t₀_X]
  have hloc₁ : L.obj.nonvanishingLocus t₁_L = V₁_X := by
    rw [ht₁_L_α]
    let eMod : (N_X.npow r).obj ≅ L.obj := (SheafOfModules.isInvertible X).ι.mapIso α
    have h1 := Scheme.Modules.nonvanishingLocus_hom_app eMod (tensorPowSection N_X r ⊤ t₁_X)
    change L.obj.nonvanishingLocus (α.hom.hom.app ⊤ (tensorPowSection N_X r ⊤ t₁_X)) =
      (N_X.npow r).obj.nonvanishingLocus (tensorPowSection N_X r ⊤ t₁_X) at h1
    rw [h1, nonvanishingLocus_tensorPowSection_of_pos N_X hr ⊤ t₁_X]
  have hcov_t : L.obj.nonvanishingLocus t_L ⊔ L.obj.nonvanishingLocus t₁_L = ⊤ := by
    rw [hloc₀, hloc₁]
    have hl0 : N_X.obj.nonvanishingLocus t₀_X = j ⁻¹ᵁ N.obj.nonvanishingLocus t₀ :=
      (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j N ⊤ ⊤ le_top t₀).trans
        (top_inf_eq _)
    have hl1 : V₁_X = j ⁻¹ᵁ N.obj.nonvanishingLocus t₁ :=
      (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j N ⊤ ⊤ le_top t₁).trans
        (top_inf_eq _)
    rw [hl0, hl1]
    ext x
    change x ∈ j ⁻¹ᵁ N.obj.nonvanishingLocus t₀ ∨
      x ∈ j ⁻¹ᵁ N.obj.nonvanishingLocus t₁ ↔ True
    have hjx : j x ∈ N.obj.nonvanishingLocus t₀ ⊔ N.obj.nonvanishingLocus t₁ := by
      rw [ht_cov]; trivial
    simpa [iff_true] using hjx
  have hV_L_aff : IsAffineOpen (L.obj.nonvanishingLocus t₁_L) := hloc₁ ▸ hV₁_aff
  let V_L := L.obj.nonvanishingLocus t₁_L
  let _ : Algebra K Γ(X, V_L) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ V_L le_top).hom.toAlgebra
  obtain ⟨eUV, _, heUV_pt⟩ :=
    quotient_sectionRatio_equiv (K := K) L t_L u_L t₁_L hcov_u hcov_t hU_aff hV_L_aff
  let q_VL : Γ(X, V_L) := InvertibleSheaf.sectionRatio L t₁_L t_L le_rfl
  let Q_VL := Γ(X, V_L) ⧸ Ideal.span {q_VL}
  have hVeq : V_L = V₁_X := hloc₁
  let resV : Γ(X, V_L) ≃ₐ[K] Γ(X, V₁_X) :=
    { __ := (X.presheaf.mapIso (eqToIso hVeq.symm).op).commRingCatIsoToRingEquiv
      commutes' := fun c ↦ by
        exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·)
          (Scheme.Hom.appLE_map (X ↘ Spec (.of K)) le_top (eqToHom hVeq.symm).op)) c }
  have hq_VL_eq : resV q_VL = t₀_V₁ ^ r := by
    have hV₁_le : V₁_X ≤ L.obj.nonvanishingLocus t₁_L := hloc₁.symm.le
    have hV₁_nv :
        V₁_X ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map V₁_X.leTop.op t₁_L) := by
      rw [Scheme.Modules.nonvanishingLocus_map]
      exact le_inf le_rfl hV₁_le
    refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hV₁_nv ?_
    have h1 := congrArg (L.obj.val.map (eqToHom hVeq.symm).op)
      (InvertibleSheaf.sectionRatio_smul L t₁_L t_L le_rfl)
    have hsm1 := (PresheafOfModules.map_smul L.obj.val (eqToHom hVeq.symm).op q_VL
      (L.obj.presheaf.map V_L.leTop.op t₁_L)).symm.trans h1
    change resV q_VL • L.obj.presheaf.map (eqToHom hVeq.symm).op
        (L.obj.presheaf.map V_L.leTop.op t₁_L) =
      L.obj.presheaf.map (eqToHom hVeq.symm).op (L.obj.presheaf.map V_L.leTop.op t_L) at hsm1
    have hcomp_t₁ : L.obj.presheaf.map (eqToHom hVeq.symm).op
        (L.obj.presheaf.map V_L.leTop.op t₁_L) =
        L.obj.presheaf.map V₁_X.leTop.op t₁_L :=
      ConcreteCategory.congr_hom (L.obj.presheaf.map_comp _ _).symm t₁_L
    have hcomp_t₀ : L.obj.presheaf.map (eqToHom hVeq.symm).op
        (L.obj.presheaf.map V_L.leTop.op t_L) =
        L.obj.presheaf.map V₁_X.leTop.op t_L :=
      ConcreteCategory.congr_hom (L.obj.presheaf.map_comp _ _).symm t_L
    rw [hcomp_t₁, hcomp_t₀] at hsm1
    dsimp only
    rw [hsm1]
    have hsm_N : t₀_V₁ • N_X.obj.presheaf.map V₁_X.leTop.op t₁_X =
        N_X.obj.presheaf.map V₁_X.leTop.op t₀_X :=
      InvertibleSheaf.sectionRatio_smul N_X t₁_X t₀_X le_rfl
    have hnp := tensorPowSection_smul N_X r V₁_X t₀_V₁ (N_X.obj.presheaf.map V₁_X.leTop.op t₁_X)
    rw [hsm_N, ← map_tensorPowSection N_X r V₁_X.leTop t₁_X,
      ← map_tensorPowSection N_X r V₁_X.leTop t₀_X] at hnp
    have hα_app := congrArg (α.hom.hom.app V₁_X) hnp.symm
    rw [Scheme.Modules.Hom.app_smul] at hα_app
    have hnat_α : ∀ s : Γ((N_X.npow r).obj, ⊤),
        α.hom.hom.app V₁_X ((N_X.npow r).obj.presheaf.map V₁_X.leTop.op s) =
          L.obj.presheaf.map V₁_X.leTop.op (α.hom.hom.app ⊤ s) := fun s ↦
      α.hom.hom.mapPresheaf.naturality_apply V₁_X.leTop.op s
    rw [hnat_α, hnat_α, ← ht_L_α, ← ht₁_L_α] at hα_app
    exact hα_app.symm
  let I_r : Ideal Γ(X, V₁_X) := Ideal.span {t₀_V₁ ^ r}
  let Q_r := Γ(X, V₁_X) ⧸ I_r
  have hspan_map : I_r = Ideal.map resV.toRingHom (Ideal.span {q_VL}) := by
    have hq' : resV.toRingHom q_VL = t₀_V₁ ^ r := hq_VL_eq
    rw [Ideal.map_span, Set.image_singleton, hq']
  let e_Vr : Q_VL ≃ₐ[K] Q_r :=
    { __ := Ideal.quotientEquiv (Ideal.span {q_VL}) I_r resV.toRingEquiv hspan_map
      commutes' := fun c ↦ by
        change Ideal.Quotient.mk I_r (resV (algebraMap K Γ(X, V_L) c)) = algebraMap K Q_r c
        rw [resV.commutes]
        rfl }
  let e : Q_U ≃ₐ[K] Q_r := eUV.trans e_Vr
  have hx₀ :
      ∃ x₀ : X, j x₀ ∈ N.obj.nonvanishingLocus t₀ ⊓ N.obj.nonvanishingLocus t₁ := by
    have hx_ex : ∃ x : X, x ≠ genericPoint X := by
      by_contra! hall
      have _ : Subsingleton X := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      have h0 : X.varietyDim K = 0 :=
        (Scheme.varietyDim_eq_zero_iff_subsingleton K).mpr inferInstance
      omega
    obtain ⟨x_pt, hx_ne⟩ := hx_ex
    have hx_cl : IsClosed ({x_pt} : Set X) := closed_singleton_of_ne_genericPoint_curve hdim hx_ne
    let q_any : X.BerkovichAnalytification K := closedPointBerkovich x_pt hx_cl
    have hz_sp := reductionCenter_over_eq_closedPoint h𝒳 q_any
    obtain ⟨ξ, hξs, hξm, _⟩ := exists_maximal_specialFiber_specializes K 𝒳 hz_sp
    have hξ_both := ht_ms ξ hξs hξm
    have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    have hj_gen : genericPoint 𝒳 ∈ Set.range j :=
      ((genericPoint_spec 𝒳).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
        ⟨j x_pt, trivial, ⟨x_pt, rfl⟩⟩
    obtain ⟨x₀, hx₀_eq⟩ := hj_gen
    have hgen_both : genericPoint 𝒳 ∈
        (N.obj.nonvanishingLocus t₀ ⊓ N.obj.nonvanishingLocus t₁ : 𝒳.Opens) :=
      ((genericPoint_spec 𝒳).mem_open_set_iff
        (N.obj.nonvanishingLocus t₀ ⊓ N.obj.nonvanishingLocus t₁).isOpen).mpr
        ⟨ξ, trivial, hξ_both⟩
    exact ⟨x₀, hx₀_eq.symm ▸ hgen_both⟩
  obtain ⟨x₀, hx₀_0, hx₀_1⟩ := hx₀
  have hV₁_ne : Nonempty V₁_X := ⟨⟨x₀, by
    have hl1 : V₁_X = j ⁻¹ᵁ N.obj.nonvanishingLocus t₁ :=
      (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j N ⊤ ⊤ le_top t₁).trans
        (top_inf_eq _)
    rw [hl1]
    exact hx₀_1⟩⟩
  have ht₀_V₁_ne : t₀_V₁ ≠ 0 := by
    intro h0
    have hsm := InvertibleSheaf.sectionRatio_smul N_X t₁_X t₀_X le_rfl
    change t₀_V₁ • N_X.obj.presheaf.map V₁_X.leTop.op t₁_X =
      N_X.obj.presheaf.map V₁_X.leTop.op t₀_X at hsm
    rw [h0, zero_smul] at hsm
    have ht0 : t₀_X = 0 := N_X.map_injective_of_isIntegral V₁_X.leTop
      (hsm.symm.trans (map_zero _).symm)
    have hx₀_mem : x₀ ∈ N_X.obj.nonvanishingLocus t₀_X := by
      have hl0 : N_X.obj.nonvanishingLocus t₀_X = j ⁻¹ᵁ N.obj.nonvanishingLocus t₀ :=
        (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j N ⊤ ⊤ le_top t₀).trans
          (top_inf_eq _)
      rw [hl0]
      exact hx₀_0
    rw [ht0, Scheme.Modules.nonvanishingLocus_zero] at hx₀_mem
    exact hx₀_mem
  have _ : IsFractionRing Γ(X, V₁_X) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V₁_X hV₁_aff
  have _ : IsDomain Γ(X, V₁_X) :=
    Function.Injective.isDomain _ (IsFractionRing.injective Γ(X, V₁_X) X.functionField)
  have hQ₁_fin' : Module.Finite K (Γ(X, V₁_X) ⧸ Ideal.span {t₀_V₁}) := hQ₁_fin
  obtain ⟨b_lift, hb_lift⟩ := Ideal.Quotient.mk_surjective
    (e (Ideal.Quotient.mk (Ideal.span {q_U}) g))
  obtain ⟨hQr_fin, hdet_pow⟩ := det_mulLeft_quot_pow t₀_V₁ ht₀_V₁_ne hQ₁_fin' b_lift r
  have hQU_fin : Module.Finite K Q_U := Module.Finite.equiv e.symm.toLinearEquiv
  refine ⟨hQU_fin, ?_⟩
  have hdet_e : (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q_U}) g)).det =
      (LinearMap.mulLeft K (Ideal.Quotient.mk I_r b_lift)).det := by
    have hconj : LinearMap.mulLeft K (Ideal.Quotient.mk I_r b_lift) =
        (e.toLinearEquiv : Q_U →ₗ[K] Q_r) ∘ₗ
          (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q_U}) g)) ∘ₗ
          (e.symm.toLinearEquiv : Q_r →ₗ[K] Q_U) := by
      refine LinearMap.ext fun x ↦ ?_
      change Ideal.Quotient.mk I_r b_lift * x =
        e (Ideal.Quotient.mk (Ideal.span {q_U}) g * e.symm x)
      rw [map_mul, e.apply_symm_apply, hb_lift]
    rw [hconj]
    exact (LinearMap.det_conj (LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {q_U}) g))
      e.toLinearEquiv).symm
  rw [hdet_e, hdet_pow, norm_pow, Real.log_pow, neg_mul_eq_mul_neg]
  congr 1
  let I₁ : Ideal Γ(X, V₁_X) := Ideal.span {t₀_V₁}
  have hle : I_r ≤ I₁ :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t₀_V₁ (by omega))
  let p_factor : Q_r →ₐ[K] Q₁ :=
    { __ := Ideal.Quotient.factor hle
      commutes' := fun _ ↦ rfl }
  have hp_surj : Function.Surjective p_factor := Ideal.Quotient.factor_surjective hle
  have hb_unit : IsUnit (Ideal.Quotient.mk I₁ b_lift) := by
    have hu1 : IsUnit (e (Ideal.Quotient.mk (Ideal.span {q_U}) g)) := hg_unit.map e.toRingHom
    rw [← hb_lift] at hu1
    exact hu1.map p_factor.toRingHom
  obtain ⟨hF_Q₁, w, _, _, hdet_Q₁⟩ := neg_log_norm_det_mulLeft_artinian (K := K) Q₁
  let _ : Fintype (MaximalSpectrum Q₁) := hF_Q₁
  have _ : IsArtinianRing Q₁ := IsArtinianRing.of_finite K Q₁
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical Q₁
  let n₁ : ℕ := n + 1
  have hn₁_pos : 0 < n₁ := Nat.succ_pos n
  have hn₁ : nilradical Q₁ ^ n₁ = ⊥ := by
    rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]
  have hw_uniq : ∀ 𝔪 : MaximalSpectrum Q₁,
      w 𝔪 * Module.finrank K (Q₁ ⧸ 𝔪.asIdeal) =
        Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) :=
    fun 𝔪 ↦ neg_log_norm_det_mulLeft_artinian_unique Q₁ w hdet_Q₁ hn₁ 𝔪
  have hqOf_ex : ∀ 𝔪 : MaximalSpectrum Q₁, ∃ q : X.BerkovichAnalytification K,
      q.point = hV₁_aff.fromSpec
        ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk I₁),
          (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime⟩ ∧
      (let _ := Ideal.Quotient.field 𝔪.asIdeal
       spectralNorm K (Q₁ ⧸ 𝔪.asIdeal)
         (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk I₁ b_lift)) =
         X.evalNorm K U g q) := by
    intro 𝔪
    let 𝔪_r : MaximalSpectrum Q_r :=
      ⟨𝔪.asIdeal.comap p_factor.toRingHom,
        Ideal.comap_isMaximal_of_surjective _ hp_surj⟩
    have _ := 𝔪_r.isMaximal
    let 𝔪_VL : MaximalSpectrum Q_VL :=
      ⟨𝔪_r.asIdeal.map e_Vr.symm.toRingHom,
        ringEquiv_map_isMaximal e_Vr.symm.toRingEquiv 𝔪_r.asIdeal⟩
    have _ := 𝔪_VL.isMaximal
    let 𝔪_U : MaximalSpectrum Q_U :=
      ⟨𝔪_VL.asIdeal.map eUV.symm.toRingHom,
        ringEquiv_map_isMaximal eUV.symm.toRingEquiv 𝔪_VL.asIdeal⟩
    have _ := 𝔪_U.isMaximal
    obtain ⟨hx_cl, hq_pt, hq_norm⟩ :=
      closedPointBerkovich_evalNorm_eq_spectralNorm hdim hU_aff (Ideal.span {q_U}) hQU_fin 𝔪_U
    refine ⟨closedPointBerkovich (K := K) _ hx_cl, ?_, ?_⟩
    · rw [hq_pt]
      change hU_aff.fromSpec
          ⟨𝔪_U.asIdeal.comap (Ideal.Quotient.mk _), comap_mk_isPrime _ 𝔪_U⟩ =
        hV₁_aff.fromSpec
          ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk I₁),
            (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime⟩
      have hVL_U : 𝔪_VL = ⟨𝔪_U.asIdeal.map eUV.toRingHom,
          ringEquiv_map_isMaximal eUV.toRingEquiv 𝔪_U.asIdeal⟩ := by
        apply MaximalSpectrum.ext
        dsimp only [𝔪_U]
        rw [Ideal.map_map]
        have hcomp : eUV.toRingEquiv.toRingHom.comp eUV.symm.toRingEquiv.toRingHom =
            RingHom.id Q_VL := by
          ext x; exact eUV.apply_symm_apply x
        rw [hcomp, Ideal.map_id]
      rw [heUV_pt 𝔪_U, ← hVL_U]
      have hfacV : Spec.map (CommRingCat.ofHom resV.toRingHom) ≫ hV_L_aff.fromSpec =
          hV₁_aff.fromSpec := by
        have h1 : Spec.map (X.presheaf.map (eqToIso hVeq.symm).hom.op) ≫ hV_L_aff.fromSpec =
            hV₁_aff.fromSpec := by
          have h2 := IsAffineOpen.SpecMap_appLE_fromSpec (𝟙 X) hV_L_aff hV₁_aff hVeq.symm.le
          have happ : Scheme.Hom.appLE (𝟙 X) V_L V₁_X hVeq.symm.le =
              X.presheaf.map (eqToIso hVeq.symm).hom.op := by
            simp [Scheme.Hom.appLE]; rfl
          rwa [happ, Category.comp_id] at h2
        have hres : CommRingCat.ofHom resV.toRingHom =
            X.presheaf.map (eqToIso hVeq.symm).hom.op :=
          CommRingCat.hom_ext <| RingHom.ext fun _ ↦ rfl
        rwa [hres]
      have hcomap_eq : 𝔪_VL.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {q_VL})) =
          (𝔪.asIdeal.comap (Ideal.Quotient.mk I₁)).comap resV.toRingHom := by
        ext a
        change Ideal.Quotient.mk (Ideal.span {q_VL}) a ∈ 𝔪_VL.asIdeal ↔
          Ideal.Quotient.mk I₁ (resV a) ∈ 𝔪.asIdeal
        have h1 : Ideal.Quotient.mk (Ideal.span {q_VL}) a ∈ 𝔪_VL.asIdeal ↔
            e_Vr (Ideal.Quotient.mk (Ideal.span {q_VL}) a) ∈ 𝔪_r.asIdeal := by
          dsimp only [𝔪_VL]
          rw [Ideal.mem_map_iff_of_surjective e_Vr.symm.toRingEquiv.toRingHom
            e_Vr.symm.surjective]
          constructor
          · rintro ⟨y, hy, hyx⟩
            have hsq : e_Vr (e_Vr.symm.toRingEquiv.toRingHom y) = y := e_Vr.apply_symm_apply y
            rwa [← hyx, hsq]
          · intro h
            exact ⟨e_Vr (Ideal.Quotient.mk (Ideal.span {q_VL}) a), h,
              e_Vr.symm_apply_apply _⟩
        rw [h1]
        rfl
      have hp_eq : (⟨𝔪_VL.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {q_VL})),
          comap_mk_isPrime _ 𝔪_VL⟩ : PrimeSpectrum Γ(X, V_L)) =
          Spec.map (CommRingCat.ofHom resV.toRingHom)
            ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk I₁),
              (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime⟩ := by
        apply PrimeSpectrum.ext
        exact hcomap_eq
      rw [hp_eq]
      exact congrArg (fun f : Spec (CommRingCat.of Γ(X, V₁_X)) ⟶ X ↦ f _) hfacV
    · rw [hq_norm g]
      let φ_res : Q_U →ₐ[K] (Q₁ ⧸ 𝔪.asIdeal) :=
        { __ := (Ideal.Quotient.mk 𝔪.asIdeal).comp (p_factor.toRingHom.comp e.toRingHom)
          commutes' := fun c ↦ by
            change Ideal.Quotient.mk 𝔪.asIdeal (p_factor (e (algebraMap K Q_U c))) =
              algebraMap K (Q₁ ⧸ 𝔪.asIdeal) c
            rw [e.commutes, p_factor.commutes]
            rfl }
      have hker_φ : RingHom.ker φ_res.toRingHom = 𝔪_U.asIdeal := by
        ext x
        rw [RingHom.mem_ker]
        change Ideal.Quotient.mk 𝔪.asIdeal (p_factor (e x)) = 0 ↔ x ∈ 𝔪_U.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change p_factor (e x) ∈ 𝔪.asIdeal ↔ x ∈ 𝔪_U.asIdeal
        have h1 : x ∈ 𝔪_U.asIdeal ↔ e x ∈ 𝔪_r.asIdeal := by
          have hUV : ∀ a : Q_U, a ∈ 𝔪_U.asIdeal ↔ eUV a ∈ 𝔪_VL.asIdeal := by
            intro a
            dsimp only [𝔪_U]
            rw [Ideal.mem_map_iff_of_surjective eUV.symm.toRingHom eUV.symm.surjective]
            constructor
            · rintro ⟨y, hy, hyx⟩
              have hsq : eUV (eUV.symm.toRingHom y) = y := eUV.apply_symm_apply y
              rwa [← hyx, hsq]
            · intro ha
              exact ⟨eUV a, ha, eUV.symm_apply_apply a⟩
          have hVr : ∀ b : Q_VL, b ∈ 𝔪_VL.asIdeal ↔ e_Vr b ∈ 𝔪_r.asIdeal := by
            intro b
            dsimp only [𝔪_VL]
            rw [Ideal.mem_map_iff_of_surjective e_Vr.symm.toRingHom e_Vr.symm.surjective]
            constructor
            · rintro ⟨z, hz, hzy⟩
              have hsq : e_Vr (e_Vr.symm.toRingHom z) = z := e_Vr.apply_symm_apply z
              rwa [← hzy, hsq]
            · intro hb
              exact ⟨e_Vr b, hb, e_Vr.symm_apply_apply b⟩
          exact (hUV x).trans (hVr (eUV x))
        rw [h1]
        rfl
      have hsurj_φ : Function.Surjective φ_res := fun y ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨w, rfl⟩ := hp_surj z
        refine ⟨e.symm w, ?_⟩
        change Ideal.Quotient.mk 𝔪.asIdeal (p_factor (e (e.symm w))) = _
        rw [e.apply_symm_apply]
      have hab : φ_res (Ideal.Quotient.mk (Ideal.span {q_U}) g) =
          Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk I₁ b_lift) := by
        change Ideal.Quotient.mk 𝔪.asIdeal
          (p_factor (e (Ideal.Quotient.mk (Ideal.span {q_U}) g))) = _
        rw [← hb_lift]
        rfl
      have _ : Module.Finite K Q₁ := hQ₁_fin'
      exact algEquiv_spectralNorm_quot_of_algHom 𝔪_U 𝔪 φ_res hker_φ hsurj_φ
        (Ideal.Quotient.mk (Ideal.span {q_U}) g) (Ideal.Quotient.mk I₁ b_lift) hab
  choose qOf hqOf_pt hqOf_eval using hqOf_ex
  have hdet_sum := hdet_Q₁ (Ideal.Quotient.mk I₁ b_lift) hb_unit
  rw [hdet_sum]
  have hmult := hmult_id hV₁_aff n₁ hn₁_pos hn₁ qOf hqOf_pt
  have hnot_V₀ : ∀ 𝔪 : MaximalSpectrum Q₁,
      (qOf 𝔪).point ∉ L.obj.nonvanishingLocus t_L := by
    intro 𝔪 hmem
    have hpt := hqOf_pt 𝔪
    have hmem1 : (qOf 𝔪).point ∈ N_X.obj.nonvanishingLocus t₀_X := by rwa [← hloc₀]
    have hmem2 : (qOf 𝔪).point ∈ V₁_X ⊓ N_X.obj.nonvanishingLocus t₀_X := by
      refine ⟨?_, hmem1⟩
      rw [hpt]
      exact hV₁_aff.range_fromSpec.le ⟨_, rfl⟩
    rw [show V₁_X ⊓ N_X.obj.nonvanishingLocus t₀_X = X.basicOpen t₀_V₁ from by
      dsimp only [V₁_X, t₀_V₁]
      rw [InvertibleSheaf.basicOpen_sectionRatio, inf_comm]] at hmem2
    rw [hpt] at hmem2
    have hspec_mem : ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk I₁), Ideal.IsPrime.comap _⟩ ∈
        PrimeSpectrum.basicOpen t₀_V₁ := by
      rwa [← hV₁_aff.fromSpec_preimage_basicOpen t₀_V₁]
    exact hspec_mem (show Ideal.Quotient.mk I₁ t₀_V₁ ∈ 𝔪.asIdeal by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t₀_V₁))]
      exact 𝔪.asIdeal.zero_mem)
  have hqOf_eta : ∀ 𝔪 : MaximalSpectrum Q₁,
      ∃ η : topSpecialFiberPoints K 𝒳,
        reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳) \ (Z_bad : Set 𝒳) := by
    intro 𝔪
    have hred_not_t₀ :
        reductionCenter h𝒳 (qOf 𝔪) ∉ N.obj.nonvanishingLocus t₀ := fun hmem ↦
      hnot_V₀ 𝔪 <| by
        rw [hloc₀]
        have hl0 : N_X.obj.nonvanishingLocus t₀_X = j ⁻¹ᵁ N.obj.nonvanishingLocus t₀ :=
          (InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE j N ⊤ ⊤ le_top t₀).trans
            (top_inf_eq _)
        rw [hl0]
        exact mem_of_reductionCenter_mem h𝒳 hmem
    have hred_not_Zbad : reductionCenter h𝒳 (qOf 𝔪) ∉ (Z_bad : Set 𝒳) := fun hz ↦
      hred_not_t₀ (ht_Zbad _ hz).1
    have hzs := reductionCenter_over_eq_closedPoint h𝒳 (qOf 𝔪)
    obtain ⟨ξ, hξs, hξm, hz_cl⟩ := exists_maximal_specialFiber_specializes K 𝒳 hzs
    let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
    have hξ1 : Algebra.trdeg κ (𝒳.residueField ξ) = (1 : Cardinal) := by
      by_contra hne1
      obtain ⟨V, _, _, ιV, _, _, _, hgenV, hdimV⟩ :=
        exists_integral_specialFiber_component K 𝒳 hξs
      have hV_le : V.varietyDim κ ≤ 1 := by
        have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
          rw [hdimV]
          exact trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs
        rw [hdim] at h1
        exact Nat.cast_le.mp h1
      have hV0 : V.varietyDim κ = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV_le with h0 | h1
        · exact h0
        · exfalso; apply hne1; rw [← hdimV, h1, Nat.cast_one]
      have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
      have hcl_sub : closure ({ξ} : Set 𝒳) ⊆ Set.range ιV :=
        ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
      obtain ⟨v, hv⟩ := hcl_sub hz_cl
      have hzeq : reductionCenter h𝒳 (qOf 𝔪) = ξ := by
        rw [← hv, Subsingleton.elim v (genericPoint V), hgenV]
      exact hred_not_t₀ (hzeq ▸ (ht_ms ξ hξs hξm).1)
    exact ⟨⟨ξ, hξs, hξ1⟩, hz_cl, hred_not_Zbad⟩
  choose ηOf hηOf using hqOf_eta
  have hsum_eq :
      (∑ 𝔪 : MaximalSpectrum Q₁,
        (w 𝔪 * Module.finrank K (Q₁ ⧸ 𝔪.asIdeal) : ℝ) *
          (-Real.log (let _ := Ideal.Quotient.field 𝔪.asIdeal
            spectralNorm K (Q₁ ⧸ 𝔪.asIdeal)
              (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk I₁ b_lift))))) =
      ∑ η : topSpecialFiberPoints K 𝒳,
        (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
          (specialFiberComponentDeg K 𝒳 η.2.choose N : ℝ) * val η := by
    calc (∑ 𝔪 : MaximalSpectrum Q₁,
          (w 𝔪 * Module.finrank K (Q₁ ⧸ 𝔪.asIdeal) : ℝ) *
            (-Real.log (let _ := Ideal.Quotient.field 𝔪.asIdeal
              spectralNorm K (Q₁ ⧸ 𝔪.asIdeal)
                (Ideal.Quotient.mk 𝔪.asIdeal (Ideal.Quotient.mk I₁ b_lift)))))
        = ∑ 𝔪 : MaximalSpectrum Q₁,
            (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℝ) * val (ηOf 𝔪) := by
          refine Finset.sum_congr rfl fun 𝔪 _ ↦ ?_
          rw [← Nat.cast_mul (w 𝔪), hw_uniq 𝔪, hqOf_eval 𝔪,
            hg_eval (ηOf 𝔪) (qOf 𝔪) (hnot_V₀ 𝔪) (hηOf 𝔪)]
      _ = ∑ η : topSpecialFiberPoints K 𝒳,
            ∑ 𝔪 : MaximalSpectrum Q₁ with ηOf 𝔪 = η,
              (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℝ) * val (ηOf 𝔪) :=
          (Finset.sum_fiberwise Finset.univ ηOf _).symm
      _ = ∑ η : topSpecialFiberPoints K 𝒳,
            (((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℕ) : ℝ) *
              (specialFiberComponentDeg K 𝒳 η.2.choose N : ℝ) * val η := by
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          have hfilt : Finset.univ.filter (fun 𝔪 : MaximalSpectrum Q₁ ↦ ηOf 𝔪 = η) =
              Finset.univ.filter (fun 𝔪 : MaximalSpectrum Q₁ ↦
                reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳)) := by
            ext 𝔪
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro rfl; exact (hηOf 𝔪).1
            · intro hcl
              by_contra hne
              exact (hηOf 𝔪).2 (hZ_inter (ηOf 𝔪) η hne ⟨(hηOf 𝔪).1, hcl⟩)
          have hsum_c :
              (∑ 𝔪 ∈ Finset.univ.filter (fun 𝔪 : MaximalSpectrum Q₁ ↦ ηOf 𝔪 = η),
                (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℝ) * val (ηOf 𝔪)) =
              (∑ 𝔪 ∈ Finset.univ.filter (fun 𝔪 : MaximalSpectrum Q₁ ↦
                reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳)),
                  (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℝ)) * val η := by
            rw [← hfilt, Finset.sum_mul]
            refine Finset.sum_congr rfl fun 𝔪 h𝔪 ↦ ?_
            rw [(Finset.mem_filter.mp h𝔪).2]
          rw [hsum_c]
          have hmult' := hmult η
          have hcast :
              ((∑ 𝔪 ∈ Finset.univ.filter (fun 𝔪 : MaximalSpectrum Q₁ ↦
                  reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳)),
                  Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℤ) : ℝ) =
              ((((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
                specialFiberComponentDeg K 𝒳 η.2.choose N : ℤ) : ℝ) := by
            convert congrArg (Int.cast (R := ℝ)) hmult'
          push_cast at hcast
          rw [hcast]
  exact hsum_eq

end PairDeterminantEval

end PaperLib.AlgebraicGeometry.CurveLelongWeil
