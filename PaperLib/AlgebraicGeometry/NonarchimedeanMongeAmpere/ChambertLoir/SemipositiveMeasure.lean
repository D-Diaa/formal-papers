module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ModelIndependence
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive

/-!
# Chambert–Loir Measures for Rational Semipositive Model Metrics

Extends `algModelMeasure` from algebraic (`ℤ`-)model metrics to rational (`ℚ`-)semipositive model
metrics (`IsSemipositiveModelMetric`):

1. Monoidal coherence for `ContinuousMetric.tensorProduct` and `ContinuousMetric.pow`
   (`tensorComm`, `powTensorProductIso`, `IsSemipositiveModelMetric.tensorProduct`).
2. `semipositiveModelMeasure`: the canonical finite Borel measure attached to a `d`-tuple of
   `ℚ`-semipositive model metrics via `((∏ i, k_i : ℕ) : ℝ≥0)⁻¹ • algModelMeasure ...`, together
   with its independence of exponent choices.
3. Verification of Axioms 1–5 (including rational constant twists `q * log ‖a‖`), 7, and 8 on
   `semipositiveModelMeasure`.
-/

@[expose] public section

universe u

open CategoryTheory Filter MeasureTheory MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal TensorProduct

namespace AlgebraicGeometry

section SemipositiveModelMeasure

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private lemma norm_tensorAssoc {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₃ : InvertibleSheaf X}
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
      rw [ModelMetric.tensorObjIso_hom_tensorSection]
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
    change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj (L₂.tensorProduct L₃).obj
      (e₁' ⊗ₜ[Γ(X, W)] (show (Scheme.Modules.sectionsFunctor W).obj (L₂.tensorProduct L₃).obj from
        (ContinuousMetric.tensorObjIso L₂ L₃).inv.app W
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')))) = _
    rw [ContinuousMetric.tensorSection_eq_μ W e₂ e₃]
  change _ = (m₁.tensorProduct (m₂.tensorProduct m₃)).norm W
    ((ModelMetric.tensorAssoc L₁ L₂ L₃).hom.hom.app W _) p
  rw [hhom, ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection, mul_assoc]

/-- Braiding isomorphism `L₁ ⊗ L₂ ≅ L₂ ⊗ L₁` for invertible sheaves. -/
noncomputable def tensorComm {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    L₁.tensorProduct L₂ ≅ L₂.tensorProduct L₁ :=
  ModelMetric.invIsoMk (ContinuousMetric.tensorObjIso L₁ L₂ ≪≫
    β_ L₁.obj L₂.obj ≪≫ (ContinuousMetric.tensorObjIso L₂ L₁).symm)

omit [IsUltrametricDist K] in
private lemma tensorProduct_comm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    m₁.tensorProduct m₂ = (m₂.tensorProduct m₁).ofIso (tensorComm L₁ L₂).symm := by
  refine ModelMetric.norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, e₁, e₂, h₁, h₂⟩ := ModelMetric.exists_localFramePair L₁ L₂ p.point
  refine ⟨W, ContinuousMetric.tensorSection W e₁ e₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem h₁ h₂, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm]
  have hhom : (tensorComm L₁ L₂).hom.hom.app W (ContinuousMetric.tensorSection W e₁ e₂) =
      ContinuousMetric.tensorSection W e₂ e₁ := by
    change (ContinuousMetric.tensorObjIso L₂ L₁).inv.app W
      ((β_ L₁.obj L₂.obj).hom.app W
        ((ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
          (ContinuousMetric.tensorSection W e₁ e₂))) = _
    rw [ModelMetric.tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
    let e₁' : (Scheme.Modules.sectionsFunctor W).obj L₁.obj := e₁
    let e₂' : (Scheme.Modules.sectionsFunctor W).obj L₂.obj := e₂
    have hbr := ConcreteCategory.congr_hom
      (Functor.LaxBraided.braided (F := Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj)
      (e₁' ⊗ₜ[Γ(X, W)] e₂')
    have hbr' : ((β_ L₁.obj L₂.obj).hom.app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
          (e₁' ⊗ₜ[Γ(X, W)] e₂')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₁.obj
          (e₂' ⊗ₜ[Γ(X, W)] e₁') := by
      refine hbr.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₁.obj
        ((β_ ((Scheme.Modules.sectionsFunctor W).obj L₁.obj)
          ((Scheme.Modules.sectionsFunctor W).obj L₂.obj)).hom (e₁' ⊗ₜ[Γ(X, W)] e₂')) = _
      congr 1
    rw [hbr']
  change _ = (m₂.tensorProduct m₁).norm W ((tensorComm L₁ L₂).hom.hom.app W _) p
  rw [hhom, ContinuousMetric.tensorProduct_norm_tensorSection, mul_comm]

omit [IsUltrametricDist K] in
private lemma norm_tensorAssoc_symm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₃ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) (m₃ : ContinuousMetric K L₃) :
    m₁.tensorProduct (m₂.tensorProduct m₃) =
      ((m₁.tensorProduct m₂).tensorProduct m₃).ofIso (ModelMetric.tensorAssoc L₁ L₂ L₃) := by
  have h := congrArg (·.ofIso (ModelMetric.tensorAssoc L₁ L₂ L₃)) (norm_tensorAssoc m₁ m₂ m₃)
  rw [ContinuousMetric.ofIso_ofIso, Iso.symm_self_id, ContinuousMetric.ofIso_refl] at h
  exact h.symm

omit [IsUltrametricDist K] in
private lemma tensorCongrLeft_symm {X : Scheme.{u}} {L₁ L₁' L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₁') :
    (ModelMetric.tensorCongrLeft (L₂ := L₂) e).symm = ModelMetric.tensorCongrLeft e.symm := by
  ext; rfl

omit [IsUltrametricDist K] in
private lemma tensorCongrRight_symm {X : Scheme.{u}} {L₁ L₂ L₂' : InvertibleSheaf X}
    (e : L₂ ≅ L₂') :
    (ModelMetric.tensorCongrRight (L₁ := L₁) e).symm = ModelMetric.tensorCongrRight e.symm := by
  ext; rfl

omit [IsUltrametricDist K] in
private lemma iso_trans_symm {C : Type*} [Category C] {A B D : C}
    (e₁ : A ≅ B) (e₂ : B ≅ D) : (e₁ ≪≫ e₂).symm = e₂.symm ≪≫ e₁.symm := rfl

/-- Compatibility isomorphism `(L₁ ⊗ L₂)^n ≅ L₁^n ⊗ L₂^n` for invertible sheaves. -/
noncomputable def powTensorProductIso {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) :
    ∀ n : ℕ, (L₁.tensorProduct L₂).npow n ≅ (L₁.npow n).tensorProduct (L₂.npow n)
  | 0 => (ModelMetric.tensorTrivialLeft (InvertibleSheaf.trivial X)).symm
  | n + 1 =>
    ModelMetric.tensorCongrLeft (powTensorProductIso L₁ L₂ n) ≪≫
      ModelMetric.tensorAssoc (L₁.npow n) (L₂.npow n) (L₁.tensorProduct L₂) ≪≫
      ModelMetric.tensorCongrRight
        ((ModelMetric.tensorAssoc (L₂.npow n) L₁ L₂).symm ≪≫
          ModelMetric.tensorCongrLeft (tensorComm (L₂.npow n) L₁) ≪≫
          ModelMetric.tensorAssoc L₁ (L₂.npow n) L₂) ≪≫
      (ModelMetric.tensorAssoc (L₁.npow n) L₁ ((L₂.npow n).tensorProduct L₂)).symm

omit [IsUltrametricDist K] in
private lemma pow_tensorProduct_eq_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂)
    (n : ℕ) :
    (m₁.tensorProduct m₂).pow n =
      ((m₁.pow n).tensorProduct (m₂.pow n)).ofIso (powTensorProductIso L₁ L₂ n).symm := by
  induction n with
  | zero =>
    change ContinuousMetric.trivialMetric K X =
      ((ContinuousMetric.trivialMetric K X).tensorProduct
        (ContinuousMetric.trivialMetric K X)).ofIso
          (ModelMetric.tensorTrivialLeft (InvertibleSheaf.trivial X))
    rw [ModelMetric.tensorProduct_trivialLeft, ContinuousMetric.ofIso_ofIso,
      Iso.symm_self_id, ContinuousMetric.ofIso_refl]
  | succ n ih =>
    have hmid : (m₂.pow n).tensorProduct (m₁.tensorProduct m₂) =
        (m₁.tensorProduct ((m₂.pow n).tensorProduct m₂)).ofIso
          ((ModelMetric.tensorAssoc (L₂.npow n) L₁ L₂).symm ≪≫
            ModelMetric.tensorCongrLeft (tensorComm (L₂.npow n) L₁) ≪≫
            ModelMetric.tensorAssoc L₁ (L₂.npow n) L₂).symm := by
      rw [norm_tensorAssoc_symm, tensorProduct_comm (m₂.pow n) m₁,
        ModelMetric.tensorProduct_ofIso_left, norm_tensorAssoc,
        ContinuousMetric.ofIso_ofIso, ContinuousMetric.ofIso_ofIso]
      simp only [iso_trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, tensorCongrLeft_symm]
    change ((m₁.tensorProduct m₂).pow n).tensorProduct (m₁.tensorProduct m₂) =
      (((m₁.pow n).tensorProduct m₁).tensorProduct ((m₂.pow n).tensorProduct m₂)).ofIso
        (powTensorProductIso L₁ L₂ (n + 1)).symm
    rw [ih, ModelMetric.tensorProduct_ofIso_left, norm_tensorAssoc, ContinuousMetric.ofIso_ofIso,
      hmid, ModelMetric.tensorProduct_ofIso_right, ContinuousMetric.ofIso_ofIso,
      norm_tensorAssoc_symm, ContinuousMetric.ofIso_ofIso]
    let rhsIso :
        ((L₁.npow n).tensorProduct L₁).tensorProduct ((L₂.npow n).tensorProduct L₂) ≅
          ((L₁.tensorProduct L₂).npow n).tensorProduct (L₁.tensorProduct L₂) :=
      (powTensorProductIso L₁ L₂ (n + 1)).symm
    refine congrArg (fun e :
        ((L₁.npow n).tensorProduct L₁).tensorProduct ((L₂.npow n).tensorProduct L₂) ≅
          ((L₁.tensorProduct L₂).npow n).tensorProduct (L₁.tensorProduct L₂) ↦
      ContinuousMetric.ofIso e
        (((m₁.pow n).tensorProduct m₁).tensorProduct ((m₂.pow n).tensorProduct m₂))) ?_
    change _ = rhsIso
    apply Iso.ext
    dsimp only [rhsIso, powTensorProductIso]
    rfl

omit [IsUltrametricDist K] in
private noncomputable def powCongrIso' {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) : ∀ n : ℕ, L₁.npow n ≅ L₂.npow n
  | 0 => Iso.refl _
  | n + 1 => ModelMetric.tensorCongrRight e ≪≫ ModelMetric.tensorCongrLeft (powCongrIso' e n)

omit [IsUltrametricDist K] in
private lemma pow_ofIso' {X : Scheme.{u}} [X.Over (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) (m : ContinuousMetric K L₁) (n : ℕ) :
    (m.ofIso e).pow n = (m.pow n).ofIso (powCongrIso' e n) := by
  induction n with
  | zero =>
    change ContinuousMetric.trivialMetric K X =
      (ContinuousMetric.trivialMetric K X).ofIso (Iso.refl _)
    exact (ContinuousMetric.ofIso_refl _).symm
  | succ n ih =>
    change ((m.ofIso e).pow n).tensorProduct (m.ofIso e) = _
    rw [ih, ModelMetric.tensorProduct_ofIso_left, ModelMetric.tensorProduct_ofIso_right,
      ContinuousMetric.ofIso_ofIso]
    rfl

/-- Tensor product of two `ℚ`-semipositive model metrics is a `ℚ`-semipositive model metric. -/
theorem IsSemipositiveModelMetric.tensorProduct {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsSemipositiveModelMetric K m₁) (hm₂ : IsSemipositiveModelMetric K m₂) :
    IsSemipositiveModelMetric K (m₁.tensorProduct m₂) := by
  obtain ⟨k₁, hk₁, halg₁⟩ := (isSemipositiveModelMetric_iff K m₁).mp hm₁
  obtain ⟨k₂, hk₂, halg₂⟩ := (isSemipositiveModelMetric_iff K m₂).mp hm₂
  refine (isSemipositiveModelMetric_iff K (m₁.tensorProduct m₂)).mpr
    ⟨k₁ * k₂, Nat.mul_pos hk₁ hk₂, ?_⟩
  have hm₁' : IsAlgebraicSemipositiveModelMetric K (m₁.pow (k₁ * k₂)) := by
    rw [← ModelMetric.pow_mul_eq_ofIso m₁ k₁ k₂]
    exact (halg₁.pow k₂).ofIso _
  have hm₂' : IsAlgebraicSemipositiveModelMetric K (m₂.pow (k₁ * k₂)) := by
    rw [mul_comm, ← ModelMetric.pow_mul_eq_ofIso m₂ k₂ k₁]
    exact (halg₂.pow k₁).ofIso _
  rw [pow_tensorProduct_eq_ofIso m₁ m₂ (k₁ * k₂)]
  exact (hm₁'.tensorProduct hm₂').ofIso _

omit [IsUltrametricDist K] in
private lemma cast_metric_heq_sm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (h : L₁ = L₂) (m : ContinuousMetric K L₁) :
    HEq (h ▸ m : ContinuousMetric K L₂) m := by
  subst h; rfl

omit [IsUltrametricDist K] in
private lemma updateMetric_apply_heq_sm {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {Ls : Fin n → InvertibleSheaf X} (ms : ∀ k, ContinuousMetric K (Ls k)) (i : Fin n)
    {L' : InvertibleSheaf X} (m' : ContinuousMetric K L') (k : Fin n) :
    (k = i → HEq (updateMetric ms i m' k) m') ∧
      (k ≠ i → HEq (updateMetric ms i m' k) (ms k)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have hdef : updateMetric ms k m' k =
        (by rw [Function.update_self]; exact m') := dite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim
    rw [hdef]; exact cast_heq _ _
  · have hdef : updateMetric ms i m' k =
        (by rw [Function.update_of_ne h]; exact ms k) := by
      change (if h' : k = i then _ else _) = _
      simp only [h, ↓reduceDIte]
    rw [hdef]; exact cast_heq _ _

omit [IsUltrametricDist K] in
private lemma pred_of_heq_metric_sm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {P : ∀ {L : InvertibleSheaf X}, ContinuousMetric K L → Prop}
    {L₁ L₂ : InvertibleSheaf X} {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hL : L₁ = L₂) (hm : HEq m₁ m₂) (hP : P m₂) : P m₁ := by
  subst hL; rw [eq_of_heq hm]; exact hP

omit [IsUltrametricDist K] in
private lemma finiteMeasure_smul_cancel_of_pos {α : Type*} [MeasurableSpace α]
    {c : ℕ} (hc : 0 < c) {ν₁ ν₂ : FiniteMeasure α}
    (h : ((c : ℝ≥0) • ν₁) = (c : ℝ≥0) • ν₂) : ν₁ = ν₂ := by
  have hc0 : (c : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  calc ν₁ = (c : ℝ≥0)⁻¹ • ((c : ℝ≥0) • ν₁) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = (c : ℝ≥0)⁻¹ • ((c : ℝ≥0) • ν₂) := by rw [h]
    _ = ν₂ := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]

private lemma algModelMeasure_congr_metric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    {Ls : Fin (X.varietyDim K) → InvertibleSheaf X}
    {ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i)} (hm : ms₁ = ms₂)
    (hms₁ : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₁ i))
    (hms₂ : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₂ i)) :
    algModelMeasure K Ls ms₁ hms₁ = algModelMeasure K Ls ms₂ hms₂ := by
  subst hm; rfl

variable (K)

/-- Canonical Chambert–Loir measure attached to a `d`-tuple of `ℚ`-semipositive model metrics
`ms : ∀ i, ContinuousMetric K (Ls i)` on an integral proper `K`-variety `X`. -/
noncomputable def semipositiveModelMeasure {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i)) :
    FiniteMeasure (X.BerkovichAnalytification K) :=
  let h := fun i ↦ (isSemipositiveModelMetric_iff K (ms i)).mp (hms i)
  let ks : Fin (X.varietyDim K) → ℕ := fun i ↦ (h i).choose
  let hks_alg : ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms i).pow (ks i)) :=
    fun i ↦ (h i).choose_spec.2
  (((∏ i : Fin (X.varietyDim K), ks i : ℕ) : ℝ≥0)⁻¹) •
    algModelMeasure K (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) hks_alg

/-- Characterization of `semipositiveModelMeasure`: for any positive exponent tuple `ks` such
that `(ms i).pow (ks i)` is algebraic semipositive, `semipositiveModelMeasure` equals
`((∏ i, ks i : ℕ) : ℝ≥0)⁻¹ • algModelMeasure K ...`. -/
theorem semipositiveModelMeasure_eq_inv_smul_algModelMeasure {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i))
    (ks : Fin (X.varietyDim K) → ℕ) (hks_pos : ∀ i, 0 < ks i)
    (hks_alg : ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms i).pow (ks i))) :
    semipositiveModelMeasure K Ls ms hms =
      (((∏ i : Fin (X.varietyDim K), ks i : ℕ) : ℝ≥0)⁻¹) •
        algModelMeasure K (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) hks_alg := by
  let h := fun i ↦ (isSemipositiveModelMetric_iff K (ms i)).mp (hms i)
  let ks₀ : Fin (X.varietyDim K) → ℕ := fun i ↦ (h i).choose
  have hks₀_pos : ∀ i, 0 < ks₀ i := fun i ↦ (h i).choose_spec.1
  have hks₀_alg : ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms i).pow (ks₀ i)) :=
    fun i ↦ (h i).choose_spec.2
  let P₀ : ℕ := ∏ i : Fin (X.varietyDim K), ks₀ i
  let P : ℕ := ∏ i : Fin (X.varietyDim K), ks i
  have hP₀ : 0 < P₀ := Finset.prod_pos fun i _ ↦ hks₀_pos i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hks_pos i
  have halg_pow₁ : ∀ i, IsAlgebraicSemipositiveModelMetric K (((ms i).pow (ks₀ i)).pow (ks i)) :=
    fun i ↦ (hks₀_alg i).pow (ks i)
  have halg_pow₂ : ∀ i, IsAlgebraicSemipositiveModelMetric K (((ms i).pow (ks i)).pow (ks₀ i)) :=
    fun i ↦ (hks_alg i).pow (ks₀ i)
  have hscale₁ := algModelMeasure_npow_all (fun i ↦ (Ls i).npow (ks₀ i))
    (fun i ↦ (ms i).pow (ks₀ i)) hks₀_alg ks
  have hscale₂ := algModelMeasure_npow_all (fun i ↦ (Ls i).npow (ks i))
    (fun i ↦ (ms i).pow (ks i)) hks_alg ks₀
  let iso : ∀ i, ((Ls i).npow (ks₀ i)).npow (ks i) ≅ ((Ls i).npow (ks i)).npow (ks₀ i) :=
    fun i ↦ ModelMetric.powMulIso (Ls i) (ks₀ i) (ks i) ≪≫
      eqToIso (congrArg (Ls i).npow (Nat.mul_comm (ks₀ i) (ks i))) ≪≫
      (ModelMetric.powMulIso (Ls i) (ks i) (ks₀ i)).symm
  have hm_iso : (fun i ↦ (((ms i).pow (ks₀ i)).pow (ks i)).ofIso (iso i)) =
      fun i ↦ ((ms i).pow (ks i)).pow (ks₀ i) := by
    funext i
    dsimp only [iso]
    rw [← ContinuousMetric.ofIso_ofIso, ← ContinuousMetric.ofIso_ofIso,
      ModelMetric.pow_mul_eq_ofIso (ms i) (ks₀ i) (ks i),
      ModelMetric.ofIso_eqToIso_pow (ms i) (Nat.mul_comm (ks₀ i) (ks i)),
      ← ModelMetric.pow_mul_eq_ofIso (ms i) (ks i) (ks₀ i),
      ContinuousMetric.ofIso_ofIso, Iso.self_symm_id, ContinuousMetric.ofIso_refl]
  have hcongr := algModelMeasure_congr_iso
    (fun i ↦ ((Ls i).npow (ks₀ i)).npow (ks i))
    (fun i ↦ ((Ls i).npow (ks i)).npow (ks₀ i))
    iso (fun i ↦ ((ms i).pow (ks₀ i)).pow (ks i)) halg_pow₁
  have hcongr' : algModelMeasure K (fun i ↦ ((Ls i).npow (ks i)).npow (ks₀ i))
      (fun i ↦ ((ms i).pow (ks i)).pow (ks₀ i)) halg_pow₂ =
      algModelMeasure K (fun i ↦ ((Ls i).npow (ks₀ i)).npow (ks i))
        (fun i ↦ ((ms i).pow (ks₀ i)).pow (ks i)) halg_pow₁ :=
    (algModelMeasure_congr_metric hm_iso.symm halg_pow₂ _).trans hcongr
  have hprod_eq : (P : ℝ≥0) • algModelMeasure K (fun i ↦ (Ls i).npow (ks₀ i))
      (fun i ↦ (ms i).pow (ks₀ i)) hks₀_alg =
      (P₀ : ℝ≥0) • algModelMeasure K (fun i ↦ (Ls i).npow (ks i))
        (fun i ↦ (ms i).pow (ks i)) hks_alg := by
    rw [← hscale₁, ← hscale₂, hcongr']
  change ((P₀ : ℝ≥0)⁻¹) • algModelMeasure K (fun i ↦ (Ls i).npow (ks₀ i))
      (fun i ↦ (ms i).pow (ks₀ i)) hks₀_alg =
    ((P : ℝ≥0)⁻¹) • algModelMeasure K (fun i ↦ (Ls i).npow (ks i))
      (fun i ↦ (ms i).pow (ks i)) hks_alg
  refine finiteMeasure_smul_cancel_of_pos (Nat.mul_pos hP₀ hP) ?_
  have hL_cancel : ((P₀ * P : ℕ) : ℝ≥0) • ((P₀ : ℝ≥0)⁻¹ • algModelMeasure K
      (fun i ↦ (Ls i).npow (ks₀ i)) (fun i ↦ (ms i).pow (ks₀ i)) hks₀_alg) =
      (P : ℝ≥0) • algModelMeasure K (fun i ↦ (Ls i).npow (ks₀ i))
        (fun i ↦ (ms i).pow (ks₀ i)) hks₀_alg := by
    rw [Nat.cast_mul, mul_comm (P₀ : ℝ≥0) (P : ℝ≥0), smul_smul, mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hP₀.ne'), mul_one]
  have hR_cancel : ((P₀ * P : ℕ) : ℝ≥0) • ((P : ℝ≥0)⁻¹ • algModelMeasure K
      (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) hks_alg) =
      (P₀ : ℝ≥0) • algModelMeasure K (fun i ↦ (Ls i).npow (ks i))
        (fun i ↦ (ms i).pow (ks i)) hks_alg := by
    rw [Nat.cast_mul, smul_smul, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hP.ne'),
      mul_one]
  exact hL_cancel.trans (hprod_eq.trans hR_cancel.symm)

/-- On algebraic semipositive model metrics, `semipositiveModelMeasure` coincides with
`algModelMeasure`. -/
@[simp]
theorem semipositiveModelMeasure_eq_algModelMeasure {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    semipositiveModelMeasure K Ls ms (fun i ↦ (hms i).isSemipositiveModelMetric) =
      algModelMeasure K Ls ms hms := by
  have h1 : ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms i).pow 1) := fun i ↦ by
    rw [ModelMetric.pow_one_eq_ofIso]; exact (hms i).ofIso _
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms
      (fun i ↦ (hms i).isSemipositiveModelMetric) (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) h1]
  simp only [Finset.prod_const_one, Nat.cast_one, inv_one, one_smul]
  let e : ∀ i, Ls i ≅ (Ls i).npow 1 := fun i ↦ (ModelMetric.tensorTrivialLeft (Ls i)).symm
  have hm_eq : (fun i ↦ (ms i).pow 1) = fun i ↦ (ms i).ofIso (e i) :=
    funext fun i ↦ ModelMetric.pow_one_eq_ofIso (ms i)
  have hcongr := algModelMeasure_congr_iso Ls (fun i ↦ (Ls i).npow 1) e ms hms
  exact (algModelMeasure_congr_metric hm_eq h1 _).trans hcongr

variable {K}

private lemma exists_pow_algebraic_tuple {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n : ℕ} {Ls : Fin n → InvertibleSheaf X}
    (ms : ∀ i, ContinuousMetric K (Ls i)) (hms : ∀ i, IsSemipositiveModelMetric K (ms i)) :
    ∃ ks : Fin n → ℕ, (∀ i, 0 < ks i) ∧
      ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms i).pow (ks i)) := by
  have h := fun i ↦ (isSemipositiveModelMetric_iff K (ms i)).mp (hms i)
  exact ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec.1, fun i ↦ (h i).choose_spec.2⟩

/-- Permutation invariance of `semipositiveModelMeasure`. -/
theorem semipositiveModelMeasure_perm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (σ : Equiv.Perm (Fin (X.varietyDim K)))
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i)) :
    semipositiveModelMeasure K (Ls ∘ σ) (fun i ↦ ms (σ i)) (fun i ↦ hms (σ i)) =
      semipositiveModelMeasure K Ls ms hms := by
  obtain ⟨ks, hks_pos, hks_alg⟩ := exists_pow_algebraic_tuple ms hms
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K (Ls ∘ σ) (fun i ↦ ms (σ i))
        (fun i ↦ hms (σ i)) (ks ∘ σ) (fun i ↦ hks_pos (σ i)) (fun i ↦ hks_alg (σ i)),
      semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms hms ks hks_pos hks_alg,
      Fintype.prod_equiv σ (fun i ↦ (ks ∘ σ) i) ks (fun _ ↦ rfl)]
  congr 1
  exact algModelMeasure_perm σ (fun i ↦ (Ls i).npow (ks i))
    (fun i ↦ (ms i).pow (ks i)) hks_alg

/-- Isomorphism invariance of `semipositiveModelMeasure`. -/
theorem semipositiveModelMeasure_congr_iso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls Ls' : Fin (X.varietyDim K) → InvertibleSheaf X)
    (e : ∀ i, Ls i ≅ Ls' i)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i)) :
    semipositiveModelMeasure K Ls' (fun i ↦ (ms i).ofIso (e i)) (fun i ↦ (hms i).ofIso (e i)) =
      semipositiveModelMeasure K Ls ms hms := by
  obtain ⟨ks, hks_pos, hks_alg⟩ := exists_pow_algebraic_tuple ms hms
  have hks_alg' : ∀ i, IsAlgebraicSemipositiveModelMetric K (((ms i).ofIso (e i)).pow (ks i)) :=
    fun i ↦ by rw [pow_ofIso']; exact (hks_alg i).ofIso _
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls' (fun i ↦ (ms i).ofIso (e i))
        (fun i ↦ (hms i).ofIso (e i)) ks hks_pos hks_alg',
      semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms hms ks hks_pos hks_alg]
  congr 1
  have hm_eq : (fun i ↦ ((ms i).ofIso (e i)).pow (ks i)) =
      fun i ↦ ((ms i).pow (ks i)).ofIso (powCongrIso' (e i) (ks i)) :=
    funext fun i ↦ pow_ofIso' (e i) (ms i) (ks i)
  have hcongr := algModelMeasure_congr_iso (fun i ↦ (Ls i).npow (ks i))
    (fun i ↦ (Ls' i).npow (ks i)) (fun i ↦ powCongrIso' (e i) (ks i))
    (fun i ↦ (ms i).pow (ks i)) hks_alg
  exact (algModelMeasure_congr_metric hm_eq hks_alg' _).trans hcongr

/-- Tensor-product coordinate additivity for `semipositiveModelMeasure`. -/
theorem semipositiveModelMeasure_update_tensorProduct {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i))
    (i : Fin (X.varietyDim K)) {L' L'' : InvertibleSheaf X}
    (m' : ContinuousMetric K L') (m'' : ContinuousMetric K L'')
    (hm' : IsSemipositiveModelMetric K m') (hm'' : IsSemipositiveModelMetric K m'') :
    semipositiveModelMeasure K (Function.update Ls i (L'.tensorProduct L''))
        (updateMetric ms i (m'.tensorProduct m''))
        (fun k ↦ by
          by_cases hk : k = i
          · exact pred_of_heq_metric_sm
              (hk.symm ▸ Function.update_self i (L'.tensorProduct L'') Ls)
              ((updateMetric_apply_heq_sm ms i _ k).1 hk) (hm'.tensorProduct hm'')
          · exact pred_of_heq_metric_sm (Function.update_of_ne hk (L'.tensorProduct L'') Ls)
              ((updateMetric_apply_heq_sm ms i _ k).2 hk) (hms k)) =
      semipositiveModelMeasure K (Function.update Ls i L') (updateMetric ms i m')
        (fun k ↦ by
          by_cases hk : k = i
          · exact pred_of_heq_metric_sm (hk.symm ▸ Function.update_self i L' Ls)
              ((updateMetric_apply_heq_sm ms i m' k).1 hk) hm'
          · exact pred_of_heq_metric_sm (Function.update_of_ne hk L' Ls)
              ((updateMetric_apply_heq_sm ms i m' k).2 hk) (hms k)) +
      semipositiveModelMeasure K (Function.update Ls i L'') (updateMetric ms i m'')
        (fun k ↦ by
          by_cases hk : k = i
          · exact pred_of_heq_metric_sm (hk.symm ▸ Function.update_self i L'' Ls)
              ((updateMetric_apply_heq_sm ms i m'' k).1 hk) hm''
          · exact pred_of_heq_metric_sm (Function.update_of_ne hk L'' Ls)
              ((updateMetric_apply_heq_sm ms i m'' k).2 hk) (hms k)) := by
  have hs := fun r ↦ (isSemipositiveModelMetric_iff K (ms r)).mp (hms r)
  let ks₀ : Fin (X.varietyDim K) → ℕ := fun r ↦ (hs r).choose
  have hks₀_pos : ∀ r, 0 < ks₀ r := fun r ↦ (hs r).choose_spec.1
  have hks₀_alg : ∀ r, IsAlgebraicSemipositiveModelMetric K ((ms r).pow (ks₀ r)) :=
    fun r ↦ (hs r).choose_spec.2
  obtain ⟨k', hk', halg'⟩ := (isSemipositiveModelMetric_iff K m').mp hm'
  obtain ⟨k'', hk'', halg''⟩ := (isSemipositiveModelMetric_iff K m'').mp hm''
  let k : ℕ := k' * k''
  have hk_pos : 0 < k := Nat.mul_pos hk' hk''
  have halg_m' : IsAlgebraicSemipositiveModelMetric K (m'.pow k) := by
    rw [← ModelMetric.pow_mul_eq_ofIso m' k' k'']; exact (halg'.pow k'').ofIso _
  have halg_m'' : IsAlgebraicSemipositiveModelMetric K (m''.pow k) := by
    dsimp only [k]
    rw [mul_comm, ← ModelMetric.pow_mul_eq_ofIso m'' k'' k']
    exact (halg''.pow k').ofIso _
  have halg_mtp : IsAlgebraicSemipositiveModelMetric K ((m'.tensorProduct m'').pow k) := by
    rw [pow_tensorProduct_eq_ofIso m' m'' k]
    exact (halg_m'.tensorProduct halg_m'').ofIso _
  let ks : Fin (X.varietyDim K) → ℕ := Function.update ks₀ i k
  have hks_pos : ∀ r, 0 < ks r := fun r ↦ by
    by_cases hr : r = i
    · subst hr; simp only [ks, Function.update_self]; exact hk_pos
    · simp only [ks, Function.update_of_ne hr]; exact hks₀_pos r
  let Ms : Fin (X.varietyDim K) → InvertibleSheaf X :=
    Function.update (fun r ↦ (Ls r).npow (ks₀ r)) i (L'.npow k)
  let ns : ∀ r, ContinuousMetric K (Ms r) :=
    updateMetric (fun r ↦ (ms r).pow (ks₀ r)) i (m'.pow k)
  have hns : ∀ r, IsAlgebraicSemipositiveModelMetric K (ns r) := fun r ↦ by
    by_cases hr : r = i
    · refine pred_of_heq_metric_sm ?_
        ((updateMetric_apply_heq_sm (fun r ↦ (ms r).pow (ks₀ r)) i (m'.pow k) r).1 hr) halg_m'
      rw [hr]; exact Function.update_self i (L'.npow k) (fun r ↦ (Ls r).npow (ks₀ r))
    · refine pred_of_heq_metric_sm ?_
        ((updateMetric_apply_heq_sm (fun r ↦ (ms r).pow (ks₀ r)) i (m'.pow k) r).2 hr)
        (hks₀_alg r)
      exact Function.update_of_ne hr (L'.npow k) (fun r ↦ (Ls r).npow (ks₀ r))
  have hM_tp : (fun r ↦ (Function.update Ls i (L'.tensorProduct L'') r).npow (ks r)) =
      Function.update Ms i ((L'.tensorProduct L'').npow k) := by
    funext r
    by_cases hr : r = i
    · subst hr; simp only [Function.update_self, ks]
    · simp only [Function.update_of_ne hr, Ms, ks]
  have hM_l : (fun r ↦ (Function.update Ls i L' r).npow (ks r)) =
      Function.update Ms i (L'.npow k) := by
    funext r
    by_cases hr : r = i
    · subst hr; simp only [Function.update_self, ks]
    · simp only [Function.update_of_ne hr, Ms, ks]
  have hM_r : (fun r ↦ (Function.update Ls i L'' r).npow (ks r)) =
      Function.update Ms i (L''.npow k) := by
    funext r
    by_cases hr : r = i
    · subst hr; simp only [Function.update_self, ks]
    · simp only [Function.update_of_ne hr, Ms, ks]
  have hm_pow_heq : ∀ {A B : InvertibleSheaf X} (hAB : A = B)
      {mA : ContinuousMetric K A} {mB : ContinuousMetric K B}, HEq mA mB →
      HEq (mA.pow k) (mB.pow k) := by
    rintro A _ rfl mA mB hm; cases eq_of_heq hm; rfl
  have hm_pow_heq' : ∀ {A B : InvertibleSheaf X} (hAB : A = B) {a b : ℕ} (hab : a = b)
      {mA : ContinuousMetric K A} {mB : ContinuousMetric K B}, HEq mA mB →
      HEq (mA.pow a) (mB.pow b) := by
    rintro A _ rfl a _ rfl mA mB hm; cases eq_of_heq hm; rfl
  have hn_tp : ∀ r, IsAlgebraicSemipositiveModelMetric K
      ((updateMetric ms i (m'.tensorProduct m'') r).pow (ks r)) := fun r ↦ by
    by_cases hr : r = i
    · exact pred_of_heq_metric_sm
        (congrArg₂ InvertibleSheaf.npow (hr.symm ▸ Function.update_self i _ Ls)
          (hr.symm ▸ Function.update_self i k ks₀))
        (hm_pow_heq' (hr.symm ▸ Function.update_self i _ Ls)
          (hr.symm ▸ Function.update_self i k ks₀)
          ((updateMetric_apply_heq_sm ms i (m'.tensorProduct m'') r).1 hr)) halg_mtp
    · exact pred_of_heq_metric_sm
        (congrArg₂ InvertibleSheaf.npow (Function.update_of_ne hr _ Ls)
          (Function.update_of_ne hr k ks₀))
        (hm_pow_heq' (Function.update_of_ne hr _ Ls) (Function.update_of_ne hr k ks₀)
          ((updateMetric_apply_heq_sm ms i (m'.tensorProduct m'') r).2 hr)) (hks₀_alg r)
  have hn_l : ∀ r, IsAlgebraicSemipositiveModelMetric K
      ((updateMetric ms i m' r).pow (ks r)) := fun r ↦ by
    by_cases hr : r = i
    · exact pred_of_heq_metric_sm
        (congrArg₂ InvertibleSheaf.npow (hr.symm ▸ Function.update_self i _ Ls)
          (hr.symm ▸ Function.update_self i k ks₀))
        (hm_pow_heq' (hr.symm ▸ Function.update_self i _ Ls)
          (hr.symm ▸ Function.update_self i k ks₀)
          ((updateMetric_apply_heq_sm ms i m' r).1 hr)) halg_m'
    · exact pred_of_heq_metric_sm
        (congrArg₂ InvertibleSheaf.npow (Function.update_of_ne hr _ Ls)
          (Function.update_of_ne hr k ks₀))
        (hm_pow_heq' (Function.update_of_ne hr _ Ls) (Function.update_of_ne hr k ks₀)
          ((updateMetric_apply_heq_sm ms i m' r).2 hr)) (hks₀_alg r)
  have hn_r : ∀ r, IsAlgebraicSemipositiveModelMetric K
      ((updateMetric ms i m'' r).pow (ks r)) := fun r ↦ by
    by_cases hr : r = i
    · exact pred_of_heq_metric_sm
        (congrArg₂ InvertibleSheaf.npow (hr.symm ▸ Function.update_self i _ Ls)
          (hr.symm ▸ Function.update_self i k ks₀))
        (hm_pow_heq' (hr.symm ▸ Function.update_self i _ Ls)
          (hr.symm ▸ Function.update_self i k ks₀)
          ((updateMetric_apply_heq_sm ms i m'' r).1 hr)) halg_m''
    · exact pred_of_heq_metric_sm
        (congrArg₂ InvertibleSheaf.npow (Function.update_of_ne hr _ Ls)
          (Function.update_of_ne hr k ks₀))
        (hm_pow_heq' (Function.update_of_ne hr _ Ls) (Function.update_of_ne hr k ks₀)
          ((updateMetric_apply_heq_sm ms i m'' r).2 hr)) (hks₀_alg r)
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K _ _ _ ks hks_pos hn_tp,
      semipositiveModelMeasure_eq_inv_smul_algModelMeasure K _ _ _ ks hks_pos hn_l,
      semipositiveModelMeasure_eq_inv_smul_algModelMeasure K _ _ _ ks hks_pos hn_r,
      ← smul_add]
  congr 1
  have halg_add := algModelMeasure_update_tensorProduct Ms ns hns i (m'.pow k) (m''.pow k)
    halg_m' halg_m'' (halg_m'.tensorProduct halg_m'')
  have hcongr_eq : ∀ {Ls₁ Ls₂ : Fin (X.varietyDim K) → InvertibleSheaf X} (hL : Ls₁ = Ls₂)
      {ms₁ : ∀ r, ContinuousMetric K (Ls₁ r)} {ms₂ : ∀ r, ContinuousMetric K (Ls₂ r)}
      (hm : HEq ms₁ ms₂) (hms₁ : ∀ r, IsAlgebraicSemipositiveModelMetric K (ms₁ r))
      (hms₂ : ∀ r, IsAlgebraicSemipositiveModelMetric K (ms₂ r)),
      algModelMeasure K Ls₁ ms₁ hms₁ = algModelMeasure K Ls₂ ms₂ hms₂ := by
    rintro Ls₁ _ rfl ms₁ ms₂ hm hms₁ hms₂; cases eq_of_heq hm; rfl
  have hns_upd : ∀ {L0 : InvertibleSheaf X} {m0 : ContinuousMetric K L0},
      IsAlgebraicSemipositiveModelMetric K m0 →
      ∀ r, IsAlgebraicSemipositiveModelMetric K (updateMetric ns i m0 r) :=
    fun {L0 m0} hm0 r ↦ by
      by_cases hr : r = i
      · refine pred_of_heq_metric_sm ?_
          ((updateMetric_apply_heq_sm ns i m0 r).1 hr) hm0
        rw [hr]; exact Function.update_self i L0 Ms
      · refine pred_of_heq_metric_sm ?_
          ((updateMetric_apply_heq_sm ns i m0 r).2 hr) (hns r)
        exact Function.update_of_ne hr L0 Ms
  have hL_l : algModelMeasure K (fun r ↦ (Function.update Ls i L' r).npow (ks r))
      (fun r ↦ (updateMetric ms i m' r).pow (ks r)) hn_l =
      algModelMeasure K (Function.update Ms i (L'.npow k))
        (updateMetric ns i (m'.pow k)) (hns_upd halg_m') := by
    refine hcongr_eq hM_l (Function.hfunext rfl fun r₁ r₂ hr ↦ ?_) _ _
    cases hr
    by_cases hr' : r₁ = i
    · have hL1 : Function.update Ls i L' r₁ = L' :=
        by rw [hr', Function.update_self]
      have hk1 : ks r₁ = k := by dsimp only [ks]; rw [hr', Function.update_self]
      have h1 := hm_pow_heq' hL1 hk1 ((updateMetric_apply_heq_sm ms i m' r₁).1 hr')
      have h2 := (updateMetric_apply_heq_sm ns i (m'.pow k) r₁).1 hr'
      exact h1.trans h2.symm
    · have hk1 : ks r₁ = ks₀ r₁ := by dsimp only [ks]; exact Function.update_of_ne hr' k ks₀
      have h1 := hm_pow_heq' (Function.update_of_ne hr' L' Ls) hk1
        ((updateMetric_apply_heq_sm ms i m' r₁).2 hr')
      have h2 := (updateMetric_apply_heq_sm ns i (m'.pow k) r₁).2 hr'
      have h3 := (updateMetric_apply_heq_sm (fun r ↦ (ms r).pow (ks₀ r)) i (m'.pow k) r₁).2 hr'
      exact h1.trans (h3.symm.trans h2.symm)
  have hL_r : algModelMeasure K (fun r ↦ (Function.update Ls i L'' r).npow (ks r))
      (fun r ↦ (updateMetric ms i m'' r).pow (ks r)) hn_r =
      algModelMeasure K (Function.update Ms i (L''.npow k))
        (updateMetric ns i (m''.pow k)) (hns_upd halg_m'') := by
    refine hcongr_eq hM_r (Function.hfunext rfl fun r₁ r₂ hr ↦ ?_) _ _
    cases hr
    by_cases hr' : r₁ = i
    · have hL1 : Function.update Ls i L'' r₁ = L'' :=
        by rw [hr', Function.update_self]
      have hk1 : ks r₁ = k := by dsimp only [ks]; rw [hr', Function.update_self]
      have h1 := hm_pow_heq' hL1 hk1 ((updateMetric_apply_heq_sm ms i m'' r₁).1 hr')
      have h2 := (updateMetric_apply_heq_sm ns i (m''.pow k) r₁).1 hr'
      exact h1.trans h2.symm
    · have hk1 : ks r₁ = ks₀ r₁ := by dsimp only [ks]; exact Function.update_of_ne hr' k ks₀
      have h1 := hm_pow_heq' (Function.update_of_ne hr' L'' Ls) hk1
        ((updateMetric_apply_heq_sm ms i m'' r₁).2 hr')
      have h2 := (updateMetric_apply_heq_sm ns i (m''.pow k) r₁).2 hr'
      have h3 := (updateMetric_apply_heq_sm (fun r ↦ (ms r).pow (ks₀ r)) i (m'.pow k) r₁).2 hr'
      exact h1.trans (h3.symm.trans h2.symm)
  let e_tp : ∀ r, (Function.update Ls i (L'.tensorProduct L'') r).npow (ks r) ≅
      Function.update Ms i ((L'.npow k).tensorProduct (L''.npow k)) r := fun r ↦
    if hr : r = i then
      eqToIso (by dsimp only [ks]; rw [hr, Function.update_self, Function.update_self]) ≪≫
        powTensorProductIso L' L'' k ≪≫
        eqToIso (by rw [hr, Function.update_self])
    else
      eqToIso (by simp only [ks, Ms, Function.update_of_ne hr])
  have htp_iso := algModelMeasure_congr_iso
    (fun r ↦ (Function.update Ls i (L'.tensorProduct L'') r).npow (ks r))
    (Function.update Ms i ((L'.npow k).tensorProduct (L''.npow k)))
    e_tp (fun r ↦ (updateMetric ms i (m'.tensorProduct m'') r).pow (ks r)) hn_tp
  have htp_eq : algModelMeasure K
      (Function.update Ms i ((L'.npow k).tensorProduct (L''.npow k)))
      (updateMetric ns i ((m'.pow k).tensorProduct (m''.pow k)))
      (hns_upd (halg_m'.tensorProduct halg_m'')) =
      algModelMeasure K (fun r ↦ (Function.update Ls i (L'.tensorProduct L'') r).npow (ks r))
        (fun r ↦ (updateMetric ms i (m'.tensorProduct m'') r).pow (ks r)) hn_tp := by
    refine Eq.trans ?_ htp_iso
    refine hcongr_eq rfl (Function.hfunext rfl fun r₁ r₂ hr ↦ ?_) _ _
    cases hr
    have hpow_tp_heq : ∀ {A : InvertibleSheaf X}
        (hA : (L'.npow k).tensorProduct (L''.npow k) = A)
        {eA : (L'.tensorProduct L'').npow k ≅ A}
        (heA : eA = powTensorProductIso L' L'' k ≪≫ eqToIso hA),
        HEq (((m'.tensorProduct m'').pow k).ofIso eA)
          ((m'.pow k).tensorProduct (m''.pow k)) := by
      rintro _ rfl eA rfl
      rw [eqToIso_refl, Iso.trans_refl, pow_tensorProduct_eq_ofIso m' m'' k,
        ContinuousMetric.ofIso_ofIso, Iso.symm_self_id, ContinuousMetric.ofIso_refl]
    by_cases hr' : r₁ = i
    · have h1 := (updateMetric_apply_heq_sm ns i ((m'.pow k).tensorProduct (m''.pow k)) r₁).1 hr'
      have hL1 : Function.update Ls i (L'.tensorProduct L'') r₁ = L'.tensorProduct L'' :=
        by rw [hr', Function.update_self]
      have hk1 : ks r₁ = k := by dsimp only [ks]; rw [hr', Function.update_self]
      have h2 : HEq ((updateMetric ms i (m'.tensorProduct m'') r₁).pow (ks r₁))
          ((m'.tensorProduct m'').pow k) :=
        hm_pow_heq' hL1 hk1 ((updateMetric_apply_heq_sm ms i (m'.tensorProduct m'') r₁).1 hr')
      have hofIso : ∀ {A B : InvertibleSheaf X} (hA : A = (L'.tensorProduct L'').npow k)
          (hB : (L'.npow k).tensorProduct (L''.npow k) = B)
          {mA : ContinuousMetric K A}
          (hmA : HEq mA ((m'.tensorProduct m'').pow k)) {eAB : A ≅ B}
          (he : eAB = eqToIso hA ≪≫ powTensorProductIso L' L'' k ≪≫ eqToIso hB),
          HEq (mA.ofIso eAB) ((m'.pow k).tensorProduct (m''.pow k)) := by
        rintro _ _ rfl hB mA hmA eAB rfl
        obtain rfl := eq_of_heq hmA
        simpa [ContinuousMetric.ofIso_ofIso] using
          hpow_tp_heq hB rfl
      have hB_eq : (L'.npow k).tensorProduct (L''.npow k) =
          Function.update Ms i ((L'.npow k).tensorProduct (L''.npow k)) r₁ :=
        (by rw [hr', Function.update_self] :
          Function.update Ms i ((L'.npow k).tensorProduct (L''.npow k)) r₁ =
            (L'.npow k).tensorProduct (L''.npow k)).symm
      have hof := hofIso
        (by dsimp only [ks]; rw [hr', Function.update_self, Function.update_self])
        hB_eq h2 (eAB := e_tp r₁) (dite_eq_left hr')
      exact h1.trans hof.symm
    · have h1 := (updateMetric_apply_heq_sm ns i ((m'.pow k).tensorProduct (m''.pow k)) r₁).2 hr'
      have h2 := (updateMetric_apply_heq_sm (fun r ↦ (ms r).pow (ks₀ r)) i (m'.pow k) r₁).2 hr'
      have h3 := hm_pow_heq' (Function.update_of_ne hr' (L'.tensorProduct L'') Ls)
        (Function.update_of_ne hr' k ks₀)
        ((updateMetric_apply_heq_sm ms i (m'.tensorProduct m'') r₁).2 hr')
      have h4 : HEq (((updateMetric ms i (m'.tensorProduct m'') r₁).pow (ks r₁)).ofIso (e_tp r₁))
          ((updateMetric ms i (m'.tensorProduct m'') r₁).pow (ks r₁)) := by
        have hep : e_tp r₁ = eqToIso (by
            simp only [ks, Ms, Function.update_of_ne hr']) :=
          dite_eq_right hr'
        have htr : ∀ {A B : InvertibleSheaf X} (hAB : A = B) (mA : ContinuousMetric K A),
            HEq (mA.ofIso (eqToIso hAB)) mA := by
          rintro A _ rfl mA; rw [eqToIso_refl, ContinuousMetric.ofIso_refl]
        rw [hep]; exact htr _ _
      exact h1.trans (h2.trans (h3.symm.trans h4.symm))
  rw [← htp_eq, hL_l, hL_r]
  exact halg_add

/-- Total mass of `semipositiveModelMeasure` equals the Snapper–Kleiman intersection number. -/
theorem semipositiveModelMeasure_totalMass {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i)) :
    ((semipositiveModelMeasure K Ls ms hms :
        Measure (X.BerkovichAnalytification K)).real Set.univ) =
      (snapperIntersection K (X.varietyDim K) Ls : ℝ) := by
  obtain ⟨ks, hks_pos, hks_alg⟩ := exists_pow_algebraic_tuple ms hms
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms hms ks hks_pos hks_alg,
    FiniteMeasure.toMeasure_smul, measureReal_nnreal_smul_apply,
    algModelMeasure_totalMass (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) hks_alg,
    snapperIntersection_npow_all K (Scheme.topologicalKrullDim_eq_varietyDim K).le Ls ks]
  have hP0 : (∏ i : Fin (X.varietyDim K), (ks i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hks_pos i).ne'
  rw [NNReal.coe_inv, NNReal.coe_natCast, Nat.cast_prod, Int.cast_mul, Int.cast_prod]
  simp only [Int.cast_natCast]
  exact inv_mul_cancel_left₀ hP0 _

omit [IsUltrametricDist K] in
private lemma nsmul_const_rat_mul_log_norm' {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (n : ℕ) (q : ℚ) (a : Kˣ) :
    (n * q.den) • ContinuousMap.const (X.BerkovichAnalytification K)
      ((q : ℝ) * Real.log ‖(a : K)‖) =
      ContinuousMap.const _ (Real.log ‖((a ^ (n * q.num) : Kˣ) : K)‖) := by
  ext p
  have hnorm : ‖((a ^ (n * q.num) : Kˣ) : K)‖ = ‖(a : K)‖ ^ (n * q.num) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]
  rw [ContinuousMap.const_apply, hnorm, Real.log_zpow]
  simp only [nsmul_eq_mul, ContinuousMap.coe_mul, ContinuousMap.coe_natCast, Pi.mul_apply,
    Pi.natCast_apply, ContinuousMap.const_apply, Rat.cast_def, Nat.cast_mul, Int.cast_mul,
    Int.cast_natCast]
  have hd0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  field_simp [hd0]

private lemma isAlg_pow_congr {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) {a b : ℕ} (hab : a = b)
    (h : IsAlgebraicSemipositiveModelMetric K (m.pow a)) :
    IsAlgebraicSemipositiveModelMetric K (m.pow b) := by
  subst hab; exact h

/-- Twisting coordinate `i` by `q * Real.log ‖(a : K)‖` (`q : ℚ`, `a : Kˣ`) leaves
`semipositiveModelMeasure` unchanged. -/
theorem semipositiveModelMeasure_twist_const_rat_mul_log_norm {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i))
    (i : Fin (X.varietyDim K)) (q : ℚ) (a : Kˣ) :
    semipositiveModelMeasure K Ls
        (fun k ↦ if k = i then (ms k).twist (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖))
          else ms k)
        (fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp only [↓reduceIte]; exact (hms k).twist_const_rat_mul_log_norm q a
          · simp only [hk, ↓reduceIte]; exact hms k) =
      semipositiveModelMeasure K Ls ms hms := by
  obtain ⟨ks₀, hks₀_pos, hks₀_alg⟩ := exists_pow_algebraic_tuple ms hms
  let ks : Fin (X.varietyDim K) → ℕ := fun r ↦ if r = i then ks₀ r * q.den else ks₀ r
  have hks_pos : ∀ r, 0 < ks r := fun r ↦ by
    dsimp only [ks]; split_ifs
    · exact Nat.mul_pos (hks₀_pos r) q.den_pos
    · exact hks₀_pos r
  have hks_alg : ∀ r, IsAlgebraicSemipositiveModelMetric K ((ms r).pow (ks r)) := fun r ↦ by
    by_cases hr : r = i
    · refine isAlg_pow_congr (ms r) (Eq.symm (ite_eq_left hr : ks r = ks₀ r * q.den)) ?_
      rw [← ModelMetric.pow_mul_eq_ofIso (ms r) (ks₀ r) q.den]
      exact ((hks₀_alg r).pow q.den).ofIso _
    · exact isAlg_pow_congr (ms r) (Eq.symm (ite_eq_right hr : ks r = ks₀ r)) (hks₀_alg r)
  let ms' : ∀ k, ContinuousMetric K (Ls k) :=
    fun k ↦ if k = i then (ms k).twist (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖))
      else ms k
  have hm_pow_eq : (fun r ↦ (ms' r).pow (ks r)) =
      fun r ↦ if r = i then ((ms r).pow (ks r)).twist
          (ContinuousMap.const _ (Real.log ‖((a ^ (ks₀ i * q.num) : Kˣ) : K)‖))
        else (ms r).pow (ks r) := by
    funext r
    by_cases hr : r = i
    · subst hr
      have hms'_r : ms' r = (ms r).twist
          (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖)) := by
        simp only [ms', ↓reduceIte]
      have hk_eq : ks r = ks₀ r * q.den := by simp only [ks, ↓reduceIte]
      have htw_fn : ks r • ContinuousMap.const (X.BerkovichAnalytification K)
          ((q : ℝ) * Real.log ‖(a : K)‖) =
          ContinuousMap.const _ (Real.log ‖((a ^ (ks₀ r * q.num) : Kˣ) : K)‖) := by
        rw [hk_eq]; exact nsmul_const_rat_mul_log_norm' _ _ _
      rw [hms'_r, ContinuousMetric.pow_twist, htw_fn]
      simp only [↓reduceIte]
    · have hms'_r : ms' r = ms r := by simp only [ms', hr, ↓reduceIte]
      rw [hms'_r]; simp only [hr, ↓reduceIte]
  have hks_alg_tw : ∀ r, IsAlgebraicSemipositiveModelMetric K
      ((if r = i then ((ms r).pow (ks r)).twist
          (ContinuousMap.const _ (Real.log ‖((a ^ (ks₀ i * q.num) : Kˣ) : K)‖))
        else (ms r).pow (ks r))) := fun r ↦ by
    by_cases hr : r = i
    · subst hr; simp only [↓reduceIte]; exact (hks_alg r).twist_const_log_norm _
    · simp only [hr, ↓reduceIte]; exact hks_alg r
  have hks_alg' : ∀ r, IsAlgebraicSemipositiveModelMetric K ((ms' r).pow (ks r)) := fun r ↦ by
    rw [congrFun hm_pow_eq r]; exact hks_alg_tw r
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms' _ ks hks_pos hks_alg',
      semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms hms ks hks_pos hks_alg]
  congr 1
  have htw := algModelMeasure_twist_const_log_norm (fun r ↦ (Ls r).npow (ks r))
    (fun r ↦ (ms r).pow (ks r)) hks_alg i (a ^ (ks₀ i * q.num))
  exact (algModelMeasure_congr_metric hm_pow_eq hks_alg' hks_alg_tw).trans htw

/-- `semipositiveModelMeasure` is always Radon regular (`Measure.Regular`). -/
theorem semipositiveModelMeasure_regular {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsSemipositiveModelMetric K (ms i)) :
    (semipositiveModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K)).Regular := by
  obtain ⟨ks, hks_pos, hks_alg⟩ := exists_pow_algebraic_tuple ms hms
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure K Ls ms hms ks hks_pos hks_alg,
    FiniteMeasure.toMeasure_smul]
  let _ : (algModelMeasure K (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) hks_alg :
      Measure (X.BerkovichAnalytification K)).Regular :=
    algModelMeasure_regular (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) hks_alg
  exact Measure.Regular.smul_nnreal _

/-- Special-fiber localization for `semipositiveModelMeasure` on any proper flat model `(𝒳, j)`
and vertically nef model bundles `ℒs` inducing `ms`. -/
theorem semipositiveModelMeasure_localization {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i))
    (hind : ∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) :
    ((semipositiveModelMeasure K Ls ms (fun i ↦ ((isAlgebraicSemipositiveModelMetric_iff K
        (ms i)).mpr ⟨𝒳, inferInstance, j, h𝒳, ℒs i, es i, hnef i,
          hind i⟩).isSemipositiveModelMetric) :
        Measure (X.BerkovichAnalytification K))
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
      ((semipositiveModelMeasure K Ls ms (fun i ↦ ((isAlgebraicSemipositiveModelMetric_iff K
          (ms i)).mpr ⟨𝒳, inferInstance, j, h𝒳, ℒs i, es i, hnef i,
            hind i⟩).isSemipositiveModelMetric) :
          Measure (X.BerkovichAnalytification K)).real
        {p | reductionCenter h𝒳 p = ι (genericPoint V)}) =
        (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
            (ι (genericPoint V)) : ℕ) : ℝ) *
          (snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K))
            (X.varietyDim K) (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) : ℝ)) := by
  rw [semipositiveModelMeasure_eq_algModelMeasure K Ls ms]
  exact algModelMeasure_localization h𝒳 Ls ms ℒs es hnef hind

end SemipositiveModelMeasure

end AlgebraicGeometry
