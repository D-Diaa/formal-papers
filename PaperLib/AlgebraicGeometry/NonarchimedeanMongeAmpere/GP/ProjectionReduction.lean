module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Orthogonality
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Metric Pullback Compatibility, Power Scaling, and Reduction for the Projection Formula

Under standard Lean axioms, reduction lemmas for the Gubler–Chambert–Loir projection formula:

1. **Monoidal pullback compatibility**: canonical isomorphisms `pullbackTrivialIso`,
   `pullbackTensorIso`, `pullbackPowIso` together with exact metric identities
   `pullback_trivialMetric_eq_ofIso`, `pullback_tensorProduct_eq_ofIso`,
   `pullback_pow_eq_ofIso`, uniform contraction `metricDist_pullback_le`, and preservation of
   semipositive model metrics and continuous semipositive metrics under pullback (given pullback
   stability of algebraic semipositive model metrics).
2. **Coordinate power scaling**: `IsChambertLoirMeasureFamily.pow_coord` and
   `IsChambertLoirMeasureFamily.pow_all` for positive integer powers of continuously semipositive
   metrics.
3. **Reduction to algebraic semipositive model metrics**: `projection_formula_of_algebraicModel`
   reduces the full projection formula for continuous semipositive metrics to tuples of algebraic
   semipositive model metrics via power scaling, weak continuity, and Riesz–Markov uniqueness.
4. **Dimension-zero projection formula**:
   `subsingleton_berkovichAnalytification_of_varietyDim_eq_zero` and
   `projection_formula_of_varietyDim_eq_zero` settle the `0`-dimensional case directly from
   `spectralNorm_unique_field_norm_ext`, `snapperIntersection` in degree `0`, and the field tower
   law.
-/

public section

universe u

open CategoryTheory Filter MeasureTheory MonoidalCategory TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

/-! ### Part 1: Monoidal Compatibility of Metric Pullbacks -/

section PullbackCompatibility

variable {K : Type u} [NormedField K]

private lemma app_inv_hom_self {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (y : Γ(N, U)) : e.hom.app U (e.inv.app U y) = y := by
  have h := congrArg (fun f : N ⟶ N ↦ f.app U y) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

private lemma norm_eq_of_local_nonvanishing {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m₁ m₂ : ContinuousMetric K L}
    (h : ∀ p : X.BerkovichAnalytification K, ∃ (U : X.Opens) (s : Γ(L.obj, U)),
      p.point ∈ L.obj.nonvanishingLocus s ∧ m₁.norm U s p = m₂.norm U s p) :
    m₁ = m₂ := by
  rw [← ContinuousMetric.relPotential_eq_zero_iff]
  ext p
  obtain ⟨U, s, hs, hnorm⟩ := h p
  rw [ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ hs, hnorm,
    div_self (m₂.norm_pos_of_mem_nonvanishingLocus U s p hs).ne', Real.log_one]
  rfl

private lemma exists_localFramePair_le {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) (x : X) :
    ∃ (W : X.Opens) (e₁ : Γ(L₁.obj, W)) (e₂ : Γ(L₂.obj, W)),
      x ∈ W ∧ W ≤ L₁.obj.nonvanishingLocus e₁ ∧ W ≤ L₂.obj.nonvanishingLocus e₂ := by
  obtain ⟨V₁, t₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization L₁.obj x
  obtain ⟨V₂, t₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization L₂.obj x
  refine ⟨V₁ ⊓ V₂,
    L₁.obj.presheaf.map (homOfLE inf_le_left : V₁ ⊓ V₂ ⟶ V₁).op
      (Scheme.Modules.trivializationGenerator L₁.obj t₁),
    L₂.obj.presheaf.map (homOfLE inf_le_right : V₁ ⊓ V₂ ⟶ V₂).op
      (Scheme.Modules.trivializationGenerator L₂.obj t₂), ⟨hx₁, hx₂⟩, ?_, ?_⟩
  · rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl inf_le_left
  · rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl inf_le_right

private noncomputable def invIsoMk {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁.obj ≅ L₂.obj) : L₁ ≅ L₂ :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X) e

private noncomputable def tensorCongrLeftIso {X : Scheme.{u}} {L₁ L₁' L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₁') : L₁.tensorProduct L₂ ≅ L₁'.tensorProduct L₂ :=
  invIsoMk (ContinuousMetric.tensorObjIso L₁ L₂ ≪≫
    (CategoryTheory.MonoidalCategory.tensorIso
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e) (Iso.refl L₂.obj)) ≪≫
    (ContinuousMetric.tensorObjIso L₁' L₂).symm)

private noncomputable def tensorTrivialLeftIso {X : Scheme.{u}} (L : InvertibleSheaf X) :
    (InvertibleSheaf.trivial X).tensorProduct L ≅ L :=
  invIsoMk (ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L ≪≫
    MonoidalCategory.whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj)

/-- Canonical isomorphism `φ^* 𝒪_X ≅ 𝒪_Y` of invertible sheaves. -/
noncomputable def pullbackTrivialIso {X Y : Scheme.{u}} (φ : Y ⟶ X) :
    (InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X) ≅ InvertibleSheaf.trivial Y :=
  invIsoMk ((Scheme.Modules.pullback φ).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
    Scheme.Modules.pullbackObjUnitIso φ ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm)

/-- Canonical isomorphism `φ^* (L₁ ⊗ L₂) ≅ (φ^* L₁) ⊗ (φ^* L₂)` of invertible sheaves. -/
noncomputable def pullbackTensorIso {X Y : Scheme.{u}} (φ : Y ⟶ X)
    (L₁ L₂ : InvertibleSheaf X) :
    (InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂) ≅
      ((InvertibleSheaf.pullback φ).obj L₁).tensorProduct ((InvertibleSheaf.pullback φ).obj L₂) :=
  invIsoMk ((Scheme.Modules.pullback φ).mapIso (ContinuousMetric.tensorObjIso L₁ L₂) ≪≫
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) L₁.obj L₂.obj) ≪≫
    (ContinuousMetric.tensorObjIso
      ((InvertibleSheaf.pullback φ).obj L₁) ((InvertibleSheaf.pullback φ).obj L₂)).symm)

/-- Canonical isomorphism `φ^* (L^{\otimes n}) ≅ (φ^* L)^{\otimes n}` of invertible sheaves. -/
noncomputable def pullbackPowIso {X Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X) :
    ∀ n : ℕ,
      (InvertibleSheaf.pullback φ).obj (L.npow n) ≅ ((InvertibleSheaf.pullback φ).obj L).npow n
  | 0 => pullbackTrivialIso φ
  | n + 1 => pullbackTensorIso φ (L.npow n) L ≪≫ tensorCongrLeftIso (pullbackPowIso φ L n)

@[simp]
lemma pullbackPowIso_zero {X Y : Scheme.{u}} (φ : Y ⟶ X) (L : InvertibleSheaf X) :
    pullbackPowIso φ L 0 = pullbackTrivialIso φ := by rfl

private lemma tensorObjIso_hom_tensorSection {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (W : X.Opens) (s₁ : Γ(L₁.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (ContinuousMetric.tensorObjIso L₁ L₂).hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
        ((show (Scheme.Modules.sectionsFunctor W).obj L₁.obj from s₁) ⊗ₜ[Γ(X, W)]
          (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂)) := by
  rw [ContinuousMetric.tensorSection_eq_μ]
  exact app_inv_hom_self (ContinuousMetric.tensorObjIso L₁ L₂) W _

private lemma tensorCongrLeftIso_inv_tensorSection {X : Scheme.{u}}
    {L₁ L₁' L₂ : InvertibleSheaf X} (e : L₁ ≅ L₁') (W : X.Opens)
    (s₁ : Γ(L₁'.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (tensorCongrLeftIso (L₂ := L₂) e).inv.hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W (e.inv.hom.app W s₁) s₂ := by
  change (ContinuousMetric.tensorObjIso L₁ L₂).inv.app W
    ((e.inv.hom ⊗ₘ 𝟙 L₂.obj).app W
      ((ContinuousMetric.tensorObjIso L₁' L₂).hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) e.inv.hom (𝟙 L₂.obj))
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁'.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app W) hnat.symm

private noncomputable def trivialOneSec {X : Scheme.{u}} (U : X.Opens) :
    Γ((InvertibleSheaf.trivial X).obj, U) :=
  (InvertibleSheaf.trivialObjIsoUnit X).inv.app U
    (show Γ(𝟙_ X.Modules, U) from
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U)))

private lemma trivialObjIsoUnit_hom_trivialOneSec {X : Scheme.{u}} (U : X.Opens) :
    (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (trivialOneSec U) =
      (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U))) := by
  have h1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (trivialOneSec U) =
      (show Γ(𝟙_ X.Modules, U) from
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U))) :=
    app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) U _
  rw [h1]
  exact ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε U) (1 : Γ(X, U))

private lemma trivialOneSec_nonvanishing {X : Scheme.{u}} (U : X.Opens) {x : X} (hx : x ∈ U) :
    x ∈ (InvertibleSheaf.trivial X).obj.nonvanishingLocus (trivialOneSec U) := by
  rw [← Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X),
    trivialObjIsoUnit_hom_trivialOneSec]
  change x ∈ Scheme.Modules.nonvanishingLocus (SheafOfModules.unit X.ringCatSheaf) (1 : Γ(X, U))
  rw [Scheme.Modules.nonvanishingLocus_unit, Scheme.basicOpen_one]
  exact hx

private lemma trivialMetric_norm_trivialOneSec {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (U : X.Opens) {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    (ContinuousMetric.trivialMetric K X).norm U (trivialOneSec U) p = 1 := by
  change X.evalNorm K U
    ((InvertibleSheaf.trivialObjIsoUnit X).hom.app U (trivialOneSec U)) p = 1
  rw [trivialObjIsoUnit_hom_trivialOneSec]
  exact X.evalNorm_one hp

private lemma tensorProduct_ofIso_left {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₁' L₂ : InvertibleSheaf X} (e : L₁ ≅ L₁')
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.ofIso e).tensorProduct m₂ = (m₁.tensorProduct m₂).ofIso (tensorCongrLeftIso e) := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, s₁, s₂, hpW, h₁, h₂⟩ := exists_localFramePair_le L₁' L₂ p.point
  refine ⟨W, ContinuousMetric.tensorSection W s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (h₁ hpW) (h₂ hpW), ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm,
    ContinuousMetric.ofIso_norm, tensorCongrLeftIso_inv_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection]

private lemma tensorProduct_trivialLeft_eq {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    (ContinuousMetric.trivialMetric K X).tensorProduct m =
      m.ofIso (tensorTrivialLeftIso L).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V, t, hpV⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj t
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hpV
  refine ⟨V, ContinuousMetric.tensorSection V (trivialOneSec V) s,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem
      (trivialOneSec_nonvanishing V hpV) hs, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection,
    trivialMetric_norm_trivialOneSec V hpV, one_mul, ContinuousMetric.ofIso_norm]
  have hhom : (tensorTrivialLeftIso L).hom.hom.app V
      (ContinuousMetric.tensorSection V (trivialOneSec V) s) = s := by
    change (λ_ L.obj).hom.app V
      (((InvertibleSheaf.trivialObjIsoUnit X).hom ▷ L.obj).app V
        ((ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L).hom.app V
          (ContinuousMetric.tensorSection V (trivialOneSec V) s))) = s
    rw [tensorObjIso_hom_tensorSection, ← MonoidalCategory.tensorHom_id]
    let s' : (Scheme.Modules.sectionsFunctor V).obj L.obj := s
    let t1' : (Scheme.Modules.sectionsFunctor V).obj (InvertibleSheaf.trivial X).obj :=
      trivialOneSec V
    have hlu := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor V) L.obj)
      ((1 : Γ(X, V)) ⊗ₜ[Γ(X, V)] s')
    have hnat := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor V)
        (InvertibleSheaf.trivialObjIsoUnit X).hom (𝟙 L.obj))
      (t1' ⊗ₜ[Γ(X, V)] s')
    have he1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSec V) =
        (show Γ(𝟙_ X.Modules, V) from
          Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V))) :=
      app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) V _
    have hstep : (((InvertibleSheaf.trivialObjIsoUnit X).hom ⊗ₘ 𝟙 L.obj).app V)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V)
          (InvertibleSheaf.trivial X).obj L.obj (t1' ⊗ₜ[Γ(X, V)] s')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (𝟙_ X.Modules) L.obj
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V)) ⊗ₜ[Γ(X, V)]
            s') := by
      refine hnat.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (𝟙_ X.Modules) L.obj
        ((show (Scheme.Modules.sectionsFunctor V).obj (𝟙_ X.Modules) from
          (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSec V)) ⊗ₜ[Γ(X, V)]
          s') = _
      rw [he1]
    rw [hstep]
    have hlu' : (λ_ L.obj).hom.app V
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (𝟙_ X.Modules) L.obj
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V)) ⊗ₜ[Γ(X, V)]
            s')) = (1 : Γ(X, V)) • s := hlu.symm
    exact hlu'.trans (one_smul Γ(X, V) s)
  exact congrArg (fun x ↦ m.norm V x p) hhom.symm

/-- Pulling back the trivial metric along a `K`-morphism yields the trivial metric up to
`pullbackTrivialIso`. -/
theorem pullback_trivialMetric_eq_ofIso {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] :
    (ContinuousMetric.trivialMetric K X).pullback φ =
      (ContinuousMetric.trivialMetric K Y).ofIso (pullbackTrivialIso φ).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  let s : Γ(((InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X)).obj, φ ⁻¹ᵁ ⊤) :=
    φ.pullbackSections (InvertibleSheaf.trivial X).obj ⊤ (trivialOneSec ⊤)
  have htop : (⊤ : X.Opens) ≤ (InvertibleSheaf.trivial X).obj.nonvanishingLocus (trivialOneSec ⊤) :=
    fun x _ ↦ trivialOneSec_nonvanishing ⊤ trivial
  have hs_eq : (pullbackTrivialIso φ).hom.hom.app (φ ⁻¹ᵁ ⊤) s = trivialOneSec (φ ⁻¹ᵁ ⊤) := by
    change (InvertibleSheaf.trivialObjIsoUnit Y).inv.app (φ ⁻¹ᵁ ⊤)
      ((Scheme.Modules.pullbackObjUnitIso φ).hom.app (φ ⁻¹ᵁ ⊤)
        (((Scheme.Modules.pullback φ).map (InvertibleSheaf.trivialObjIsoUnit X).hom).app (φ ⁻¹ᵁ ⊤)
          (φ.pullbackSections (InvertibleSheaf.trivial X).obj ⊤ (trivialOneSec ⊤)))) = _
    rw [Scheme.Hom.pullbackSections_naturality]
    have hc : (InvertibleSheaf.trivialObjIsoUnit X).hom.app ⊤ (trivialOneSec ⊤) =
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor ⊤) (1 : Γ(X, ⊤)) :=
      app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) ⊤ _
    rw [hc, Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε, map_one]
    rfl
  have hlhs : ((ContinuousMetric.trivialMetric K X).pullback φ).norm (φ ⁻¹ᵁ ⊤) s p = 1 := by
    rw [ContinuousMetric.pullback_norm_pullbackSections φ _ (trivialOneSec ⊤) htop trivial,
      trivialMetric_norm_trivialOneSec ⊤ trivial]
  have hnv : p.point ∈
      (((InvertibleSheaf.pullback φ).obj (InvertibleSheaf.trivial X)).obj).nonvanishingLocus s :=
    ((ContinuousMetric.trivialMetric K X).pullback φ).norm_pos_iff.mp (hlhs.symm ▸ zero_lt_one)
  refine ⟨φ ⁻¹ᵁ ⊤, s, hnv, ?_⟩
  rw [hlhs, ContinuousMetric.ofIso_norm, Iso.symm_inv, hs_eq,
    trivialMetric_norm_trivialOneSec (φ ⁻¹ᵁ ⊤) trivial]

/-- Metric pullback commutes with tensor products up to `pullbackTensorIso`. -/
theorem pullback_tensorProduct_eq_ofIso {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).pullback φ =
      ((m₁.pullback φ).tensorProduct (m₂.pullback φ)).ofIso (pullbackTensorIso φ L₁ L₂).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, e₁, e₂, hpW, h₁, h₂⟩ := exists_localFramePair_le L₁ L₂ (φ p.point)
  have h12 : W ≤ (L₁.tensorProduct L₂).obj.nonvanishingLocus
      (ContinuousMetric.tensorSection W e₁ e₂) :=
    fun x hx ↦ ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (h₁ hx) (h₂ hx)
  let s : Γ(((InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂)).obj, φ ⁻¹ᵁ W) :=
    φ.pullbackSections (L₁.tensorProduct L₂).obj W (ContinuousMetric.tensorSection W e₁ e₂)
  let t₁ : Γ(((InvertibleSheaf.pullback φ).obj L₁).obj, φ ⁻¹ᵁ W) :=
    φ.pullbackSections L₁.obj W e₁
  let t₂ : Γ(((InvertibleSheaf.pullback φ).obj L₂).obj, φ ⁻¹ᵁ W) :=
    φ.pullbackSections L₂.obj W e₂
  have hs_eq : (pullbackTensorIso φ L₁ L₂).hom.hom.app (φ ⁻¹ᵁ W) s =
      ContinuousMetric.tensorSection (φ ⁻¹ᵁ W) t₁ t₂ := by
    change (ContinuousMetric.tensorObjIso ((InvertibleSheaf.pullback φ).obj L₁)
        ((InvertibleSheaf.pullback φ).obj L₂)).inv.app (φ ⁻¹ᵁ W)
      ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback φ) L₁.obj L₂.obj).app (φ ⁻¹ᵁ W)
        (((Scheme.Modules.pullback φ).map (ContinuousMetric.tensorObjIso L₁ L₂).hom).app (φ ⁻¹ᵁ W)
          (φ.pullbackSections (L₁.tensorProduct L₂).obj W
            (ContinuousMetric.tensorSection W e₁ e₂)))) = _
    rw [Scheme.Hom.pullbackSections_naturality, tensorObjIso_hom_tensorSection,
      Scheme.Hom.δ_app_pullbackSections_μ, ContinuousMetric.tensorSection_eq_μ]
    rfl
  have hlhs : ((m₁.tensorProduct m₂).pullback φ).norm (φ ⁻¹ᵁ W) s p =
      m₁.norm W e₁ (φ.berkovichMap K p) * m₂.norm W e₂ (φ.berkovichMap K p) := by
    rw [ContinuousMetric.pullback_norm_pullbackSections φ _ _ h12 hpW,
      ContinuousMetric.tensorProduct_norm_tensorSection]
  have hnv : p.point ∈
      (((InvertibleSheaf.pullback φ).obj (L₁.tensorProduct L₂)).obj).nonvanishingLocus s := by
    rw [← ((m₁.tensorProduct m₂).pullback φ).norm_pos_iff, hlhs]
    exact mul_pos (m₁.norm_pos_of_mem_nonvanishingLocus W e₁ _ (h₁ hpW))
      (m₂.norm_pos_of_mem_nonvanishingLocus W e₂ _ (h₂ hpW))
  refine ⟨φ ⁻¹ᵁ W, s, hnv, ?_⟩
  rw [hlhs, ContinuousMetric.ofIso_norm, Iso.symm_inv, hs_eq,
    ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.pullback_norm_pullbackSections φ m₁ e₁ h₁ hpW,
    ContinuousMetric.pullback_norm_pullbackSections φ m₂ e₂ h₂ hpW]

/-- Metric pullback commutes with tensor powers up to `pullbackPowIso`. -/
theorem pullback_pow_eq_ofIso {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (n : ℕ) :
    (m.pow n).pullback φ =
      ((m.pullback φ).pow n).ofIso (pullbackPowIso φ L n).symm := by
  induction n with
  | zero => exact pullback_trivialMetric_eq_ofIso φ
  | succ n ih =>
    change ((m.pow n).tensorProduct m).pullback φ = _
    rw [pullback_tensorProduct_eq_ofIso φ (m.pow n) m, ih, tensorProduct_ofIso_left,
      ContinuousMetric.ofIso_ofIso]
    rfl

/-- Pullback of continuous metrics is `1`-Lipschitz for the uniform metric distance `metricDist`. -/
theorem metricDist_pullback_le {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] {L : InvertibleSheaf X}
    (m₁ m₂ : ContinuousMetric K L) :
    (m₁.pullback φ).metricDist (m₂.pullback φ) ≤ m₁.metricDist m₂ := by
  refine Real.iSup_le (fun p ↦ ?_) (ContinuousMetric.metricDist_nonneg m₁ m₂)
  rw [ContinuousMetric.relPotential_pullback, ContinuousMap.comp_apply]
  exact ContinuousMetric.abs_relPotential_le_metricDist m₁ m₂ (φ.berkovichMap K p)

/-- Pulling back a `ℚ`-semipositive model metric along `φ` preserves `IsSemipositiveModelMetric`,
given pullback stability of algebraic semipositive model metrics along `φ`. -/
theorem IsSemipositiveModelMetric.pullback_of_algebraic [IsUltrametricDist K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    (hpb : ∀ {L : InvertibleSheaf X} {m : ContinuousMetric K L},
      IsAlgebraicSemipositiveModelMetric K m →
      IsAlgebraicSemipositiveModelMetric K (m.pullback φ))
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsSemipositiveModelMetric K m) :
    IsSemipositiveModelMetric K (m.pullback φ) := by
  rw [isSemipositiveModelMetric_iff] at hm ⊢
  obtain ⟨n, hn, halg⟩ := hm
  refine ⟨n, hn, ?_⟩
  have hpow : ((m.pullback φ).pow n) = ((m.pow n).pullback φ).ofIso (pullbackPowIso φ L n) := by
    rw [pullback_pow_eq_ofIso φ m n, ContinuousMetric.ofIso_ofIso, Iso.symm_self_id,
      ContinuousMetric.ofIso_refl]
  rw [hpow]
  exact (hpb halg).ofIso (pullbackPowIso φ L n)

/-- Pulling back a continuous semipositive metric along `φ` preserves `IsContinuousSemipositive`,
given pullback stability of algebraic semipositive model metrics along `φ`. -/
theorem IsContinuousSemipositive.pullback_of_algebraic [IsUltrametricDist K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    (hpb : ∀ {L : InvertibleSheaf X} {m : ContinuousMetric K L},
      IsAlgebraicSemipositiveModelMetric K m →
      IsAlgebraicSemipositiveModelMetric K (m.pullback φ))
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (hm : IsContinuousSemipositive K m) :
    IsContinuousSemipositive K (m.pullback φ) := by
  rw [isContinuousSemipositive_iff] at hm ⊢
  intro ε hε
  obtain ⟨m₀, hm₀, hlt⟩ := hm ε hε
  exact ⟨m₀.pullback φ, hm₀.pullback_of_algebraic φ hpb,
    (metricDist_pullback_le φ m₀ m).trans_lt hlt⟩

end PullbackCompatibility

/-! ### Part 2: Coordinate Power Scaling of Chambert–Loir Measure Families -/

section PowerScaling

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

private noncomputable def castMetric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (h : L₁ = L₂) (m : ContinuousMetric K L₁) :
    ContinuousMetric K L₂ := h ▸ m

omit [IsUltrametricDist K] in
private lemma cast_metric_heq {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (h : L₁ = L₂) (m : ContinuousMetric K L₁) :
    HEq (castMetric h m) m := by
  subst h; rfl

omit [IsUltrametricDist K] in
private lemma updateMetric_apply_heq {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {Ls : Fin n → InvertibleSheaf X} (ms : ∀ k, ContinuousMetric K (Ls k)) (i : Fin n)
    {L' : InvertibleSheaf X} (m' : ContinuousMetric K L') (k : Fin n) :
    (k = i → HEq (updateMetric ms i m' k) m') ∧
      (k ≠ i → HEq (updateMetric ms i m' k) (ms k)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have hdef : updateMetric ms k m' k =
        (by rw [Function.update_self]; exact m') := dite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim
    rw [hdef]
    exact cast_heq _ _
  · have hdef : updateMetric ms i m' k =
        (by rw [Function.update_of_ne h]; exact ms k) := by
      change (if h' : k = i then _ else _) = _
      simp only [h, ↓reduceDIte]
    rw [hdef]
    exact cast_heq _ _

omit [IsUltrametricDist K] in
private lemma updateMetric_self_eq {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {Ls : Fin n → InvertibleSheaf X} (ms : ∀ k, ContinuousMetric K (Ls k)) (i : Fin n) :
    HEq (updateMetric ms i (ms i)) ms := by
  refine Function.hfunext rfl fun k₁ k₂ hk ↦ ?_
  cases hk
  by_cases hki : k₁ = i
  · have h := (updateMetric_apply_heq ms i (ms i) k₁).1 hki
    subst hki; exact h
  · exact (updateMetric_apply_heq ms i (ms i) k₁).2 hki

omit [IsUltrametricDist K] in
private lemma chambertLoir_congr_heq {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n)
    {Ls₁ Ls₂ : Fin n → InvertibleSheaf X} (hL : Ls₁ = Ls₂)
    {ms₁ : ∀ k, ContinuousMetric K (Ls₁ k)} {ms₂ : ∀ k, ContinuousMetric K (Ls₂ k)}
    (hm : HEq ms₁ ms₂) : μ Ls₁ ms₁ = μ Ls₂ ms₂ := by
  subst hL
  cases eq_of_heq hm
  rfl

private noncomputable def powOneIso {X : Scheme.{u}} (L : InvertibleSheaf X) : L ≅ L.npow 1 :=
  (tensorTrivialLeftIso L).symm

/-- Taking the `m`-th tensor power (`m ≥ 1`) in coordinate `i` scales any valid Chambert–Loir
measure family by `m`. -/
theorem IsChambertLoirMeasureFamily.pow_coord {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {μ : ChambertLoirFamily K X n} (hμ : IsChambertLoirMeasureFamily K n μ)
    (Ls : Fin n → InvertibleSheaf X) (ms : ∀ k, ContinuousMetric K (Ls k))
    (hms : ∀ k, IsContinuousSemipositive K (ms k)) (i : Fin n) {m : ℕ} (hm : 0 < m) :
    μ (Function.update Ls i ((Ls i).npow m)) (updateMetric ms i ((ms i).pow m)) =
      m • μ Ls ms := by
  have hμ' := (isChambertLoirMeasureFamily_def K n μ).mp hμ
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction m' with
  | zero =>
    change μ (Function.update Ls i ((Ls i).npow 1)) (updateMetric ms i ((ms i).pow 1)) =
      1 • μ Ls ms
    rw [one_smul]
    let e : ∀ k, Ls k ≅ Function.update Ls i ((Ls i).npow 1) k := fun k ↦
      if h : k = i then
        (eqToIso (congrArg Ls h)) ≪≫ powOneIso (Ls i) ≪≫
          eqToIso (by rw [h, Function.update_self])
      else eqToIso (by rw [Function.update_of_ne h])
    have heq_m : updateMetric ms i ((ms i).pow 1) = fun k ↦ (ms k).ofIso (e k) := by
      funext k
      by_cases hki : k = i
      · subst hki
        have hdef : updateMetric ms k ((ms k).pow 1) k =
            (by rw [Function.update_self]; exact (ms k).pow 1) :=
          dite_eq_left_iff.mpr fun h' ↦ (h' rfl).elim
        rw [hdef]
        dsimp only [e]
        simp only [↓reduceDIte, eqToIso_refl, Iso.refl_trans]
        have h1 : (ms k).pow 1 = (ms k).ofIso (powOneIso (Ls k)) :=
          tensorProduct_trivialLeft_eq (ms k)
        have hrec : ∀ {L' : InvertibleSheaf X} (hL : (Ls k).npow 1 = L'),
            cast (congrArg (ContinuousMetric K) hL) ((ms k).pow 1) =
              (ms k).ofIso (powOneIso (Ls k) ≪≫ eqToIso hL) := by
          intro L' hL; subst hL
          rw [eqToIso_refl, Iso.trans_refl, cast_eq, h1]
        exact hrec (Function.update_self k ((Ls k).npow 1) Ls).symm
      · have hdef : updateMetric ms i ((ms i).pow 1) k =
            (by rw [Function.update_of_ne hki]; exact ms k) := by
          change (if h' : k = i then _ else _) = _
          simp only [hki, ↓reduceDIte]
        rw [hdef]
        dsimp only [e]
        simp only [hki, ↓reduceDIte]
        have hrec : ∀ {L' : InvertibleSheaf X} (hL : Ls k = L'),
            (cast (congrArg (ContinuousMetric K) hL) (ms k)) = (ms k).ofIso (eqToIso hL) := by
          intro L' hL; subst hL
          rw [eqToIso_refl, ContinuousMetric.ofIso_refl]; rfl
        exact hrec (Function.update_of_ne hki ((Ls i).npow 1) Ls).symm
    rw [heq_m]
    exact hμ'.2.1 Ls (Function.update Ls i ((Ls i).npow 1)) e ms
  | succ k ih =>
    have hk_pos : 0 < k + 1 := Nat.succ_pos k
    have hadd := hμ'.2.2.1 Ls ms i ((ms i).pow (k + 1)) (ms i) hms
      ((hms i).pow hk_pos) (hms i)
    have hself : μ (Function.update Ls i (Ls i)) (updateMetric ms i (ms i)) = μ Ls ms :=
      chambertLoir_congr_heq μ (Function.update_eq_self i Ls) (updateMetric_self_eq ms i)
    change μ (Function.update Ls i (((Ls i).npow (k + 1)).tensorProduct (Ls i)))
        (updateMetric ms i (((ms i).pow (k + 1)).tensorProduct (ms i))) = _
    rw [hadd, ih hk_pos, hself, succ_nsmul (μ Ls ms) (k + 1)]

private noncomputable def powTupleOn {X : Scheme.{u}} {n : ℕ} (S : Finset (Fin n))
    (Ls : Fin n → InvertibleSheaf X) (ks : Fin n → ℕ) : Fin n → InvertibleSheaf X :=
  fun i ↦ if i ∈ S then (Ls i).npow (ks i) else Ls i

private lemma castMetric_isContinuousSemipositive {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (h : L₁ = L₂) {m : ContinuousMetric K L₁}
    (hm : IsContinuousSemipositive K m) : IsContinuousSemipositive K (castMetric h m) := by
  subst h; exact hm

private noncomputable def powMetricOn {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (S : Finset (Fin n)) {Ls : Fin n → InvertibleSheaf X} (ms : ∀ i, ContinuousMetric K (Ls i))
    (ks : Fin n → ℕ) : ∀ i, ContinuousMetric K (powTupleOn S Ls ks i) :=
  fun i ↦ if h : i ∈ S then
      castMetric (by simp [powTupleOn, h]) ((ms i).pow (ks i))
    else
      castMetric (by simp [powTupleOn, h]) (ms i)

/-- Taking positive integer tensor powers `ks i` in every coordinate scales any valid
Chambert–Loir measure family by `∏ i, ks i`. -/
theorem IsChambertLoirMeasureFamily.pow_all {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {μ : ChambertLoirFamily K X n} (hμ : IsChambertLoirMeasureFamily K n μ)
    (Ls : Fin n → InvertibleSheaf X) (ms : ∀ k, ContinuousMetric K (Ls k))
    (hms : ∀ k, IsContinuousSemipositive K (ms k)) (ks : Fin n → ℕ) (hks : ∀ k, 0 < ks k) :
    μ (fun i ↦ (Ls i).npow (ks i)) (fun i ↦ (ms i).pow (ks i)) =
      (∏ i : Fin n, ks i) • μ Ls ms := by
  have hS : ∀ S : Finset (Fin n),
      μ (powTupleOn S Ls ks) (powMetricOn S ms ks) = (∏ i ∈ S, ks i) • μ Ls ms := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, one_smul]
      refine chambertLoir_congr_heq μ (funext fun i ↦ by simp [powTupleOn]) ?_
      refine Function.hfunext rfl fun k₁ k₂ hk ↦ ?_
      cases hk
      simp only [powMetricOn, Finset.notMem_empty, ↓reduceDIte]
      exact cast_metric_heq _ _
    | @insert a S ha ih =>
      have hsp_S : ∀ k, IsContinuousSemipositive K (powMetricOn S ms ks k) := fun k ↦ by
        dsimp only [powMetricOn]
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceDIte]
          exact castMetric_isContinuousSemipositive _ ((hms k).pow (hks k))
        · simp only [hk, ↓reduceDIte]
          exact castMetric_isContinuousSemipositive _ (hms k)
      have hL_upd : Function.update (powTupleOn S Ls ks) a ((powTupleOn S Ls ks a).npow (ks a)) =
          powTupleOn (insert a S) Ls ks := by
        funext k
        by_cases hka : k = a
        · subst hka
          simp [powTupleOn, ha]
        · simp [powTupleOn, hka]
      have hm_upd : HEq
          (updateMetric (powMetricOn S ms ks) a ((powMetricOn S ms ks a).pow (ks a)))
          (powMetricOn (insert a S) ms ks) := by
        refine Function.hfunext rfl fun k₁ k₂ hk ↦ ?_
        cases hk
        by_cases hka : k₁ = a
        · subst hka
          have h1 := (updateMetric_apply_heq (powMetricOn S ms ks) k₁
            ((powMetricOn S ms ks k₁).pow (ks k₁)) k₁).1 rfl
          have h2 : HEq (powMetricOn (insert k₁ S) ms ks k₁) ((ms k₁).pow (ks k₁)) := by
            simp only [powMetricOn, Finset.mem_insert_self, ↓reduceDIte]
            exact cast_metric_heq _ _
          have h3 : HEq (powMetricOn S ms ks k₁) (ms k₁) := by
            simp only [powMetricOn, ha, ↓reduceDIte]
            exact cast_metric_heq _ _
          have hL3 : powTupleOn S Ls ks k₁ = Ls k₁ := by simp [powTupleOn, ha]
          have hpow_heq : ∀ {L₁ L₂ : InvertibleSheaf X} (hL : L₁ = L₂)
              {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂} (_ : HEq m₁ m₂),
              HEq (m₁.pow (ks k₁)) (m₂.pow (ks k₁)) := by
            intro L₁ L₂ hL m₁ m₂ hm; subst hL; cases eq_of_heq hm; rfl
          exact h1.trans ((hpow_heq hL3 h3).trans h2.symm)
        · have h1 := (updateMetric_apply_heq (powMetricOn S ms ks) a
            ((powMetricOn S ms ks a).pow (ks a)) k₁).2 hka
          refine h1.trans ?_
          by_cases hkS : k₁ ∈ S
          · have h2 : HEq (powMetricOn S ms ks k₁) ((ms k₁).pow (ks k₁)) := by
              simp only [powMetricOn, hkS, ↓reduceDIte]; exact cast_metric_heq _ _
            have h3 : HEq (powMetricOn (insert a S) ms ks k₁) ((ms k₁).pow (ks k₁)) := by
              simp only [powMetricOn, Finset.mem_insert_of_mem hkS, ↓reduceDIte]
              exact cast_metric_heq _ _
            exact h2.trans h3.symm
          · have h2 : HEq (powMetricOn S ms ks k₁) (ms k₁) := by
              simp only [powMetricOn, hkS, ↓reduceDIte]; exact cast_metric_heq _ _
            have hnotin : k₁ ∉ insert a S := by simp [hka, hkS]
            have h3 : HEq (powMetricOn (insert a S) ms ks k₁) (ms k₁) := by
              simp only [powMetricOn, hnotin, ↓reduceDIte]; exact cast_metric_heq _ _
            exact h2.trans h3.symm
      have hcoord := hμ.pow_coord (powTupleOn S Ls ks) (powMetricOn S ms ks) hsp_S a (hks a)
      rw [← chambertLoir_congr_heq μ hL_upd hm_upd, hcoord, ih, Finset.prod_insert ha, mul_smul]
  have huniv := hS Finset.univ
  have hL_univ : powTupleOn Finset.univ Ls ks = fun i ↦ (Ls i).npow (ks i) := by
    funext i; simp [powTupleOn]
  have hm_univ : HEq (powMetricOn Finset.univ ms ks) (fun i ↦ (ms i).pow (ks i)) := by
    refine Function.hfunext rfl fun k₁ k₂ hk ↦ ?_
    cases hk
    simp only [powMetricOn, Finset.mem_univ, ↓reduceDIte]
    exact cast_metric_heq _ _
  rw [← chambertLoir_congr_heq μ hL_univ hm_univ, huniv]

end PowerScaling

/-! ### Part 3: Reduction to Algebraic Semipositive Model Metrics -/

section AlgebraicReduction

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

private lemma map_smul_cancel_of_pos {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℕ} (hc : 0 < c) (h : ((c : ℕ) : ℝ≥0∞) • μ = ((c : ℕ) : ℝ≥0∞) • ν) : μ = ν := by
  ext s hs
  have hs' := congrArg (fun m : Measure α ↦ m s) h
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hs'
  have hc0 : ((c : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hctop : ((c : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top c
  exact (ENNReal.mul_right_inj hc0 hctop).mp hs'

/-- Reduces the projection formula for all continuous semipositive metrics to the case of algebraic
semipositive model metrics, given pullback stability of algebraic semipositive model metrics. -/
theorem projection_formula_of_algebraicModel {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [IsSeparated (X ↘ Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ]
    {n : ℕ} (μX : ChambertLoirFamily K X n) (μY : ChambertLoirFamily K Y n)
    (hμX : IsChambertLoirMeasureFamily K n μX) (hμY : IsChambertLoirMeasureFamily K n μY)
    (hpb : ∀ {L : InvertibleSheaf X} {m : ContinuousMetric K L},
      IsAlgebraicSemipositiveModelMetric K m →
      IsAlgebraicSemipositiveModelMetric K (m.pullback φ))
    (halg : ∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)),
      (∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) →
      Measure.map (φ.berkovichMap K)
        (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
          (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) =
        ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
          (μX Ls ms : Measure (X.BerkovichAnalytification K)))
    (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    Measure.map (φ.berkovichMap K)
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
        (μX Ls ms : Measure (X.BerkovichAnalytification K)) := by
  have hμX' := (isChambertLoirMeasureFamily_def K n μX).mp hμX
  have hμY' := (isChambertLoirMeasureFamily_def K n μY).mp hμY
  have hmodel : ∀ (Ls' : Fin n → InvertibleSheaf X) (ms' : ∀ i, ContinuousMetric K (Ls' i)),
      (∀ i, IsSemipositiveModelMetric K (ms' i)) →
      Measure.map (φ.berkovichMap K)
        (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls' i))
          (fun i ↦ (ms' i).pullback φ) : Measure (Y.BerkovichAnalytification K)) =
        ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
          (μX Ls' ms' : Measure (X.BerkovichAnalytification K)) := by
    intro Ls' ms' hms'
    have hms'_ex : ∀ i, ∃ k : ℕ, 0 < k ∧ IsAlgebraicSemipositiveModelMetric K ((ms' i).pow k) :=
      fun i ↦ (isSemipositiveModelMetric_iff K (ms' i)).mp (hms' i)
    choose ks hks_pos hks_alg using hms'_ex
    have hprod_pos : 0 < ∏ i : Fin n, ks i := Finset.prod_pos fun i _ ↦ hks_pos i
    have hX_pow := hμX.pow_all Ls' ms'
      (fun i ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hms' i)) ks hks_pos
    have hY_pow := hμY.pow_all
      (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls' i))
      (fun i ↦ (ms' i).pullback φ)
      (fun i ↦ IsSemipositiveModelMetric.isContinuousSemipositive
        ((hms' i).pullback_of_algebraic φ hpb)) ks hks_pos
    have hY_iso :
        μY (fun i ↦ (InvertibleSheaf.pullback φ).obj ((Ls' i).npow (ks i)))
          (fun i ↦ ((ms' i).pow (ks i)).pullback φ) =
        μY (fun i ↦ ((InvertibleSheaf.pullback φ).obj (Ls' i)).npow (ks i))
          (fun i ↦ ((ms' i).pullback φ).pow (ks i)) := by
      have hm_eq : (fun i ↦ ((ms' i).pow (ks i)).pullback φ) =
          (fun i ↦ (((ms' i).pullback φ).pow (ks i)).ofIso
            (pullbackPowIso φ (Ls' i) (ks i)).symm) :=
        funext fun i ↦ pullback_pow_eq_ofIso φ (ms' i) (ks i)
      rw [hm_eq]
      exact hμY'.2.1 _ _ (fun i ↦ (pullbackPowIso φ (Ls' i) (ks i)).symm) _
    have hstep := halg (fun i ↦ (Ls' i).npow (ks i)) (fun i ↦ (ms' i).pow (ks i)) hks_alg
    rw [hY_iso, hY_pow, hX_pow] at hstep
    have hcoe_nsmul : ∀ {α : Type u} [MeasurableSpace α] (m : ℕ) (ν : FiniteMeasure α),
        ((m • ν : FiniteMeasure α) : Measure α) = ((m : ℕ) : ℝ≥0∞) • (ν : Measure α) := by
      intro α _ m ν
      induction m with
      | zero => simp
      | succ m ih =>
        rw [succ_nsmul]
        change ((m • ν : FiniteMeasure α) : Measure α) + (ν : Measure α) = _
        rw [ih, Nat.cast_succ, add_smul, one_smul]
    rw [hcoe_nsmul, hcoe_nsmul, Measure.map_smul, smul_comm] at hstep
    · exact map_smul_cancel_of_pos hprod_pos hstep
    · exact (φ.berkovichMap K).continuous.measurable.aemeasurable
  have hseq_exists : ∀ i : Fin n, ∃ seq : ℕ → ContinuousMetric K (Ls i),
      (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
      Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
    fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
  choose seq hseq_model hseq_tend using hseq_exists
  have hseq_csp : ∀ i j, IsContinuousSemipositive K (seq i j) :=
    fun i j ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hseq_model i j)
  have hseq_pb_csp : ∀ i j, IsContinuousSemipositive K ((seq i j).pullback φ) :=
    fun i j ↦ IsSemipositiveModelMetric.isContinuousSemipositive
      ((hseq_model i j).pullback_of_algebraic φ hpb)
  have hms_pb_csp : ∀ i, IsContinuousSemipositive K ((ms i).pullback φ) :=
    fun i ↦ _root_.AlgebraicGeometry.IsContinuousSemipositive.pullback_of_algebraic φ hpb
      (hms i)
  have hseq_pb_tend : ∀ i,
      Tendsto (fun j ↦ ((seq i j).pullback φ).metricDist ((ms i).pullback φ)) atTop (𝓝 0) :=
    fun i ↦ squeeze_zero (fun j ↦ ContinuousMetric.metricDist_nonneg _ _)
      (fun j ↦ metricDist_pullback_le φ (seq i j) (ms i)) (hseq_tend i)
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  have hregX : (μX Ls ms : Measure (X.BerkovichAnalytification K)).Regular :=
    hμX'.2.2.2.2.2.2.2 Ls ms hms
  have hregY : (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
      (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)).Regular :=
    hμY'.2.2.2.2.2.2.2 _ _ hms_pb_csp
  let _ : (Measure.map (φ.berkovichMap K)
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K))).Regular :=
    measure_regular_map_of_continuous (φ.berkovichMap K).continuous
  let _ : (((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
      (μX Ls ms : Measure (X.BerkovichAnalytification K))).Regular :=
    Measure.Regular.smul (ENNReal.natCast_ne_top _)
  refine measure_eq_of_testAgainstNN_eq fun f ↦ ?_
  let fY : BoundedContinuousFunction (Y.BerkovichAnalytification K) ℝ≥0 :=
    f.compContinuous (φ.berkovichMap K)
  have hlimY := hμY'.2.2.2.2.2.1
    (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
    (fun i j ↦ (seq i j).pullback φ) (fun i ↦ (ms i).pullback φ)
    hseq_pb_csp hms_pb_csp hseq_pb_tend fY
  have hlimX := hμX'.2.2.2.2.2.1 Ls seq ms hseq_csp hms hseq_tend f
  have hlimX_mul : Tendsto (fun j ↦ ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0) *
      (μX Ls (fun i ↦ seq i j)).testAgainstNN f) atTop
      (𝓝 (((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0) *
        (μX Ls ms).testAgainstNN f)) :=
    hlimX.const_mul _
  have hmeas_f : Measurable (fun x : X.BerkovichAnalytification K ↦ (f x : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have heq_seq : ∀ j : ℕ,
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (seq i j).pullback φ)).testAgainstNN fY =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0) *
        (μX Ls (fun i ↦ seq i j)).testAgainstNN f := fun j ↦ by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_mul, FiniteMeasure.testAgainstNN_coe_eq, FiniteMeasure.testAgainstNN_coe_eq,
      ENNReal.coe_natCast, ← smul_eq_mul, ← lintegral_smul_measure,
      ← hmodel Ls (fun i ↦ seq i j) (fun i ↦ hseq_model i j),
      lintegral_map hmeas_f (φ.berkovichMap K).continuous.measurable]
    rfl
  have hlim_eq :
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ)).testAgainstNN fY =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0) *
        (μX Ls ms).testAgainstNN f :=
    tendsto_nhds_unique (hlimY.congr heq_seq) hlimX_mul
  rw [lintegral_map hmeas_f (φ.berkovichMap K).continuous.measurable, lintegral_smul_measure]
  change ∫⁻ y, (fY y : ℝ≥0∞) ∂_ = _
  rw [← FiniteMeasure.testAgainstNN_coe_eq, ← FiniteMeasure.testAgainstNN_coe_eq, hlim_eq,
    ENNReal.coe_mul, ENNReal.coe_natCast, smul_eq_mul]

end AlgebraicReduction

/-! ### Part 4: Dimension-Zero Projection Formula -/

section DimensionZero

/-- For an integral finite-type `K`-scheme of dimension `0` over a complete ultrametric
nontrivially normed field `K`, the Berkovich analytification `X^{\mathrm{an}}` is a subsingleton. -/
theorem subsingleton_berkovichAnalytification_of_varietyDim_eq_zero (K : Type u)
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (h0 : X.varietyDim K = 0) :
    Subsingleton (X.BerkovichAnalytification K) := by
  have hsubX : Subsingleton X := (Scheme.varietyDim_eq_zero_iff_subsingleton K).mp h0
  refine ⟨fun p q ↦ ?_⟩
  have hpt : p.point = q.point := Subsingleton.elim p.point q.point
  refine Scheme.BerkovichAnalytification.ext hpt fun a ↦ ?_
  have hclosed : IsClosed ({p.point} : Set X) := by
    rw [show ({p.point} : Set X) = Set.univ from Set.eq_univ_of_forall fun z ↦
      Subsingleton.elim z p.point]
    exact isClosed_univ
  have hfin : FiniteDimensional K (X.residueField p.point) :=
    Scheme.finiteDimensional_residueField_of_isClosed K hclosed
  have halg : Algebra.IsAlgebraic K (X.residueField p.point) := Algebra.IsAlgebraic.of_finite K _
  have halg_map : ∀ c : K, algebraMap K (X.residueField p.point) c =
      X.residueFieldFromBase K p.point c := fun c ↦ by
    rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X p.point, Algebra.compHom_algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
    rfl
  let mkAbs : ∀ r : X.BerkovichAnalytification K, r.point = p.point →
      AbsoluteValue (X.residueField p.point) ℝ := fun r hr ↦
    { toFun := fun x ↦ r.seminorm ((X.residueFieldCongr hr.symm).hom x)
      map_mul' := fun x y ↦ by rw [map_mul, map_mul]
      nonneg' := fun x ↦ apply_nonneg r.seminorm _
      eq_zero' := fun x ↦ by
        rw [r.seminorm_eq_zero_iff]
        exact ⟨fun h ↦ by
          have := congrArg (X.residueFieldCongr hr.symm).inv h
          simpa using this, fun h ↦ by rw [h, map_zero]⟩
      add_le' := fun x y ↦ by rw [map_add]; exact map_add_le_add r.seminorm _ _ }
  have hp_ext : ∀ c : K, mkAbs p rfl (algebraMap K (X.residueField p.point) c) = ‖c‖ := fun c ↦ by
    simp only [mkAbs, AbsoluteValue.coe_mk, MulHom.coe_mk, Scheme.residueFieldCongr_refl,
      Iso.refl_hom, CommRingCat.hom_id, RingHom.id_apply, halg_map]
    exact p.extends_norm c
  have hq_ext : ∀ c : K, mkAbs q hpt.symm (algebraMap K (X.residueField p.point) c) = ‖c‖ := by
    intro c
    simp only [mkAbs, AbsoluteValue.coe_mk, MulHom.coe_mk, halg_map]
    have hcongr_gen : ∀ {x y : X} (h : x = y),
        (X.residueFieldCongr h).hom (X.residueFieldFromBase K x c) =
          X.residueFieldFromBase K y c := by
      rintro x _ rfl; simp
    have hsymm : (X.residueFieldCongr hpt.symm.symm).hom = (X.residueFieldCongr hpt).hom := rfl
    rw [hsymm, hcongr_gen hpt]
    exact q.extends_norm c
  have hp_spec := spectralNorm_unique_field_norm_ext (K := K) (L := X.residueField p.point)
    (f := mkAbs p rfl) hp_ext a
  have hq_spec := spectralNorm_unique_field_norm_ext (K := K) (L := X.residueField p.point)
    (f := mkAbs q hpt.symm) hq_ext a
  have h1 : p.seminorm a = mkAbs p rfl a := by
    simp [mkAbs]
  have h2 : q.seminorm ((X.residueFieldCongr hpt).hom a) = mkAbs q hpt.symm a := rfl
  rw [h1, h2, hp_spec, hq_spec]

private lemma snapperIntersection_zero_eq_finrank_functionField (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (h0 : X.varietyDim K = 0)
    (Ls : Fin 0 → InvertibleSheaf X) :
    snapperIntersection K 0 Ls = (Module.finrank K X.functionField : ℤ) := by
  have hsubX : Subsingleton X := (Scheme.varietyDim_eq_zero_iff_subsingleton K).mp h0
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim z (genericPoint X) ▸ hxU
  have htop_aff : IsAffineOpen (⊤ : X.Opens) := hUtop ▸ hU
  let _ : IsAffine (⊤ : X.Opens).toScheme := htop_aff
  let _ : IsAffine X := IsAffine.of_isIso X.topIso.inv
  have hsub_spec : Subsingleton (PrimeSpectrum Γ(X, ⊤)) :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso X.isoSpec)).surjective.subsingleton
  have hfieldΓ : IsField Γ(X, ⊤) := by
    refine ⟨exists_pair_ne Γ(X, ⊤), mul_comm, fun {a} ha ↦ ?_⟩
    by_contra hnu
    obtain ⟨𝔪, h𝔪_max, ha𝔪⟩ := Ideal.exists_le_maximal (Ideal.span {a})
      (Ideal.span_singleton_ne_top (isUnit_iff_exists_inv.not.mpr hnu))
    have hbot_prime : (⊥ : Ideal Γ(X, ⊤)).IsPrime := Ideal.isPrime_bot
    have heq_p : (⟨𝔪, h𝔪_max.isPrime⟩ : PrimeSpectrum Γ(X, ⊤)) = ⟨⊥, hbot_prime⟩ :=
      Subsingleton.elim _ _
    have h𝔪_bot : 𝔪 = ⊥ := congrArg PrimeSpectrum.asIdeal heq_p
    exact ha (by simpa [h𝔪_bot] using ha𝔪 (Ideal.subset_span (Set.mem_singleton a)))
  let _ : Field Γ(X, ⊤) := hfieldΓ.toField
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let _ : Algebra K Γ(X, ⊤) :=
    ((X.baseRingToStructurePresheaf K).app (.op ⊤)).hom.toAlgebra
  have hbij : Function.Bijective (X.germToFunctionField ⊤).hom := by
    have hinj : Function.Injective (X.germToFunctionField ⊤).hom := RingHom.injective _
    refine ⟨hinj, fun y ↦ ?_⟩
    have hloc : IsFractionRing Γ(X, ⊤) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X ⊤ htop_aff
    obtain ⟨⟨a, s⟩, hsy⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, ⊤)) y
    have hs0 : (s : Γ(X, ⊤)) ≠ 0 := nonZeroDivisors.ne_zero s.2
    refine ⟨a * (s : Γ(X, ⊤))⁻¹, ?_⟩
    have halg : (X.germToFunctionField ⊤).hom = algebraMap Γ(X, ⊤) X.functionField := rfl
    rw [halg, map_mul, map_inv₀]
    have hsy' : y * algebraMap Γ(X, ⊤) X.functionField s = algebraMap Γ(X, ⊤) X.functionField a :=
      hsy
    have hs_ne : algebraMap Γ(X, ⊤) X.functionField s ≠ 0 := by
      rw [← halg]; exact (map_ne_zero _).mpr hs0
    rw [← hsy', mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
  let eAlg : Γ(X, ⊤) ≃ₐ[K] X.functionField :=
    AlgEquiv.ofBijective
      { toRingHom := (X.germToFunctionField ⊤).hom
        commutes' := fun c ↦ by
          change X.germToFunctionField ⊤ ((X.baseRingToStructurePresheaf K).app (.op ⊤) c) =
            algebraMap K X.functionField c
          rw [Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply,
            CommRingCat.ofHom_apply,
            show (Opens.leTop (Opposite.unop (Opposite.op (⊤ : X.Opens)))).op = 𝟙 _ from rfl,
            X.presheaf.map_id,
            Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
            Scheme.baseRingToFunctionField_apply]
          rfl } hbij
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp [Finset.eq_empty_of_isEmpty]
  rw [snapperIntersection_def, huniv]
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty,
    LineBundleClass.eulerCharThrough_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_def]
  rw [← LineBundleClass.mk_trivial, LineBundleClass.lift_mk]
  have hfin : Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) =
      Module.finrank K X.functionField := by
    let eqH : Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0 ≃ₗ[K] X.functionField :=
      ((Scheme.Modules.trivialCohomologyBaseLinearEquiv K X 0).trans
        ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K X _).trans
          (Scheme.Modules.structureSheafSectionsBaseLinearEquiv K X))).trans
        eAlg.toLinearEquiv
    exact eqH.finrank_eq
  exact_mod_cast hfin

/-- The Gubler–Chambert–Loir projection formula in dimension `0`. -/
theorem projection_formula_of_varietyDim_eq_zero (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ]
    (hX0 : X.varietyDim K = 0) (hY0 : Y.varietyDim K = 0)
    (μX : ChambertLoirFamily K X 0) (μY : ChambertLoirFamily K Y 0)
    (hμX : IsChambertLoirMeasureFamily K 0 μX) (hμY : IsChambertLoirMeasureFamily K 0 μY)
    (Ls : Fin 0 → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)) :
    Measure.map (φ.berkovichMap K)
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
        (μX Ls ms : Measure (X.BerkovichAnalytification K)) := by
  have hsubX : Subsingleton (X.BerkovichAnalytification K) :=
    subsingleton_berkovichAnalytification_of_varietyDim_eq_zero K hX0
  have hμX' := (isChambertLoirMeasureFamily_def K 0 μX).mp hμX
  have hμY' := (isChambertLoirMeasureFamily_def K 0 μY).mp hμY
  have hmassX := hμX'.2.2.2.1 Ls ms (fun i ↦ Fin.elim0 i)
  have hmassY := hμY'.2.2.2.1 (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
    (fun i ↦ (ms i).pullback φ) (fun i ↦ Fin.elim0 i)
  rw [snapperIntersection_zero_eq_finrank_functionField K hX0] at hmassX
  rw [snapperIntersection_zero_eq_finrank_functionField K hY0] at hmassY
  have htower : Module.finrank K Y.functionField =
      SchemeWeilDivisor.functionFieldDegree φ * Module.finrank K X.functionField := by
    let _ : Algebra K φ.functionFieldMap.hom.fieldRange :=
      (φ.functionFieldMap.hom.rangeRestrictField.comp (algebraMap K X.functionField)).toAlgebra
    let _ : IsScalarTower K φ.functionFieldMap.hom.fieldRange Y.functionField :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (φ.functionFieldMap_algebraMap K c).symm
    let eRange : X.functionField ≃ₐ[K] φ.functionFieldMap.hom.fieldRange :=
      AlgEquiv.ofBijective
        { toRingHom := φ.functionFieldMap.hom.rangeRestrictField
          commutes' := fun _ ↦ rfl }
        ⟨fun a b h ↦ φ.functionFieldMap.hom.injective (congrArg Subtype.val h),
          fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    have hfin_range : Module.finrank K φ.functionFieldMap.hom.fieldRange =
        Module.finrank K X.functionField := eRange.symm.toLinearEquiv.finrank_eq
    have hmul := Module.finrank_mul_finrank K φ.functionFieldMap.hom.fieldRange Y.functionField
    rw [hfin_range, ← SchemeWeilDivisor.functionFieldDegree_def φ, mul_comm] at hmul
    exact hmul.symm
  have huniv_eq :
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) Set.univ =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) *
        (μX Ls ms : Measure (X.BerkovichAnalytification K)) Set.univ := by
    have hY_fin : (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) Set.univ ≠ ∞ :=
      measure_ne_top _ _
    have hX_fin : (μX Ls ms : Measure (X.BerkovichAnalytification K)) Set.univ ≠ ∞ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hY_fin, ← ENNReal.ofReal_toReal hX_fin,
      ← Measure.real_def, ← Measure.real_def, hmassX, hmassY, htower,
      Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  ext s hs
  by_cases hsne : s.Nonempty
  · obtain ⟨x, hx⟩ := hsne
    have hsuniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
    rw [hsuniv, Measure.map_apply (φ.berkovichMap K).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, huniv_eq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hsne]
    simp

end DimensionZero

end AlgebraicGeometry
