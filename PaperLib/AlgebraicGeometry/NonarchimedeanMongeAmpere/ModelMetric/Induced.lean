module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Basic
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel

/-!
# Model-Induced Continuous Metrics

Defines `IsInducedByModel` for a proper flat model `(𝒳, j)` with an invertible sheaf `ℒ` and
generic-fiber identification `e : j^* ℒ ≅ L`, and establishes local-frame characterization,
uniqueness, and closure under isomorphism, trivial metrics, tensor products, powers, and
`log ‖a‖` twists.

## Main declarations

- `AlgebraicGeometry.IsInducedByModel`, `isInducedByModel_def`, `isInducedByModel_iff`:
  model-induced metric criterion on a proper flat model.
- `AlgebraicGeometry.isInducedByModel_of_exists`, `eq_of_isInducedByModel`: local-frame
  criterion and uniqueness of model-induced metrics.
- `AlgebraicGeometry.IsInducedByModel.ofIso`, `IsInducedByModel.trivialMetric`,
  `IsInducedByModel.tensorProduct`, `IsInducedByModel.pow`,
  `IsInducedByModel.twist_const_log_norm`: functorial and monoidal closure of model-induced
  metrics.
- `AlgebraicGeometry.ModelMetric.pullbackTrivialIso`,
  `AlgebraicGeometry.ModelMetric.pullbackTensorIso`: canonical monoidal pullback isomorphisms for
  trivial and tensor-product invertible sheaves.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal TensorProduct

namespace AlgebraicGeometry

open ModelMetric

section InducedModelMetrics

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- A continuous metric `m` on `L` is **induced by the model `(𝒳, ℒ, e)`** if every local section
`s` of `ℒ` nonvanishing at the reduction center `reductionCenter h𝒳 p` pulls back via `e` to a
section of `L` with `m`-norm `1` at `p`. -/
def IsInducedByModel {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    {L : InvertibleSheaf X} (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    (m : ContinuousMetric K L) : Prop :=
  ∀ (p : X.BerkovichAnalytification K) (𝒰 : 𝒳.Opens) (s : Γ(ℒ.obj, 𝒰)),
    reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus s →
    m.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) p = 1

/-- Definitional unfolding of `IsInducedByModel`. -/
theorem isInducedByModel_def {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    {L : InvertibleSheaf X} (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    (m : ContinuousMetric K L) :
    IsInducedByModel h𝒳 ℒ e m =
      ∀ (p : X.BerkovichAnalytification K) (𝒰 : 𝒳.Opens) (s : Γ(ℒ.obj, 𝒰)),
        reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus s →
        m.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) p = 1 := by rfl

/-- Characterization of `IsInducedByModel` in terms of unit norms on pulled-back local sections
nonvanishing at reduction centers. -/
@[grind =]
theorem isInducedByModel_iff {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    {L : InvertibleSheaf X} (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    (m : ContinuousMetric K L) :
    IsInducedByModel h𝒳 ℒ e m ↔
      ∀ (p : X.BerkovichAnalytification K) (𝒰 : 𝒳.Opens) (s : Γ(ℒ.obj, 𝒰)),
        reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus s →
        m.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) p = 1 := by rfl

/-- Checking unit norm on a single local generator of `ℒ` at each `reductionCenter h𝒳 p` suffices
to prove `IsInducedByModel h𝒳 ℒ e m`. -/
theorem isInducedByModel_of_exists {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ℒ : InvertibleSheaf 𝒳)
    {L : InvertibleSheaf X} (e : (InvertibleSheaf.pullback j).obj ℒ ≅ L)
    (m : ContinuousMetric K L)
    (h : ∀ p : X.BerkovichAnalytification K, ∃ (𝒰 : 𝒳.Opens) (s₀ : Γ(ℒ.obj, 𝒰)),
      reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus s₀ ∧
      m.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s₀)) p = 1) :
    IsInducedByModel h𝒳 ℒ e m := by
  intro p 𝒰 s hs
  obtain ⟨𝒰₀, s₀, hs₀, hnorm₀⟩ := h p
  let 𝒲 : 𝒳.Opens := (ℒ.obj.nonvanishingLocus s) ⊓ (ℒ.obj.nonvanishingLocus s₀)
  have hx𝒲 : reductionCenter h𝒳 p ∈ 𝒲 := ⟨hs, hs₀⟩
  have h𝒲𝒰 : 𝒲 ≤ 𝒰 := inf_le_left.trans (ℒ.obj.nonvanishingLocus_le s)
  have h𝒲𝒰₀ : 𝒲 ≤ 𝒰₀ := inf_le_right.trans (ℒ.obj.nonvanishingLocus_le s₀)
  have hle_nv : 𝒲 ≤ ℒ.obj.nonvanishingLocus
      (ℒ.obj.presheaf.map (homOfLE h𝒲𝒰₀).op s₀) := by
    intro y hy; rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hy, hy.2⟩
  obtain ⟨u, hu⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hle_nv
    (ℒ.obj.presheaf.map (homOfLE h𝒲𝒰).op s)
  dsimp only at hu
  have hu_basic : reductionCenter h𝒳 p ∈ 𝒳.basicOpen u := by
    have hmem : reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus
        (u • ℒ.obj.presheaf.map (homOfLE h𝒲𝒰₀).op s₀) := by
      rw [hu, Scheme.Modules.nonvanishingLocus_map]; exact ⟨hx𝒲, hs⟩
    rw [Scheme.Modules.nonvanishingLocus_smul] at hmem
    exact hmem.1
  have hp𝒲 : p.point ∈ j ⁻¹ᵁ 𝒲 := mem_of_reductionCenter_mem h𝒳 hx𝒲
  have hpb := congrArg (fun t ↦ e.hom.hom.app (j ⁻¹ᵁ 𝒲) (j.pullbackSections ℒ.obj 𝒲 t)) hu
  rw [map_smulₛₗ] at hpb
  have hsmul : e.hom.hom.app (j ⁻¹ᵁ 𝒲)
      (j.app 𝒲 u • j.pullbackSections ℒ.obj 𝒲 (ℒ.obj.presheaf.map (homOfLE h𝒲𝒰₀).op s₀)) =
      j.app 𝒲 u • e.hom.hom.app (j ⁻¹ᵁ 𝒲)
        (j.pullbackSections ℒ.obj 𝒲 (ℒ.obj.presheaf.map (homOfLE h𝒲𝒰₀).op s₀)) :=
    Scheme.Modules.Hom.app_smul e.hom.hom (j.app 𝒲 u) _
  rw [hsmul, ← Scheme.Hom.pullbackSections_restrict j ℒ.obj 𝒰₀ (homOfLE h𝒲𝒰₀) s₀,
    ← Scheme.Hom.pullbackSections_restrict j ℒ.obj 𝒰 (homOfLE h𝒲𝒰) s] at hpb
  have hle1 : j ⁻¹ᵁ 𝒲 ≤ j ⁻¹ᵁ 𝒰 := Set.preimage_mono h𝒲𝒰
  have hle0 : j ⁻¹ᵁ 𝒲 ≤ j ⁻¹ᵁ 𝒰₀ := Set.preimage_mono h𝒲𝒰₀
  let s_pb : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ.obj 𝒰 s
  let s₀_pb : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ 𝒰₀) :=
    j.pullbackSections ℒ.obj 𝒰₀ s₀
  have hnat₁ : e.hom.hom.app (j ⁻¹ᵁ 𝒲)
      (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
        ((Opens.map j.base).map (homOfLE h𝒲𝒰)).op s_pb) =
      L.obj.presheaf.map (homOfLE hle1).op (e.hom.hom.app (j ⁻¹ᵁ 𝒰) s_pb) :=
    e.hom.hom.mapPresheaf.naturality_apply ((Opens.map j.base).map (homOfLE h𝒲𝒰)).op s_pb
  have hnat₀ : e.hom.hom.app (j ⁻¹ᵁ 𝒲)
      (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
        ((Opens.map j.base).map (homOfLE h𝒲𝒰₀)).op s₀_pb) =
      L.obj.presheaf.map (homOfLE hle0).op (e.hom.hom.app (j ⁻¹ᵁ 𝒰₀) s₀_pb) :=
    e.hom.hom.mapPresheaf.naturality_apply ((Opens.map j.base).map (homOfLE h𝒲𝒰₀)).op s₀_pb
  have hpb' : j.app 𝒲 u • e.hom.hom.app (j ⁻¹ᵁ 𝒲)
      (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
        ((Opens.map j.base).map (homOfLE h𝒲𝒰₀)).op s₀_pb) =
      e.hom.hom.app (j ⁻¹ᵁ 𝒲)
        (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
          ((Opens.map j.base).map (homOfLE h𝒲𝒰)).op s_pb) := hpb
  change m.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) s_pb) p = 1
  rw [← m.norm_res hle1 _ p hp𝒲, ← hnat₁, ← hpb', m.norm_smul,
    hnat₀, m.norm_res hle0 _ p hp𝒲, evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter
      h𝒳 p u hu_basic, one_mul]
  exact hnorm₀

/-- Uniqueness of the continuous metric induced by a model `(𝒳, ℒ, e)`. -/
theorem eq_of_isInducedByModel {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L}
    {m₁ m₂ : ContinuousMetric K L}
    (h₁ : IsInducedByModel h𝒳 ℒ e m₁) (h₂ : IsInducedByModel h𝒳 ℒ e m₂) :
    m₁ = m₂ := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨𝒰, t, hx𝒰⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj (reductionCenter h𝒳 p)
  let s := Scheme.Modules.trivializationGenerator ℒ.obj t
  have hs : reductionCenter h𝒳 p ∈ ℒ.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hx𝒰
  have h1 : m₁.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) p = 1 :=
    h₁ p 𝒰 s hs
  have h2 : m₂.norm (j ⁻¹ᵁ 𝒰) (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) p = 1 :=
    h₂ p 𝒰 s hs
  have hnv : p.point ∈ L.obj.nonvanishingLocus
      (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s)) :=
    m₁.norm_pos_iff.mp (h1.symm ▸ zero_lt_one)
  exact ⟨j ⁻¹ᵁ 𝒰, _, hnv, h1.trans h2.symm⟩

/-- Transporting a model-induced metric along an invertible-sheaf isomorphism `e' : L ≅ L'` yields
the metric induced by the same model with generic-fiber identification `e ≪≫ e'`. -/
theorem IsInducedByModel.ofIso {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ : InvertibleSheaf 𝒳}
    {L L' : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ e m) (e' : L ≅ L') :
    IsInducedByModel h𝒳 ℒ (e ≪≫ e') (m.ofIso e') := by
  intro p 𝒰 s hs
  rw [ContinuousMetric.ofIso_norm]
  have hc : e'.inv.hom.app (j ⁻¹ᵁ 𝒰) ((e ≪≫ e').hom.hom.app (j ⁻¹ᵁ 𝒰)
      (j.pullbackSections ℒ.obj 𝒰 s)) = e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s) := by
    change e'.inv.hom.app (j ⁻¹ᵁ 𝒰) (e'.hom.hom.app (j ⁻¹ᵁ 𝒰)
      (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s))) = _
    exact app_hom_inv_self ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e')
      (j ⁻¹ᵁ 𝒰) _
  rw [hc]
  exact hm p 𝒰 s hs

namespace ModelMetric

/-- Canonical isomorphism `j^* 𝒪_𝒳 ≅ 𝒪_X` for the pullback of the trivial invertible sheaf along
a scheme morphism `j : X ⟶ 𝒳`. -/
noncomputable def pullbackTrivialIso {X 𝒳 : Scheme.{u}} (j : X ⟶ 𝒳) :
    (InvertibleSheaf.pullback j).obj (InvertibleSheaf.trivial 𝒳) ≅ InvertibleSheaf.trivial X :=
  invIsoMk ((Scheme.Modules.pullback j).mapIso (InvertibleSheaf.trivialObjIsoUnit 𝒳) ≪≫
    Scheme.Modules.pullbackObjUnitIso j ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm)

/-- Canonical monoidal isomorphism `j^* (ℒ₁ ⊗ ℒ₂) ≅ j^* ℒ₁ ⊗ j^* ℒ₂` for the pullback of a tensor
product of invertible sheaves along a scheme morphism `j : X ⟶ 𝒳`. -/
noncomputable def pullbackTensorIso {X 𝒳 : Scheme.{u}} (j : X ⟶ 𝒳)
    (ℒ₁ ℒ₂ : InvertibleSheaf 𝒳) :
    (InvertibleSheaf.pullback j).obj (ℒ₁.tensorProduct ℒ₂) ≅
      ((InvertibleSheaf.pullback j).obj ℒ₁).tensorProduct ((InvertibleSheaf.pullback j).obj ℒ₂) :=
  invIsoMk ((Scheme.Modules.pullback j).mapIso (ContinuousMetric.tensorObjIso ℒ₁ ℒ₂) ≪≫
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) ℒ₁.obj ℒ₂.obj) ≪≫
    (ContinuousMetric.tensorObjIso
      ((InvertibleSheaf.pullback j).obj ℒ₁) ((InvertibleSheaf.pullback j).obj ℒ₂)).symm)

/-- `pullbackTrivialIso j` sends the pullback of `trivialOneSection 𝒰` to
`trivialOneSection (j ⁻¹ᵁ 𝒰)`. -/
@[simp, grind =]
lemma pullbackTrivialIso_hom_pullbackSections_trivialOneSection {X 𝒳 : Scheme.{u}}
    (j : X ⟶ 𝒳) (𝒰 : 𝒳.Opens) :
    (pullbackTrivialIso j).hom.hom.app (j ⁻¹ᵁ 𝒰)
        (j.pullbackSections (InvertibleSheaf.trivial 𝒳).obj 𝒰 (trivialOneSection 𝒰)) =
      trivialOneSection (j ⁻¹ᵁ 𝒰) := by
  change (InvertibleSheaf.trivialObjIsoUnit X).inv.app (j ⁻¹ᵁ 𝒰)
    ((Scheme.Modules.pullbackObjUnitIso j).hom.app (j ⁻¹ᵁ 𝒰)
      (((Scheme.Modules.pullback j).map (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom).app (j ⁻¹ᵁ 𝒰)
        (j.pullbackSections (InvertibleSheaf.trivial 𝒳).obj 𝒰 (trivialOneSection 𝒰)))) = _
  rw [Scheme.Hom.pullbackSections_naturality]
  have hc : (InvertibleSheaf.trivialObjIsoUnit 𝒳).hom.app 𝒰 (trivialOneSection 𝒰) =
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor 𝒰) (1 : Γ(𝒳, 𝒰)) :=
    app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit 𝒳) 𝒰 _
  rw [hc, Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε, map_one]
  rfl

/-- `pullbackTensorIso j ℒ₁ ℒ₂` sends the pullback of `tensorSection 𝒰 s₁ s₂` to the tensor
product of the pulled-back sections. -/
@[simp, grind =]
lemma pullbackTensorIso_hom_pullbackSections_tensorSection {X 𝒳 : Scheme.{u}}
    (j : X ⟶ 𝒳) (ℒ₁ ℒ₂ : InvertibleSheaf 𝒳) (𝒰 : 𝒳.Opens)
    (s₁ : Γ(ℒ₁.obj, 𝒰)) (s₂ : Γ(ℒ₂.obj, 𝒰)) :
    (pullbackTensorIso j ℒ₁ ℒ₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
        (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰
          (ContinuousMetric.tensorSection 𝒰 s₁ s₂)) =
      ContinuousMetric.tensorSection (j ⁻¹ᵁ 𝒰)
        (show Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) from
          j.pullbackSections ℒ₁.obj 𝒰 s₁)
        (show Γ(((InvertibleSheaf.pullback j).obj ℒ₂).obj, j ⁻¹ᵁ 𝒰) from
          j.pullbackSections ℒ₂.obj 𝒰 s₂) := by
  change (ContinuousMetric.tensorObjIso ((InvertibleSheaf.pullback j).obj ℒ₁)
      ((InvertibleSheaf.pullback j).obj ℒ₂)).inv.app (j ⁻¹ᵁ 𝒰)
    ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) ℒ₁.obj ℒ₂.obj).app (j ⁻¹ᵁ 𝒰)
      (((Scheme.Modules.pullback j).map (ContinuousMetric.tensorObjIso ℒ₁ ℒ₂).hom).app (j ⁻¹ᵁ 𝒰)
        (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰
          (ContinuousMetric.tensorSection 𝒰 s₁ s₂)))) = _
  rw [Scheme.Hom.pullbackSections_naturality, tensorObjIso_hom_tensorSection,
    Scheme.Hom.δ_app_pullbackSections_μ, ContinuousMetric.tensorSection_eq_μ]
  rfl

end ModelMetric

/-- On any proper flat model `𝒳` of `X`, the trivial metric on `𝒪_X` is induced by the trivial
invertible sheaf `𝒪_𝒳`. -/
theorem IsInducedByModel.trivialMetric {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    ∃ e : (InvertibleSheaf.pullback j).obj (InvertibleSheaf.trivial 𝒳) ≅ InvertibleSheaf.trivial X,
      IsInducedByModel h𝒳 (InvertibleSheaf.trivial 𝒳) e (ContinuousMetric.trivialMetric K X) := by
  refine ⟨pullbackTrivialIso j, isInducedByModel_of_exists h𝒳 _ _ _ fun p ↦ ?_⟩
  refine ⟨⊤, trivialOneSection ⊤, trivialOneSection_nonvanishing ⊤ trivial, ?_⟩
  rw [pullbackTrivialIso_hom_pullbackSections_trivialOneSection]
  exact trivialMetric_norm_trivialOneSection (j ⁻¹ᵁ ⊤) trivial

/-- The tensor product of two continuous metrics induced by invertible sheaves `ℒ₁` and `ℒ₂` on
the same proper flat model `𝒳` is induced by `ℒ₁ ⊗ ℒ₂`. -/
theorem IsInducedByModel.tensorProduct {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {L₁ L₂ : InvertibleSheaf X}
    {e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L₁}
    {e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L₂}
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsInducedByModel h𝒳 ℒ₁ e₁ m₁) (hm₂ : IsInducedByModel h𝒳 ℒ₂ e₂ m₂) :
    ∃ e : (InvertibleSheaf.pullback j).obj (ℒ₁.tensorProduct ℒ₂) ≅ L₁.tensorProduct L₂,
      IsInducedByModel h𝒳 (ℒ₁.tensorProduct ℒ₂) e (m₁.tensorProduct m₂) := by
  let e := pullbackTensorIso j ℒ₁ ℒ₂ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight e₂
  refine ⟨e, isInducedByModel_of_exists h𝒳 _ _ _ fun p ↦ ?_⟩
  obtain ⟨𝒰, s₁, s₂, h₁, h₂⟩ := exists_localFramePair ℒ₁ ℒ₂ (reductionCenter h𝒳 p)
  refine ⟨𝒰, ContinuousMetric.tensorSection 𝒰 s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem h₁ h₂, ?_⟩
  let t₁ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ₁.obj 𝒰 s₁
  let t₂ : Γ(((InvertibleSheaf.pullback j).obj ℒ₂).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ₂.obj 𝒰 s₂
  have hsec : e.hom.hom.app (j ⁻¹ᵁ 𝒰)
      (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰 (ContinuousMetric.tensorSection 𝒰 s₁ s₂)) =
      ContinuousMetric.tensorSection (j ⁻¹ᵁ 𝒰)
        (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) t₁) (e₂.hom.hom.app (j ⁻¹ᵁ 𝒰) t₂) := by
    change (tensorCongrRight e₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
      ((tensorCongrLeft e₁).hom.hom.app (j ⁻¹ᵁ 𝒰)
        ((pullbackTensorIso j ℒ₁ ℒ₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
          (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰
            (ContinuousMetric.tensorSection 𝒰 s₁ s₂)))) = _
    rw [pullbackTensorIso_hom_pullbackSections_tensorSection,
      tensorCongrLeft_hom_tensorSection, tensorCongrRight_hom_tensorSection]
  rw [hsec, ContinuousMetric.tensorProduct_norm_tensorSection, hm₁ p 𝒰 s₁ h₁, hm₂ p 𝒰 s₂ h₂,
    one_mul]

/-- Every `ℕ`-tensor power of a metric induced by `(𝒳, ℒ, e)` is induced by `ℒ^{\otimes n}` on the
same model `𝒳`. -/
theorem IsInducedByModel.pow {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ e m) (n : ℕ) :
    ∃ e_n : (InvertibleSheaf.pullback j).obj (ℒ.npow n) ≅ L.npow n,
      IsInducedByModel h𝒳 (ℒ.npow n) e_n (m.pow n) := by
  induction n with
  | zero => exact IsInducedByModel.trivialMetric h𝒳
  | succ n ih =>
    obtain ⟨e_n, hm_n⟩ := ih
    exact IsInducedByModel.tensorProduct hm_n hm

/-- Twisting a model-induced metric by the constant `Real.log ‖(a : K)‖` for `a : Kˣ` rescales the
generic-fiber identification `e` on the same model `(𝒳, ℒ)`. -/
theorem IsInducedByModel.twist_const_log_norm {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ e m) (a : Kˣ) :
    ∃ e' : (InvertibleSheaf.pullback j).obj ℒ ≅ L,
      IsInducedByModel h𝒳 ℒ e' (m.twist (ContinuousMap.const _ (Real.log ‖(a : K)‖))) := by
  refine ⟨e ≪≫ scalarIso a L, fun p 𝒰 s hs ↦ ?_⟩
  rw [ContinuousMetric.twist_norm, ContinuousMap.const_apply]
  change Real.exp (-Real.log ‖(a : K)‖) *
    m.norm (j ⁻¹ᵁ 𝒰) ((scalarIso a L).hom.hom.app (j ⁻¹ᵁ 𝒰)
      (e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ.obj 𝒰 s))) p = 1
  rw [scalarIso_norm, hm p 𝒰 s hs, mul_one, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr a.ne_zero),
    inv_mul_cancel₀ (norm_pos_iff.mpr a.ne_zero).ne']

end InducedModelMetrics

end AlgebraicGeometry
