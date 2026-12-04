module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Basic
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.ModelFunction

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Evaluation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.IdealGluing
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Localization
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.NagataModel

/-!
# `ℚ`-Vector Lattice Closure of `modelFunctions K X`

Proves that for any proper variety `X` over `Spec K`, the set `modelFunctions K X` of `ℚ`-model
functions on `X^{\mathrm{an}}` is a `ℚ`-vector lattice in `C(X^{\mathrm{an}}, ℝ)`, closed under
`0`, addition, negation, subtraction, rational scalar multiplication, and pointwise `⊔` and `⊓`.

## Main declarations

- `AlgebraicGeometry.zero_mem_zModelFunctions`, `AlgebraicGeometry.add_mem_zModelFunctions`,
  `AlgebraicGeometry.neg_mem_zModelFunctions`,
  `AlgebraicGeometry.sup_zero_mem_modelFunctions_of_zModel`: additive-group and positive-part
  closure properties for `ℤ`-model functions.
- `AlgebraicGeometry.zero_mem_modelFunctions`, `AlgebraicGeometry.add_mem_modelFunctions`,
  `AlgebraicGeometry.neg_mem_modelFunctions`, `AlgebraicGeometry.sub_mem_modelFunctions`,
  `AlgebraicGeometry.rat_smul_mem_modelFunctions`,
  `AlgebraicGeometry.sup_zero_mem_modelFunctions`, `AlgebraicGeometry.sup_mem_modelFunctions`,
  `AlgebraicGeometry.inf_mem_modelFunctions`: `ℚ`-vector lattice closure of `modelFunctions K X`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry

open ModelMetric

section ModelFunctionsLattice

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma tensorCongrRight_comp_tensorTrivialLeft {X : Scheme.{u}}
    {L₁ L₂ : InvertibleSheaf X} (f : L₁ ≅ L₂) :
    tensorCongrRight (L₁ := InvertibleSheaf.trivial X) f ≪≫ tensorTrivialLeft L₂ =
      tensorTrivialLeft L₁ ≪≫ f := by
  ext : 2
  change (ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L₁).hom ≫
      (𝟙 (InvertibleSheaf.trivial X).obj ⊗ₘ f.hom.hom) ≫
      (ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L₂).inv ≫
      (ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L₂).hom ≫
      ((InvertibleSheaf.trivialObjIsoUnit X).hom ▷ L₂.obj) ≫ (λ_ L₂.obj).hom =
    (ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L₁).hom ≫
      ((InvertibleSheaf.trivialObjIsoUnit X).hom ▷ L₁.obj) ≫ (λ_ L₁.obj).hom ≫ f.hom.hom
  rw [Iso.inv_hom_id_assoc, MonoidalCategory.id_tensorHom,
    MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.leftUnitor_naturality]

private lemma isInducedByModel_ofModelIso {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {L : InvertibleSheaf X} {e : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L}
    {m : ContinuousMetric K L} (hm : IsInducedByModel h𝒳 ℒ₂ e m) (α : ℒ₁ ≅ ℒ₂) :
    IsInducedByModel h𝒳 ℒ₁ ((InvertibleSheaf.pullback j).mapIso α ≪≫ e) m := by
  rw [isInducedByModel_iff]
  intro p 𝒰 s hs
  have hs' : reductionCenter h𝒳 p ∈ ℒ₂.obj.nonvanishingLocus (α.hom.hom.app 𝒰 s) := by
    let eMod : ℒ₁.obj ≅ ℒ₂.obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳).ι.mapIso α
    have heq := Scheme.Modules.nonvanishingLocus_hom_app eMod s
    exact heq ▸ hs
  have h1 : (((InvertibleSheaf.pullback j).mapIso α ≪≫ e).hom.hom.app (j ⁻¹ᵁ 𝒰))
      (j.pullbackSections ℒ₁.obj 𝒰 s) =
      e.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 (α.hom.hom.app 𝒰 s)) := by
    change e.hom.hom.app (j ⁻¹ᵁ 𝒰)
      (((Scheme.Modules.pullback j).map α.hom.hom).app (j ⁻¹ᵁ 𝒰)
        (j.pullbackSections ℒ₁.obj 𝒰 s)) = _
    rw [Scheme.Hom.pullbackSections_naturality]
  rw [h1]
  exact (isInducedByModel_iff h𝒳 ℒ₂ e m).mp hm p 𝒰 (α.hom.hom.app 𝒰 s) hs'

private lemma isInducedByModel_trivialMetric_explicit {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    IsInducedByModel h𝒳 (InvertibleSheaf.trivial 𝒳) (pullbackTrivialIso j)
      (ContinuousMetric.trivialMetric K X) := by
  refine isInducedByModel_of_exists h𝒳 _ _ _ fun p ↦ ?_
  refine ⟨⊤, trivialOneSection ⊤, trivialOneSection_nonvanishing ⊤ trivial, ?_⟩
  rw [pullbackTrivialIso_hom_pullbackSections_trivialOneSection]
  exact trivialMetric_norm_trivialOneSection (j ⁻¹ᵁ ⊤) trivial

private lemma isInducedByModel_tensorProduct_explicit {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    {h𝒳 : IsProperFlatModelOver K X 𝒳 j} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    {L₁ L₂ : InvertibleSheaf X}
    {e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L₁}
    {e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L₂}
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsInducedByModel h𝒳 ℒ₁ e₁ m₁) (hm₂ : IsInducedByModel h𝒳 ℒ₂ e₂ m₂) :
    IsInducedByModel h𝒳 (ℒ₁.tensorProduct ℒ₂)
      (pullbackTensorIso j ℒ₁ ℒ₂ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight e₂)
      (m₁.tensorProduct m₂) := by
  let e := pullbackTensorIso j ℒ₁ ℒ₂ ≪≫ tensorCongrLeft e₁ ≪≫ tensorCongrRight e₂
  refine isInducedByModel_of_exists h𝒳 _ e _ fun p ↦ ?_
  obtain ⟨𝒰, s₁, s₂, hs₁, hs₂⟩ := exists_localFramePair ℒ₁ ℒ₂ (reductionCenter h𝒳 p)
  refine ⟨𝒰, ContinuousMetric.tensorSection 𝒰 s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem hs₁ hs₂, ?_⟩
  let u₁ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ₁.obj 𝒰 s₁
  let u₂ : Γ(((InvertibleSheaf.pullback j).obj ℒ₂).obj, j ⁻¹ᵁ 𝒰) :=
    j.pullbackSections ℒ₂.obj 𝒰 s₂
  have hsec : e.hom.hom.app (j ⁻¹ᵁ 𝒰)
      (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰 (ContinuousMetric.tensorSection 𝒰 s₁ s₂)) =
      ContinuousMetric.tensorSection (j ⁻¹ᵁ 𝒰)
        (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) u₁) (e₂.hom.hom.app (j ⁻¹ᵁ 𝒰) u₂) := by
    change (tensorCongrRight e₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
      ((tensorCongrLeft e₁).hom.hom.app (j ⁻¹ᵁ 𝒰)
        ((pullbackTensorIso j ℒ₁ ℒ₂).hom.hom.app (j ⁻¹ᵁ 𝒰)
          (j.pullbackSections (ℒ₁.tensorProduct ℒ₂).obj 𝒰
            (ContinuousMetric.tensorSection 𝒰 s₁ s₂)))) = _
    rw [pullbackTensorIso_hom_pullbackSections_tensorSection,
      tensorCongrLeft_hom_tensorSection, tensorCongrRight_hom_tensorSection]
  rw [hsec, ContinuousMetric.tensorProduct_norm_tensorSection,
    (isInducedByModel_iff h𝒳 ℒ₁ e₁ m₁).mp hm₁ p 𝒰 s₁ hs₁,
    (isInducedByModel_iff h𝒳 ℒ₂ e₂ m₂).mp hm₂ p 𝒰 s₂ hs₂, one_mul]

omit [IsUltrametricDist K] in
private lemma trivialMetric_tensor_twist_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (φ ψ : C(X.BerkovichAnalytification K, ℝ)) :
    (((ContinuousMetric.trivialMetric K X).twist φ).tensorProduct
        ((ContinuousMetric.trivialMetric K X).twist ψ)).ofIso
      (tensorTrivialLeft (InvertibleSheaf.trivial X)) =
      (ContinuousMetric.trivialMetric K X).twist (φ + ψ) := by
  have htriv : ((ContinuousMetric.trivialMetric K X).tensorProduct
      (ContinuousMetric.trivialMetric K X)).ofIso
        (tensorTrivialLeft (InvertibleSheaf.trivial X)) =
      ContinuousMetric.trivialMetric K X := by
    rw [tensorProduct_trivialLeft, ContinuousMetric.ofIso_ofIso, Iso.symm_self_id,
      ContinuousMetric.ofIso_refl]
  have hrel := ContinuousMetric.relPotential_tensorProduct
    (ContinuousMetric.trivialMetric K X) ((ContinuousMetric.trivialMetric K X).twist φ)
    (ContinuousMetric.trivialMetric K X) ((ContinuousMetric.trivialMetric K X).twist ψ)
  rw [ContinuousMetric.relPotential_twist, ContinuousMetric.relPotential_twist] at hrel
  have htw : ((ContinuousMetric.trivialMetric K X).twist φ).tensorProduct
      ((ContinuousMetric.trivialMetric K X).twist ψ) =
      ((ContinuousMetric.trivialMetric K X).tensorProduct
        (ContinuousMetric.trivialMetric K X)).twist (φ + ψ) := by
    rw [← hrel, ContinuousMetric.twist_relPotential]
  rw [htw, ContinuousMetric.ofIso_twist, htriv]

/-- The zero function on `X^{\mathrm{an}}` is a `ℤ`-model function for any proper variety `X`
over `Spec K`. -/
theorem zero_mem_zModelFunctions (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] : (0 : C(X.BerkovichAnalytification K, ℝ)) ∈ zModelFunctions K X := by
  obtain ⟨𝒳, _, j, h𝒳⟩ := exists_isProperFlatModelOver K X
  obtain ⟨e, he⟩ := IsInducedByModel.trivialMetric h𝒳
  rw [mem_zModelFunctions_iff, isAlgebraicModelMetric_iff, ContinuousMetric.twist_zero]
  exact ⟨𝒳, inferInstance, j, h𝒳, InvertibleSheaf.trivial 𝒳, e, he⟩

/-- The zero function on `X^{\mathrm{an}}` is a `ℚ`-model function for any proper variety `X`
over `Spec K`. -/
theorem zero_mem_modelFunctions (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] : (0 : C(X.BerkovichAnalytification K, ℝ)) ∈ modelFunctions K X :=
  (mem_modelFunctions_iff K).mpr
    (((mem_zModelFunctions_iff K).mp (zero_mem_zModelFunctions (K := K) X)).isModelMetric)

/-- The sum of two `ℤ`-model functions on `X^{\mathrm{an}}` is a `ℤ`-model function. -/
theorem add_mem_zModelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ ψ : C(X.BerkovichAnalytification K, ℝ)}
    (hφ : φ ∈ zModelFunctions K X) (hψ : ψ ∈ zModelFunctions K X) :
    φ + ψ ∈ zModelFunctions K X := by
  obtain ⟨𝒳₁, _, j₁, h𝒳₁, ℒ₁, e₁, hm₁⟩ :=
    (isAlgebraicModelMetric_iff K _).mp ((mem_zModelFunctions_iff K).mp hφ)
  obtain ⟨𝒳₂, _, j₂, h𝒳₂, ℒ₂, e₂, hm₂⟩ :=
    (isAlgebraicModelMetric_iff K _).mp ((mem_zModelFunctions_iff K).mp hψ)
  obtain ⟨𝒳₃, _, j₃, h𝒳₃, π₁, π₂, hj₁, hj₂, hπ₁, hπ₂⟩ :=
    exists_commonRefinement_model K h𝒳₁ h𝒳₂
  obtain ⟨e₁', hm₁'⟩ := hm₁.pullback_model h𝒳₃ π₁ hj₁ hπ₁
  obtain ⟨e₂', hm₂'⟩ := hm₂.pullback_model h𝒳₃ π₂ hj₂ hπ₂
  obtain ⟨e₃, hm₃⟩ := hm₁'.tensorProduct hm₂'
  have hm_sum := hm₃.ofIso (tensorTrivialLeft (InvertibleSheaf.trivial X))
  rw [trivialMetric_tensor_twist_ofIso] at hm_sum
  rw [mem_zModelFunctions_iff, isAlgebraicModelMetric_iff]
  exact ⟨𝒳₃, inferInstance, j₃, h𝒳₃, _, _, hm_sum⟩

/-- The sum of two `ℚ`-model functions on `X^{\mathrm{an}}` is a `ℚ`-model function. -/
theorem add_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ ψ : C(X.BerkovichAnalytification K, ℝ)}
    (hφ : φ ∈ modelFunctions K X) (hψ : ψ ∈ modelFunctions K X) :
    φ + ψ ∈ modelFunctions K X := by
  obtain ⟨n, hn, hφn⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hφ
  obtain ⟨m, hm, hψm⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hψ
  have hmul : ∀ (k : ℕ) (f : C(X.BerkovichAnalytification K, ℝ)),
      0 < k → f ∈ zModelFunctions K X → k • f ∈ zModelFunctions K X := by
    intro k f hk hf
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ k ih =>
      rcases k.eq_zero_or_pos with rfl | hk'
      · simpa using hf
      · rw [succ_nsmul]; exact add_mem_zModelFunctions (ih hk') hf
  refine (mem_modelFunctions_iff_exists_nat_smul K).mpr ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [smul_add, mul_nsmul, mul_nsmul']
  exact add_mem_zModelFunctions (hmul m _ hm hφn) (hmul n _ hn hψm)

/-- The negation of a `ℤ`-model function on `X^{\mathrm{an}}` is a `ℤ`-model function. -/
theorem neg_mem_zModelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} (hφ : φ ∈ zModelFunctions K X) :
    -φ ∈ zModelFunctions K X := by
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hm⟩ :=
    (isAlgebraicModelMetric_iff K _).mp ((mem_zModelFunctions_iff K).mp hφ)
  let ℒ' : InvertibleSheaf 𝒳 := InvertibleSheaf.dual ℒ
  let δ := pullbackTensorIso j ℒ ℒ'
  let α : (InvertibleSheaf.pullback j).obj (ℒ.tensorProduct ℒ') ≅ InvertibleSheaf.trivial X :=
    (InvertibleSheaf.pullback j).mapIso (InvertibleSheaf.tensorDualIso ℒ) ≪≫
      pullbackTrivialIso j
  let e' : (InvertibleSheaf.pullback j).obj ℒ' ≅ InvertibleSheaf.trivial X :=
    (tensorTrivialLeft ((InvertibleSheaf.pullback j).obj ℒ')).symm ≪≫
      tensorCongrLeft e.symm ≪≫ δ.symm ≪≫ α
  obtain ⟨m', hm'⟩ := exists_continuousMetric_isInducedByModel h𝒳 ℒ' e'
  let ψ : C(X.BerkovichAnalytification K, ℝ) :=
    (ContinuousMetric.trivialMetric K X).relPotential m'
  have hm'_eq : (ContinuousMetric.trivialMetric K X).twist ψ = m' :=
    ContinuousMetric.twist_relPotential _ m'
  have hψ_mem : ψ ∈ zModelFunctions K X := by
    rw [mem_zModelFunctions_iff, isAlgebraicModelMetric_iff, hm'_eq]
    exact ⟨𝒳, inferInstance, j, h𝒳, ℒ', e', hm'⟩
  have htensor : IsInducedByModel h𝒳 (ℒ.tensorProduct ℒ')
      (δ ≪≫ tensorCongrLeft e ≪≫ tensorCongrRight e' ≪≫
        tensorTrivialLeft (InvertibleSheaf.trivial X))
      ((ContinuousMetric.trivialMetric K X).twist (φ + ψ)) := by
    have h1 := (isInducedByModel_tensorProduct_explicit hm (hm'_eq ▸ hm')).ofIso
      (tensorTrivialLeft (InvertibleSheaf.trivial X))
    rw [trivialMetric_tensor_twist_ofIso] at h1
    simpa only [Iso.trans_assoc] using h1
  have hiso_eq : δ ≪≫ tensorCongrLeft e ≪≫ tensorCongrRight e' ≪≫
      tensorTrivialLeft (InvertibleSheaf.trivial X) = α := by
    rw [tensorCongrRight_comp_tensorTrivialLeft e']
    dsimp only [e']
    have hc : tensorCongrLeft (L₂ := (InvertibleSheaf.pullback j).obj ℒ') e ≪≫
        tensorCongrLeft (L₂ := (InvertibleSheaf.pullback j).obj ℒ') e.symm = Iso.refl _ := by
      ext : 2
      change (ContinuousMetric.tensorObjIso _ _).hom ≫ (e.hom.hom ⊗ₘ 𝟙 _) ≫
        (ContinuousMetric.tensorObjIso _ _).inv ≫ (ContinuousMetric.tensorObjIso _ _).hom ≫
        (e.inv.hom ⊗ₘ 𝟙 _) ≫ (ContinuousMetric.tensorObjIso _ _).inv = 𝟙 _
      rw [Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
        ← MonoidalCategory.comp_whiskerRight_assoc]
      have hhe : e.hom.hom ≫ e.inv.hom = 𝟙 _ := congrArg InducedCategory.Hom.hom e.hom_inv_id
      rw [hhe, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
    rw [← Iso.trans_assoc (tensorTrivialLeft _), Iso.self_symm_id, Iso.refl_trans,
      ← Iso.trans_assoc (tensorCongrLeft e), hc, Iso.refl_trans,
      ← Iso.trans_assoc δ, Iso.self_symm_id, Iso.refl_trans]
  rw [hiso_eq] at htensor
  have htriv : IsInducedByModel h𝒳 (ℒ.tensorProduct ℒ') α (ContinuousMetric.trivialMetric K X) :=
    isInducedByModel_ofModelIso (isInducedByModel_trivialMetric_explicit h𝒳)
      (InvertibleSheaf.tensorDualIso ℒ)
  have hmeq : (ContinuousMetric.trivialMetric K X).twist (φ + ψ) =
      ContinuousMetric.trivialMetric K X := eq_of_isInducedByModel htensor htriv
  have hsum0 : φ + ψ = 0 := by
    have h := congrArg (ContinuousMetric.trivialMetric K X).relPotential hmeq
    simpa only [ContinuousMetric.relPotential_twist, ContinuousMetric.relPotential_self] using h
  have hneg' : -φ = ψ := neg_eq_of_add_eq_zero_right hsum0
  rwa [hneg']

/-- The negation of a `ℚ`-model function on `X^{\mathrm{an}}` is a `ℚ`-model function. -/
theorem neg_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} (hφ : φ ∈ modelFunctions K X) :
    -φ ∈ modelFunctions K X := by
  obtain ⟨n, hn, hφn⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hφ
  refine (mem_modelFunctions_iff_exists_nat_smul K).mpr ⟨n, hn, ?_⟩
  rw [smul_neg]
  exact neg_mem_zModelFunctions hφn

/-- The difference of two `ℚ`-model functions on `X^{\mathrm{an}}` is a `ℚ`-model function. -/
theorem sub_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ ψ : C(X.BerkovichAnalytification K, ℝ)}
    (hφ : φ ∈ modelFunctions K X) (hψ : ψ ∈ modelFunctions K X) :
    φ - ψ ∈ modelFunctions K X := by
  rw [sub_eq_add_neg]
  exact add_mem_modelFunctions hφ (neg_mem_modelFunctions hψ)

/-- A rational scalar multiple of a `ℚ`-model function on `X^{\mathrm{an}}` is a `ℚ`-model
function. -/
theorem rat_smul_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K]
    (q : ℚ) {φ : C(X.BerkovichAnalytification K, ℝ)} (hφ : φ ∈ modelFunctions K X) :
    (q : ℝ) • φ ∈ modelFunctions K X := by
  have hnat : ∀ (k : ℕ) (f : C(X.BerkovichAnalytification K, ℝ)),
      f ∈ modelFunctions K X → k • f ∈ modelFunctions K X := by
    intro k f hf
    induction k with
    | zero => simpa using zero_mem_modelFunctions (K := K) X
    | succ k ih => rw [succ_nsmul]; exact add_mem_modelFunctions ih hf
  have hdiv : ∀ (d : ℕ) (f : C(X.BerkovichAnalytification K, ℝ)),
      0 < d → d • f ∈ modelFunctions K X → f ∈ modelFunctions K X := by
    intro d f hd hdf
    obtain ⟨n, hn, hndf⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hdf
    refine (mem_modelFunctions_iff_exists_nat_smul K).mpr ⟨d * n, Nat.mul_pos hd hn, ?_⟩
    rwa [mul_nsmul]
  have hd : 0 < q.den := q.pos
  have hmul_eq : q.den • ((q : ℝ) • φ) = q.num • φ := by
    ext p
    change q.den • ((q : ℝ) • φ p) = q.num • φ p
    simp only [nsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    rw [← mul_assoc, hq]
  refine hdiv q.den _ hd ?_
  rw [hmul_eq]
  cases q.num with
  | ofNat m =>
    simpa using hnat m φ hφ
  | negSucc m =>
    rw [Int.negSucc_eq, neg_zsmul]
    exact neg_mem_modelFunctions (by simpa using hnat (m + 1) φ hφ)

/-- For any `ℤ`-model function `φ`, its positive part `φ ⊔ 0` is a `ℚ`-model function. -/
theorem sup_zero_mem_modelFunctions_of_zModel {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {φ : C(X.BerkovichAnalytification K, ℝ)} (hφ : φ ∈ zModelFunctions K X) :
    φ ⊔ 0 ∈ modelFunctions K X := by
  classical
  obtain ⟨𝒳, _, j, h𝒳, ℒ, e, hm⟩ :=
    (isAlgebraicModelMetric_iff K _).mp ((mem_zModelFunctions_iff K).mp hφ)
  obtain ⟨ϖ, hϖ0, _, _⟩ := exists_pseudoUniformizer K
  have _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have _ : IsSeparated (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) :=
    h𝒳.isProper_model.toIsSeparated
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  have hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1) := fun U V ↦
    (isAffineOpen_inter_and_exists_sum_mul
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) U.2 V.2).1
  -- Cover compact `𝒳` by finitely many affine trivializing opens `(𝒰 i, s i)`.
  have hloc : ∀ y : 𝒳, ∃ (𝒰 : 𝒳.Opens) (s : Γ(ℒ.obj, 𝒰)),
      IsAffineOpen 𝒰 ∧ y ∈ 𝒰 ∧ 𝒰 ≤ ℒ.obj.nonvanishingLocus s := fun y ↦ by
    obtain ⟨W, t, hyW⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj y
    obtain ⟨𝒰, h𝒰, hy𝒰, h𝒰W⟩ := exists_isAffineOpen_mem_and_subset hyW
    have h𝒰W' : 𝒰 ≤ W := h𝒰W
    refine ⟨𝒰, ℒ.obj.presheaf.map (homOfLE h𝒰W').op
      (Scheme.Modules.trivializationGenerator ℒ.obj t), h𝒰, hy𝒰, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact le_inf le_rfl h𝒰W'
  choose 𝒰₀ s₀ h𝒰₀_aff hy𝒰₀ h𝒰₀_nv using hloc
  obtain ⟨finCov, hfinCov⟩ := isCompact_univ.elim_finite_subcover
    (fun y : 𝒳 ↦ (𝒰₀ y : Set 𝒳)) (fun y ↦ (𝒰₀ y).isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hy𝒰₀ y⟩)
  let ι := {y : 𝒳 // y ∈ finCov}
  have _ : Finite ι := inferInstance
  let 𝒰 : ι → 𝒳.affineOpens := fun i ↦ ⟨𝒰₀ i.1, h𝒰₀_aff i.1⟩
  let s : ∀ i : ι, Γ(ℒ.obj, (𝒰 i).1) := fun i ↦ s₀ i.1
  have hs_nv : ∀ i : ι, (𝒰 i).1 ≤ ℒ.obj.nonvanishingLocus (s i) := fun i ↦ h𝒰₀_nv i.1
  have hcov : ⨆ i : ι, (𝒰 i).1 = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.mp (hfinCov (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hyz⟩
  -- Pull back each local frame `s i` to a regular function `f i` on `j ⁻¹ᵁ 𝒰 i`.
  let f : ∀ i : ι, Γ(X, j ⁻¹ᵁ (𝒰 i).1) := fun i ↦
    (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ (𝒰 i).1)
      (e.hom.hom.app (j ⁻¹ᵁ (𝒰 i).1) (j.pullbackSections ℒ.obj (𝒰 i).1 (s i)))
  have hclear : ∀ i : ι, ∃ (n : ℕ) (g : Γ(𝒳, (𝒰 i).1)),
      j.app (𝒰 i).1 g = j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1) ^ n * f i := fun i ↦
    exists_mul_pow_eq_model_app h𝒳 ϖ (𝒰 i) (f i)
  choose n₀ g₀ hg₀ using hclear
  let _ : Fintype ι := Fintype.ofFinite ι
  let N : ℕ := Finset.univ.sup n₀
  let g : ∀ i : ι, Γ(𝒳, (𝒰 i).1) := fun i ↦
    modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ (N - n₀ i) * g₀ i
  have hg : ∀ i : ι, j.app (𝒰 i).1 (g i) =
      j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1) ^ N * f i := by
    intro i
    dsimp only [g]
    rw [map_mul, map_pow, hg₀ i, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
  -- Define local ideals `I i := (g i, ϖ^N)` and check overlap compatibility.
  let I : ∀ i : ι, Ideal Γ(𝒳, (𝒰 i).1) := fun i ↦
    Ideal.span {g i, modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N}
  have hcompat : ∀ (i k : ι) (W : 𝒳.affineOpens) (hWi : W.1 ≤ (𝒰 i).1) (hWk : W.1 ≤ (𝒰 k).1),
      (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
        (I k).map (𝒳.presheaf.map (homOfLE hWk).op).hom := by
    intro i k W hWi hWk
    have hsi_W : W.1 ≤ ℒ.obj.nonvanishingLocus (ℒ.obj.presheaf.map (homOfLE hWi).op (s i)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (hWi.trans (hs_nv i))
    have hsk_W : W.1 ≤ ℒ.obj.nonvanishingLocus (ℒ.obj.presheaf.map (homOfLE hWk).op (s k)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (hWk.trans (hs_nv k))
    obtain ⟨u, hu⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hsk_W
      (ℒ.obj.presheaf.map (homOfLE hWi).op (s i))
    obtain ⟨v, hv⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hsi_W
      (ℒ.obj.presheaf.map (homOfLE hWk).op (s k))
    have hpull_eq : ∀ (a b : ι) (ha : W.1 ≤ (𝒰 a).1) (hb : W.1 ≤ (𝒰 b).1) (c : Γ(𝒳, W.1)),
        c • ℒ.obj.presheaf.map (homOfLE hb).op (s b) =
          ℒ.obj.presheaf.map (homOfLE ha).op (s a) →
        c * 𝒳.presheaf.map (homOfLE hb).op (g b) = 𝒳.presheaf.map (homOfLE ha).op (g a) := by
      intro a b ha hb c hc
      apply injective_model_app h𝒳 W
      rw [map_mul]
      have hnat_a : j.app W.1 (𝒳.presheaf.map (homOfLE ha).op (g a)) =
          X.presheaf.map (homOfLE (Set.preimage_mono ha)).op (j.app (𝒰 a).1 (g a)) :=
        ConcreteCategory.congr_hom (j.naturality (homOfLE ha).op) (g a)
      have hnat_b : j.app W.1 (𝒳.presheaf.map (homOfLE hb).op (g b)) =
          X.presheaf.map (homOfLE (Set.preimage_mono hb)).op (j.app (𝒰 b).1 (g b)) :=
        ConcreteCategory.congr_hom (j.naturality (homOfLE hb).op) (g b)
      have hϖ_a : X.presheaf.map (homOfLE (Set.preimage_mono ha)).op
          (j.app (𝒰 a).1 (modelUniformizer 𝒳 ϖ (𝒰 a).1)) =
          j.app W.1 (modelUniformizer 𝒳 ϖ W.1) := by
        have h : j.app W.1 (𝒳.presheaf.map (homOfLE ha).op (modelUniformizer 𝒳 ϖ (𝒰 a).1)) =
            X.presheaf.map (homOfLE (Set.preimage_mono ha)).op
              (j.app (𝒰 a).1 (modelUniformizer 𝒳 ϖ (𝒰 a).1)) :=
          ConcreteCategory.congr_hom (j.naturality (homOfLE ha).op) _
        rw [← h, modelUniformizer_res]
      have hϖ_b : X.presheaf.map (homOfLE (Set.preimage_mono hb)).op
          (j.app (𝒰 b).1 (modelUniformizer 𝒳 ϖ (𝒰 b).1)) =
          j.app W.1 (modelUniformizer 𝒳 ϖ W.1) := by
        have h : j.app W.1 (𝒳.presheaf.map (homOfLE hb).op (modelUniformizer 𝒳 ϖ (𝒰 b).1)) =
            X.presheaf.map (homOfLE (Set.preimage_mono hb)).op
              (j.app (𝒰 b).1 (modelUniformizer 𝒳 ϖ (𝒰 b).1)) :=
          ConcreteCategory.congr_hom (j.naturality (homOfLE hb).op) _
        rw [← h, modelUniformizer_res]
      -- Pull back the section equation `hc` to `Γ(X, j ⁻¹ᵁ W.1)`.
      have hsec_eq : j.app W.1 c *
          X.presheaf.map (homOfLE (Set.preimage_mono hb)).op (f b) =
          X.presheaf.map (homOfLE (Set.preimage_mono ha)).op (f a) := by
        have hres (d : ι) (hd : W.1 ≤ (𝒰 d).1) :
            (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1)
                (j.pullbackSections ℒ.obj W.1 (ℒ.obj.presheaf.map (homOfLE hd).op (s d)))) =
            X.presheaf.map (homOfLE (Set.preimage_mono hd)).op (f d) := by
          let yd : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ (𝒰 d).1) :=
            j.pullbackSections ℒ.obj (𝒰 d).1 (s d)
          have h1 : e.hom.hom.app (j ⁻¹ᵁ W.1)
              (j.pullbackSections ℒ.obj W.1 (ℒ.obj.presheaf.map (homOfLE hd).op (s d))) =
              e.hom.hom.app (j ⁻¹ᵁ W.1)
                (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
                  ((Opens.map j.base).map (homOfLE hd)).op yd) :=
            congrArg (e.hom.hom.app (j ⁻¹ᵁ W.1))
              (Scheme.Hom.pullbackSections_restrict j ℒ.obj (𝒰 d).1 (homOfLE hd) (s d)).symm
          have h2 : e.hom.hom.app (j ⁻¹ᵁ W.1)
              (((InvertibleSheaf.pullback j).obj ℒ).obj.presheaf.map
                ((Opens.map j.base).map (homOfLE hd)).op yd) =
              (InvertibleSheaf.trivial X).obj.presheaf.map
                ((Opens.map j.base).map (homOfLE hd)).op (e.hom.hom.app (j ⁻¹ᵁ (𝒰 d).1) yd) :=
            e.hom.hom.mapPresheaf.naturality_apply ((Opens.map j.base).map (homOfLE hd)).op yd
          have h3 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              ((InvertibleSheaf.trivial X).obj.presheaf.map
                ((Opens.map j.base).map (homOfLE hd)).op (e.hom.hom.app (j ⁻¹ᵁ (𝒰 d).1) yd)) =
              X.presheaf.map (homOfLE (Set.preimage_mono hd)).op (f d) :=
            (InvertibleSheaf.trivialObjIsoUnit X).hom.mapPresheaf.naturality_apply
              ((Opens.map j.base).map (homOfLE hd)).op (e.hom.hom.app (j ⁻¹ᵁ (𝒰 d).1) yd)
          rw [h1, h2, h3]
        have hmap_smul (r : Γ(𝒳, W.1)) (t : Γ(ℒ.obj, W.1)) :
            (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 (r • t))) =
            j.app W.1 r • (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
              (e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 t)) := by
          let x : Γ(((InvertibleSheaf.pullback j).obj ℒ).obj, j ⁻¹ᵁ W.1) :=
            j.pullbackSections ℒ.obj W.1 t
          have h1 : e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 (r • t)) =
              e.hom.hom.app (j ⁻¹ᵁ W.1) (j.app W.1 r • x) :=
            congrArg (e.hom.hom.app (j ⁻¹ᵁ W.1)) (map_smulₛₗ (j.pullbackSections ℒ.obj W.1) r t)
          rw [h1, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
        have h1 := congrArg (fun t ↦ (InvertibleSheaf.trivialObjIsoUnit X).hom.app (j ⁻¹ᵁ W.1)
          (e.hom.hom.app (j ⁻¹ᵁ W.1) (j.pullbackSections ℒ.obj W.1 t))) hc
        rw [hmap_smul, hres b hb, hres a ha] at h1
        exact h1
      rw [hnat_a, hnat_b, hg a, hg b, map_mul, map_mul, map_pow, map_pow, hϖ_a, hϖ_b,
        mul_left_comm, hsec_eq]
    have hgu : u * 𝒳.presheaf.map (homOfLE hWk).op (g k) =
        𝒳.presheaf.map (homOfLE hWi).op (g i) := hpull_eq i k hWi hWk u hu
    have hgv : v * 𝒳.presheaf.map (homOfLE hWi).op (g i) =
        𝒳.presheaf.map (homOfLE hWk).op (g k) := hpull_eq k i hWk hWi v hv
    dsimp only [I]
    simp only [Ideal.map_span, Set.image_pair, map_pow, modelUniformizer_res]
    apply le_antisymm
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      rw [← hgu]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
      rw [← hgv]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  obtain ⟨ℐ, hℐ⟩ := idealSheaf_glue_of_finite_affineCover hinf 𝒰 I hcompat
  have hℐ_fg : ∀ W : 𝒳.affineOpens, (ℐ.ideal W).FG :=
    idealSheaf_fg_of_affineCover ℐ 𝒰 hcov fun i ↦ by
      rw [hℐ i]; exact ⟨{g i, modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N}, by simp [I]⟩
  have hℐ_gen : ℐ.comap j = ⊤ := by
    have hle : Scheme.IdealSheafData.ofIdealTop (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N}) ≤ ℐ := by
      refine Scheme.IdealSheafData.le_of_iSup_eq_top 𝒰 hcov fun i ↦ ?_
      rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
        map_pow, map_modelUniformizerTop, hℐ i]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    rw [eq_top_iff]
    refine le_trans ?_ (Scheme.IdealSheafData.comap_mono j hle)
    dsimp only
    rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton, map_pow]
    have hunit : IsUnit (j.appTop (modelUniformizerTop 𝒳 ϖ)) := by
      have h1 : j.appTop (modelUniformizerTop 𝒳 ϖ) =
          (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K)) := by
        have h := app_modelUniformizer h𝒳 ϖ ⊤
        rw [modelUniformizer_top] at h
        exact h.trans (by
          change (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))) _ = _
          rw [X.presheaf.map_id]; rfl)
      rw [h1]
      exact ((IsUnit.mk0 (ϖ : K) hϖ0).map (Scheme.ΓSpecIso (.of K)).inv.hom).map
        (X ↘ Spec (.of K)).appTop.hom
    rw [Ideal.span_singleton_eq_top.mpr (hunit.pow N)]
    exact le_of_eq (by ext U : 2; simp [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top])
  obtain ⟨ψ, hψ_mem, hψ_eval⟩ := exists_modelFunction_of_idealSheaf h𝒳 ℐ hℐ_fg hℐ_gen
  let aϖ : Kˣ := Units.mk0 (ϖ : K) hϖ0
  have hshift : φ ⊔ 0 = ψ + ContinuousMap.const _ (((-(N : ℤ) : ℚ) : ℝ) * Real.log ‖(aϖ : K)‖) := by
    ext p
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ (reductionCenter h𝒳 p)))
    let S : Finset Γ(𝒳, (𝒰 i).1) := {g i, modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N}
    have hS : S.Nonempty := ⟨g i, Finset.mem_insert_self _ _⟩
    have hSpan : Ideal.span (S : Set Γ(𝒳, (𝒰 i).1)) = ℐ.ideal (𝒰 i) := by
      rw [hℐ i]; simp [S, I]
    have hψp := hψ_eval p (𝒰 i) hi S hS hSpan
    have hsupS : S.sup' hS (fun t ↦ X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 t) p) =
        max (X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 (g i)) p)
          (X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N)) p) := by
      simp [S]
    have hp𝒰 : p.point ∈ j ⁻¹ᵁ (𝒰 i).1 := mem_of_reductionCenter_mem h𝒳 hi
    have hϖ_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1)
        (j.app (𝒰 i).1 (modelUniformizer 𝒳 ϖ (𝒰 i).1 ^ N)) p = ‖(ϖ : K)‖ ^ N := by
      rw [map_pow, evalNorm_pow _ _ _ hp𝒰, evalNorm_modelUniformizer h𝒳 ϖ (𝒰 i).1 hp𝒰]
    have hf_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (f i) p = Real.exp (φ p) := by
      have h1 := (isInducedByModel_iff h𝒳 ℒ e _).mp hm p (𝒰 i).1 (s i) (hs_nv i hi)
      rw [ContinuousMetric.twist_norm] at h1
      change Real.exp (-φ p) * X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (f i) p = 1 at h1
      rw [Real.exp_neg] at h1
      simpa only [inv_inv] using eq_inv_of_mul_eq_one_right h1
    have hg_norm : X.evalNorm K (j ⁻¹ᵁ (𝒰 i).1) (j.app (𝒰 i).1 (g i)) p =
        ‖(ϖ : K)‖ ^ N * Real.exp (φ p) := by
      rw [hg i, X.evalNorm_mul, evalNorm_pow _ _ _ hp𝒰,
        evalNorm_modelUniformizer h𝒳 ϖ (𝒰 i).1 hp𝒰, hf_norm]
    have hϖ_pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.mpr hϖ0
    have hpow_pos : 0 < ‖(ϖ : K)‖ ^ N := pow_pos hϖ_pos N
    have hmax_pos : 0 < max (Real.exp (φ p)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [hsupS, hg_norm, hϖ_norm] at hψp
    have hfac : max (‖(ϖ : K)‖ ^ N * Real.exp (φ p)) (‖(ϖ : K)‖ ^ N) =
        ‖(ϖ : K)‖ ^ N * max (Real.exp (φ p)) 1 := by
      rw [mul_max_of_nonneg _ _ hpow_pos.le, mul_one]
    rw [hfac, Real.log_mul hpow_pos.ne' hmax_pos.ne', Real.log_pow] at hψp
    have hlog_max : Real.log (max (Real.exp (φ p)) 1) = max (φ p) 0 := by
      rcases le_total (φ p) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_right (Real.exp_le_one_iff.mpr hle), Real.log_one]
      · rw [max_eq_left hge, max_eq_left (Real.one_le_exp hge), Real.log_exp]
    rw [hlog_max] at hψp
    simp only [ContinuousMap.sup_apply, ContinuousMap.zero_apply, ContinuousMap.add_apply,
      ContinuousMap.const_apply, Rat.cast_neg, Int.cast_natCast, Rat.cast_natCast, aϖ,
      Units.val_mk0]
    rw [hψp]
    ring
  rw [hshift]
  have hψ_mod : ψ ∈ modelFunctions K X :=
    (mem_modelFunctions_iff K).mpr (((mem_zModelFunctions_iff K).mp hψ_mem).isModelMetric)
  exact add_const_rat_mul_log_norm_mem_modelFunctions K hψ_mod (-(N : ℤ) : ℚ) aϖ

/-- For any `ℚ`-model function `φ`, its positive part `φ ⊔ 0` is a `ℚ`-model function. -/
theorem sup_zero_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K]
    {φ : C(X.BerkovichAnalytification K, ℝ)} (hφ : φ ∈ modelFunctions K X) :
    φ ⊔ 0 ∈ modelFunctions K X := by
  obtain ⟨n, hn, hφn⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hφ
  have hsup : (n • φ) ⊔ 0 ∈ modelFunctions K X := sup_zero_mem_modelFunctions_of_zModel hφn
  have heq : (((n : ℚ)⁻¹ : ℚ) : ℝ) • ((n • φ) ⊔ 0) = φ ⊔ 0 := by
    ext p
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    change (((n : ℚ)⁻¹ : ℚ) : ℝ) * max (n • φ p) 0 = max (φ p) 0
    simp only [nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
    rw [mul_max_of_nonneg _ _ (inv_pos.mpr hnR).le, mul_zero, ← mul_assoc,
      inv_mul_cancel₀ hnR.ne', one_mul]
  rw [← heq]
  exact rat_smul_mem_modelFunctions (n : ℚ)⁻¹ hsup

/-- The pointwise supremum of two `ℚ`-model functions on `X^{\mathrm{an}}` is a `ℚ`-model
function. -/
theorem sup_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K]
    {φ ψ : C(X.BerkovichAnalytification K, ℝ)}
    (hφ : φ ∈ modelFunctions K X) (hψ : ψ ∈ modelFunctions K X) :
    φ ⊔ ψ ∈ modelFunctions K X := by
  have heq : φ ⊔ ψ = ((φ - ψ) ⊔ 0) + ψ := by
    ext p
    simp only [ContinuousMap.sup_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.zero_apply]
    rcases le_total (φ p) (ψ p) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), sub_add_cancel]
  rw [heq]
  exact add_mem_modelFunctions (sup_zero_mem_modelFunctions (sub_mem_modelFunctions hφ hψ)) hψ

/-- The pointwise infimum of two `ℚ`-model functions on `X^{\mathrm{an}}` is a `ℚ`-model
function. -/
theorem inf_mem_modelFunctions {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K]
    {φ ψ : C(X.BerkovichAnalytification K, ℝ)}
    (hφ : φ ∈ modelFunctions K X) (hψ : ψ ∈ modelFunctions K X) :
    φ ⊓ ψ ∈ modelFunctions K X := by
  have heq : φ ⊓ ψ = -((-φ) ⊔ (-ψ)) := by
    ext p
    simp only [ContinuousMap.inf_apply, ContinuousMap.neg_apply, ContinuousMap.sup_apply]
    rcases le_total (φ p) (ψ p) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [heq]
  exact neg_mem_modelFunctions
    (sup_mem_modelFunctions (neg_mem_modelFunctions hφ) (neg_mem_modelFunctions hψ))

end ModelFunctionsLattice

end AlgebraicGeometry
