module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValComponentExact
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDomination.Domination

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
import PaperLib.AlgebraicGeometry.Picard.Ample
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Cokernel Valuative Snapper Symmetry and Valuation Localization

Develops the `valSnapperSheaf` algebraic integration-by-parts symmetry on projective flat
`Spec K°`-models:

1. `cokernel_comp_shortExact`: the third isomorphism theorem for composable monomorphisms in an
   abelian category.
2. `valSnapperSheaf_ibp_symmetry`: symmetry of `valSnapperSheaf` under swapping two pairs
   of morphisms `Φ_A : 𝒜₁ ⟶ 𝒜₂` and `Φ_B : ℬ₁ ⟶ ℬ₂` with base-torsion cokernels.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentExact
open scoped BigOperators Cardinal TensorProduct ZeroObject

namespace AlgebraicGeometry.CokernelSnapper

section AbelianCokernelShortExact

/-- Third isomorphism theorem for composable monomorphisms `u : A ⟶ B` and `v : B ⟶ D` in an
abelian category: `0 → cokernel u → cokernel (u ≫ v) → cokernel v → 0` is short exact. -/
theorem cokernel_comp_shortExact {C : Type*} [Category C] [Abelian C]
    {A B D : C} (u : A ⟶ B) (v : B ⟶ D) [Mono v] :
    let f : cokernel u ⟶ cokernel (u ≫ v) :=
      cokernel.desc u (v ≫ cokernel.π (u ≫ v)) (by
        rw [← Category.assoc, cokernel.condition])
    let g : cokernel (u ≫ v) ⟶ cokernel v :=
      cokernel.desc (u ≫ v) (cokernel.π v) (by
        rw [Category.assoc, cokernel.condition, Limits.comp_zero])
    (ShortComplex.mk f g (by
      rw [← cancel_epi (cokernel.π u), ← Category.assoc, cokernel.π_desc, Category.assoc,
        cokernel.π_desc, cokernel.condition, Limits.comp_zero])).ShortExact := by
  intro f g
  have hL3 := TauCeti.kernelCokernelCompSequence_snakeInput_L₃_shortExact u v
  have hf_eq : (kernelCokernelCompSequence.snakeInput u v).L₃.f = f :=
    (cancel_epi (cokernel.π u)).mp (by
      dsimp [kernelCokernelCompSequence.snakeInput, f])
  have hg_eq : (kernelCokernelCompSequence.snakeInput u v).L₃.g = g :=
    (cancel_epi (cokernel.π (u ≫ v))).mp (by
      dsimp [kernelCokernelCompSequence.snakeInput, g]
      simp)
  let eSC : (kernelCokernelCompSequence.snakeInput u v).L₃ ≅
      ShortComplex.mk f g (by
        rw [← cancel_epi (cokernel.π u), ← Category.assoc, cokernel.π_desc, Category.assoc,
          cokernel.π_desc, cokernel.condition, Limits.comp_zero]) :=
    ShortComplex.isoMk (Iso.refl (cokernel u)) (Iso.refl (cokernel (u ≫ v)))
      (Iso.refl (cokernel v))
      (by simpa [kernelCokernelCompSequence.snakeInput] using hf_eq.symm)
      (by simpa [kernelCokernelCompSequence.snakeInput] using hg_eq.symm)
  exact (ShortComplex.shortExact_iff_of_iso eSC).mp hL3

end AbelianCokernelShortExact

section IBPSymmetry

private lemma specialFiberSupport_dim_le {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent] :
    topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
        Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤
      (X.varietyDim K : WithBot ℕ∞) := by
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have hle_sf : topologicalKrullDim (specialFiberSupport (NormedField.valuationSubring K) 𝒬 :
        Set (specialFiber (NormedField.valuationSubring K) 𝒳)) ≤
      topologicalKrullDim (specialFiber (NormedField.valuationSubring K) 𝒳) :=
    (Topology.IsEmbedding.subtypeVal).isInducing.topologicalKrullDim_le
  exact hle_sf.trans (topologicalKrullDim_specialFiber_le K h𝒳
    (specialFiberFst (NormedField.valuationSubring K) 𝒳) (IsPullback.of_hasPullback _ _))

private lemma dual_tensorProduct_dual_iso_dual_right {𝒳 : Scheme.{u}}
    (ℬ₁ ℬ₂ : InvertibleSheaf 𝒳) :
    Nonempty (((ℬ₁.dual.tensorProduct ℬ₂.dual).obj ⊗ ℬ₁.obj) ≅
      ℬ₂.dual.obj) := by
  have hmk : LineBundleClass.mk ((ℬ₁.dual.tensorProduct ℬ₂.dual).tensorProduct ℬ₁) =
      LineBundleClass.mk ℬ₂.dual := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, mul_assoc,
      mul_comm (LineBundleClass.mk ℬ₂)⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ e⟩

private lemma dual_tensorProduct_dual_iso_dual_left {𝒳 : Scheme.{u}}
    (ℬ₁ ℬ₂ : InvertibleSheaf 𝒳) :
    Nonempty (((ℬ₁.dual.tensorProduct ℬ₂.dual).obj ⊗ ℬ₂.obj) ≅
      ℬ₁.dual.obj) := by
  have hmk : LineBundleClass.mk ((ℬ₁.dual.tensorProduct ℬ₂.dual).tensorProduct ℬ₂) =
      LineBundleClass.mk ℬ₁.dual := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(InvertibleSheaf.tensorProductObjIso _ _).symm ≪≫ e⟩

private lemma valSnapperSheaf_cokernel_comp {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) {A B D : 𝒳.Modules} [A.IsCoherent] [B.IsCoherent] [D.IsCoherent]
    (u : A ⟶ B) (v : B ⟶ D) [Mono v]
    (htu : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (cokernel u))
    (htv : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (cokernel v))
    (ℳs : Fin n → InvertibleSheaf 𝒳) :
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat
      (R := NormedField.valuationSubring K)
    let _ : (cokernel u).IsCoherent := inferInstance
    let _ : (cokernel v).IsCoherent := inferInstance
    let _ : (cokernel (u ≫ v)).IsCoherent := inferInstance
    let hS := cokernel_comp_shortExact u v
    let htuv := isBaseTorsion_of_shortExact hS htu htv
    valSnapperSheaf K 𝒳 n (cokernel (u ≫ v)) htuv ℳs =
      valSnapperSheaf K 𝒳 n (cokernel u) htu ℳs +
        valSnapperSheaf K 𝒳 n (cokernel v) htv ℳs :=
  valSnapperSheaf_add_of_shortExact K 𝒳 n (cokernel_comp_shortExact u v) htu htv ℳs

private lemma mono_tensor_left_invertible {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {M N : 𝒳.Modules} (f : M ⟶ N) [Mono f] :
    Mono (L.obj ◁ f) :=
  (Scheme.Modules.shortExact_map_tensorLeft L.obj
    (TauCeti.cokernelSequence_shortExact f)).mono_f

private noncomputable def cokernelWhiskerLeftIso {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f] :
    cokernel (L.obj ◁ f) ≅ L.obj ⊗ cokernel f :=
  let hS := Scheme.Modules.shortExact_map_tensorLeft L.obj
    (TauCeti.cokernelSequence_shortExact f)
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hS.gIsCokernel

private lemma mono_tensor_right_invertible {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {M N : 𝒳.Modules} (f : M ⟶ N) [Mono f] :
    Mono (f ▷ L.obj) := by
  have _ : Mono (L.obj ◁ f) := mono_tensor_left_invertible L f
  have hcomm :
      f ▷ L.obj = (β_ M L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ N L.obj).symm.hom := by
    rw [Iso.symm_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcomm]
  exact inferInstance

private noncomputable def cokernelConjugateIso {C : Type*} [Category C] [Abelian C]
    {A A' B B' : C} (eA : A' ≅ A) (eB : B ≅ B') (f : A ⟶ B) :
    cokernel (eA.hom ≫ f ≫ eB.hom) ≅ cokernel f :=
  HasColimit.isoOfNatIso (parallelPair.ext eA eB.symm (by simp) (by simp))

private noncomputable def cokernelWhiskerRightIso {𝒳 : Scheme.{u}} (L : InvertibleSheaf 𝒳)
    {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f] :
    cokernel (f ▷ L.obj) ≅ cokernel f ⊗ L.obj :=
  let hcomm :
      f ▷ L.obj = (β_ A L.obj).hom ≫ (L.obj ◁ f) ≫ (β_ B L.obj).symm.hom := by
    rw [Iso.symm_hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  eqToIso (congrArg (fun g : A ⊗ L.obj ⟶ B ⊗ L.obj ↦ cokernel g) hcomm) ≪≫
    cokernelConjugateIso (β_ A L.obj) (β_ B L.obj).symm (L.obj ◁ f) ≪≫
    cokernelWhiskerLeftIso L f ≪≫ β_ L.obj (cokernel f)

/-- **Algebraic Integration-by-Parts Symmetry** for `valSnapperSheaf`: for any projective
integral flat model `𝒳` of relative dimension `d = n + 1` and two monomorphisms
`Φ_A : 𝒜₁ ⟶ 𝒜₂` and `Φ_B : ℬ₁ ⟶ ℬ₂` between invertible sheaves with cokernels `𝒬_A`
and `𝒬_B` that are base-torsion,
`valSnapperSheaf(𝒬_A, (ℬ₂, ℳs)) - valSnapperSheaf(𝒬_A, (ℬ₁, ℳs)) =`
`valSnapperSheaf(𝒬_B, (𝒜₂, ℳs)) - valSnapperSheaf(𝒬_B, (𝒜₁, ℳs))`. -/
theorem valSnapperSheaf_ibp_symmetry (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {n : ℕ} (hn : X.varietyDim K = n + 1)
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : InvertibleSheaf 𝒳}
    (Φ_A : 𝒜₁.obj ⟶ 𝒜₂.obj) [Mono Φ_A]
    (Φ_B : ℬ₁.obj ⟶ ℬ₂.obj) [Mono Φ_B]
    (ht_A : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (cokernel Φ_A))
    (ht_B : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (cokernel Φ_B))
    (ℳs : Fin n → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let _ : Flat (𝒳 ↘ Spec (.of R)) := h𝒳.flat_model
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : 𝒜₁.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₁.obj)
    let _ : 𝒜₂.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := 𝒜₂.obj)
    let _ : ℬ₁.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℬ₁.obj)
    let _ : ℬ₂.obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℬ₂.obj)
    let _ : (cokernel Φ_A).IsCoherent := inferInstance
    let _ : (cokernel Φ_B).IsCoherent := inferInstance
    valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_A) ht_A (Fin.cons ℬ₂ ℳs) -
        valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_A) ht_A (Fin.cons ℬ₁ ℳs) =
      valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B (Fin.cons 𝒜₂ ℳs) -
        valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B (Fin.cons 𝒜₁ ℳs) := by
  intro R _ _ _ _ _ _ _ _
  let D : InvertibleSheaf 𝒳 := ℬ₁.dual.tensorProduct ℬ₂.dual
  obtain ⟨e₁⟩ := dual_tensorProduct_dual_iso_dual_right ℬ₁ ℬ₂
  obtain ⟨e₂⟩ := dual_tensorProduct_dual_iso_dual_left ℬ₁ ℬ₂
  have _ : D.obj.IsLocallyFree := ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj D).property.1
  have _ : D.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := D.obj)
  have _ : Mono (D.obj ◁ Φ_B) := mono_tensor_left_invertible D Φ_B
  let Φ_B' : ℬ₂.dual.obj ⟶ ℬ₁.dual.obj := e₁.inv ≫ (D.obj ◁ Φ_B) ≫ e₂.hom
  have _ : Mono Φ_B' := inferInstance
  let 𝒬_B' := cokernel Φ_B'
  have _ : (D.obj ⊗ ℬ₁.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) D ℬ₁.obj
  have _ : (D.obj ⊗ ℬ₂.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) D ℬ₂.obj
  have _ : ℬ₂.dual.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℬ₂.dual.obj)
  have _ : ℬ₁.dual.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℬ₁.dual.obj)
  have _ : ℬ₂.dual.obj.IsCoherent := inferInstance
  have _ : ℬ₁.dual.obj.IsCoherent := inferInstance
  have _ : 𝒜₁.obj.IsCoherent := inferInstance
  have _ : 𝒜₂.obj.IsCoherent := inferInstance
  have _ : 𝒬_B'.IsCoherent := inferInstance
  have _ : (D.obj ⊗ cokernel Φ_B).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) D (cokernel Φ_B)
  let _ : PreservesColimit (Limits.parallelPair Φ_B 0) (MonoidalCategory.tensorLeft D.obj) :=
    inferInstance
  have eQ_B' : 𝒬_B' ≅ D.obj ⊗ cokernel Φ_B :=
    cokernelConjugateIso e₁.symm e₂ (D.obj ◁ Φ_B) ≪≫ cokernelWhiskerLeftIso D Φ_B
  have ht_B' : IsBaseTorsion R 𝒳 𝒬_B' :=
    isBaseTorsion_of_iso eQ_B'.symm (isBaseTorsion_tensor_invertible D ht_B)
  -- Coherent instances on the tensor square
  have _ : (𝒜₁.obj ⊗ ℬ₂.dual.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₁ ℬ₂.dual.obj
  have _ : (𝒜₂.obj ⊗ ℬ₂.dual.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₂ ℬ₂.dual.obj
  have _ : (𝒜₁.obj ⊗ ℬ₁.dual.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₁ ℬ₁.dual.obj
  have _ : (𝒜₂.obj ⊗ ℬ₁.dual.obj).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₂ ℬ₁.dual.obj
  -- Four monomorphisms of the square
  let fA₁ : 𝒜₁.obj ⊗ ℬ₁.dual.obj ⟶ 𝒜₂.obj ⊗ ℬ₁.dual.obj :=
    Φ_A ▷ ℬ₁.dual.obj
  let fA₂ : 𝒜₁.obj ⊗ ℬ₂.dual.obj ⟶ 𝒜₂.obj ⊗ ℬ₂.dual.obj :=
    Φ_A ▷ ℬ₂.dual.obj
  let fB₁ : 𝒜₁.obj ⊗ ℬ₂.dual.obj ⟶ 𝒜₁.obj ⊗ ℬ₁.dual.obj :=
    𝒜₁.obj ◁ Φ_B'
  let fB₂ : 𝒜₂.obj ⊗ ℬ₂.dual.obj ⟶ 𝒜₂.obj ⊗ ℬ₁.dual.obj :=
    𝒜₂.obj ◁ Φ_B'
  have _ : ℬ₁.dual.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj ℬ₁.dual).property.1
  have _ : ℬ₂.dual.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj ℬ₂.dual).property.1
  have _ : 𝒜₁.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj 𝒜₁).property.1
  have _ : 𝒜₂.obj.IsLocallyFree :=
    ((InvertibleSheaf.toFiniteLocallyFree 𝒳).obj 𝒜₂).property.1
  have _ : Mono fA₁ := mono_tensor_right_invertible ℬ₁.dual Φ_A
  have _ : Mono fA₂ := mono_tensor_right_invertible ℬ₂.dual Φ_A
  have _ : Mono fB₁ := mono_tensor_left_invertible 𝒜₁ Φ_B'
  have _ : Mono fB₂ := mono_tensor_left_invertible 𝒜₂ Φ_B'
  have _ : (cokernel fA₁).IsCoherent := inferInstance
  have _ : (cokernel fA₂).IsCoherent := inferInstance
  have _ : (cokernel fB₁).IsCoherent := inferInstance
  have _ : (cokernel fB₂).IsCoherent := inferInstance
  have _ : (ℬ₁.dual.obj ⊗ cokernel Φ_A).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) ℬ₁.dual (cokernel Φ_A)
  have _ : (ℬ₂.dual.obj ⊗ cokernel Φ_A).IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) ℬ₂.dual (cokernel Φ_A)
  have _ : (𝒜₁.obj ⊗ 𝒬_B').IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₁ 𝒬_B'
  have _ : (𝒜₂.obj ⊗ 𝒬_B').IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₂ 𝒬_B'
  have eA₁ : cokernel fA₁ ≅ ℬ₁.dual.obj ⊗ cokernel Φ_A :=
    cokernelWhiskerRightIso ℬ₁.dual Φ_A ≪≫ β_ (cokernel Φ_A) ℬ₁.dual.obj
  have eA₂ : cokernel fA₂ ≅ ℬ₂.dual.obj ⊗ cokernel Φ_A :=
    cokernelWhiskerRightIso ℬ₂.dual Φ_A ≪≫ β_ (cokernel Φ_A) ℬ₂.dual.obj
  have eB₁ : cokernel fB₁ ≅ 𝒜₁.obj ⊗ 𝒬_B' := cokernelWhiskerLeftIso 𝒜₁ Φ_B'
  have eB₂ : cokernel fB₂ ≅ 𝒜₂.obj ⊗ 𝒬_B' := cokernelWhiskerLeftIso 𝒜₂ Φ_B'
  have htfA₁ : IsBaseTorsion R 𝒳 (cokernel fA₁) :=
    isBaseTorsion_of_iso eA₁.symm (isBaseTorsion_tensor_invertible ℬ₁.dual ht_A)
  have htfA₂ : IsBaseTorsion R 𝒳 (cokernel fA₂) :=
    isBaseTorsion_of_iso eA₂.symm (isBaseTorsion_tensor_invertible ℬ₂.dual ht_A)
  have htfB₁ : IsBaseTorsion R 𝒳 (cokernel fB₁) :=
    isBaseTorsion_of_iso eB₁.symm (isBaseTorsion_tensor_invertible 𝒜₁ ht_B')
  have htfB₂ : IsBaseTorsion R 𝒳 (cokernel fB₂) :=
    isBaseTorsion_of_iso eB₂.symm (isBaseTorsion_tensor_invertible 𝒜₂ ht_B')
  have hsq : fA₂ ≫ fB₂ = fB₁ ≫ fA₁ := by
    dsimp only [fA₂, fB₂, fB₁, fA₁]
    exact (MonoidalCategory.whisker_exchange Φ_A Φ_B').symm
  have hdiag₁ := valSnapperSheaf_cokernel_comp 𝒳 n fA₂ fB₂ htfA₂ htfB₂ ℳs
  have hdiag₂ := valSnapperSheaf_cokernel_comp 𝒳 n fB₁ fA₁ htfB₁ htfA₁ ℳs
  have hcongr_diag :
      valSnapperSheaf K 𝒳 n (cokernel (fA₂ ≫ fB₂))
        (isBaseTorsion_of_shortExact (cokernel_comp_shortExact fA₂ fB₂) htfA₂ htfB₂) ℳs =
      valSnapperSheaf K 𝒳 n (cokernel (fB₁ ≫ fA₁))
        (isBaseTorsion_of_shortExact (cokernel_comp_shortExact fB₁ fA₁) htfB₁ htfA₁) ℳs :=
    valSnapperSheaf_congr_iso K 𝒳 n
      (eqToIso (congrArg
        (fun g : 𝒜₁.obj ⊗ ℬ₂.dual.obj ⟶ 𝒜₂.obj ⊗ ℬ₁.dual.obj ↦ cokernel g)
        hsq)) _ _ ℳs
  have hA₁_eq := valSnapperSheaf_congr_iso K 𝒳 n eA₁ htfA₁
    (isBaseTorsion_tensor_invertible ℬ₁.dual ht_A) ℳs
  have hA₂_eq := valSnapperSheaf_congr_iso K 𝒳 n eA₂ htfA₂
    (isBaseTorsion_tensor_invertible ℬ₂.dual ht_A) ℳs
  have hB₁_eq := valSnapperSheaf_congr_iso K 𝒳 n eB₁ htfB₁
    (isBaseTorsion_tensor_invertible 𝒜₁ ht_B') ℳs
  have hB₂_eq := valSnapperSheaf_congr_iso K 𝒳 n eB₂ htfB₂
    (isBaseTorsion_tensor_invertible 𝒜₂ ht_B') ℳs
  -- Unfold n + 1 via valSnapperSheaf_succ
  have hsA2 := valSnapperSheaf_succ K 𝒳 n (cokernel Φ_A) ht_A (Fin.cons ℬ₂ ℳs)
  have hsA1 := valSnapperSheaf_succ K 𝒳 n (cokernel Φ_A) ht_A (Fin.cons ℬ₁ ℳs)
  have hsB2 := valSnapperSheaf_succ K 𝒳 n 𝒬_B' ht_B' (Fin.cons 𝒜₂.dual ℳs)
  have hsB1 := valSnapperSheaf_succ K 𝒳 n 𝒬_B' ht_B' (Fin.cons 𝒜₁.dual ℳs)
  dsimp only at hsA2 hsA1 hsB2 hsB1
  have hcons_eq : ∀ (M : InvertibleSheaf 𝒳),
      (Fin.cons M ℳs : Fin (n + 1) → InvertibleSheaf 𝒳) 0 = M ∧
      (Fin.cons M ℳs : Fin (n + 1) → InvertibleSheaf 𝒳) ∘ Fin.succ = ℳs :=
    fun M ↦ ⟨rfl, funext fun i ↦ by simp⟩
  rw [(hcons_eq ℬ₂).1, (hcons_eq ℬ₂).2] at hsA2
  rw [(hcons_eq ℬ₁).1, (hcons_eq ℬ₁).2] at hsA1
  rw [(hcons_eq 𝒜₂.dual).1, (hcons_eq 𝒜₂.dual).2] at hsB2
  rw [(hcons_eq 𝒜₁.dual).1, (hcons_eq 𝒜₁.dual).2] at hsB1
  have _ : (𝒜₁.dual.dual.obj ⊗ 𝒬_B').IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₁.dual.dual 𝒬_B'
  have _ : (𝒜₂.dual.dual.obj ⊗ 𝒬_B').IsCoherent :=
    isCoherent_tensor_invertible_proj (R := R) 𝒜₂.dual.dual 𝒬_B'
  have hdd₁ : 𝒜₁.dual.dual.obj ⊗ 𝒬_B' ≅ 𝒜₁.obj ⊗ 𝒬_B' :=
    whiskerRightIso (Classical.choice (LineBundleClass.mk_eq_mk_iff.mp
      (show LineBundleClass.mk 𝒜₁.dual.dual = LineBundleClass.mk 𝒜₁ by
        rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]))) 𝒬_B'
  have hdd₂ : 𝒜₂.dual.dual.obj ⊗ 𝒬_B' ≅ 𝒜₂.obj ⊗ 𝒬_B' :=
    whiskerRightIso (Classical.choice (LineBundleClass.mk_eq_mk_iff.mp
      (show LineBundleClass.mk 𝒜₂.dual.dual = LineBundleClass.mk 𝒜₂ by
        rw [← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk, inv_inv]))) 𝒬_B'
  have hB1_dd := valSnapperSheaf_congr_iso K 𝒳 n hdd₁
    (isBaseTorsion_tensor_invertible 𝒜₁.dual.dual ht_B')
    (isBaseTorsion_tensor_invertible 𝒜₁ ht_B') ℳs
  have hB2_dd := valSnapperSheaf_congr_iso K 𝒳 n hdd₂
    (isBaseTorsion_tensor_invertible 𝒜₂.dual.dual ht_B')
    (isBaseTorsion_tensor_invertible 𝒜₂ ht_B') ℳs
  have hdiff_B' :
      valSnapperSheaf K 𝒳 (n + 1) 𝒬_B' ht_B' (Fin.cons 𝒜₁.dual ℳs) -
        valSnapperSheaf K 𝒳 (n + 1) 𝒬_B' ht_B' (Fin.cons 𝒜₂.dual ℳs) =
      valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_A) ht_A (Fin.cons ℬ₂ ℳs) -
        valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_A) ht_A (Fin.cons ℬ₁ ℳs) := by
    linarith [hdiag₁, hdiag₂, hcongr_diag, hA₁_eq, hA₂_eq, hB₁_eq, hB₂_eq,
      hsA2, hsA1, hsB2, hsB1, hB1_dd, hB2_dd]
  -- Replace 𝒬_B' by 𝒬_B via tensoring by D, and 𝒜ᵢ.dual by -𝒜ᵢ
  have hdim_B : topologicalKrullDim (specialFiberSupport R (cokernel Φ_B) :
      Set (specialFiber R 𝒳)) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hn]; exact specialFiberSupport_dim_le h𝒳 (cokernel Φ_B)
  have hdim_B' : topologicalKrullDim (specialFiberSupport R 𝒬_B' :
      Set (specialFiber R 𝒳)) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hn]; exact specialFiberSupport_dim_le h𝒳 𝒬_B'
  have htens_B : ∀ ℒs : Fin (n + 1) → InvertibleSheaf 𝒳,
      valSnapperSheaf K 𝒳 (n + 1) 𝒬_B' ht_B' ℒs =
        valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B ℒs := fun ℒs ↦ by
    rw [valSnapperSheaf_congr_iso K 𝒳 (n + 1) eQ_B' ht_B'
      (isBaseTorsion_tensor_invertible D ht_B) ℒs]
    exact valSnapperSheaf_tensor_invertible_eq K 𝒳 D (cokernel Φ_B) ht_B hdim_B ℒs
  have hneg_slot : ∀ (A : InvertibleSheaf 𝒳),
      valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B (Fin.cons A.dual ℳs) =
        -valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B (Fin.cons A ℳs) := fun A ↦ by
    have hadd := valSnapperSheaf_cons_tensorProduct K 𝒳 (cokernel Φ_B) ht_B hdim_B
      A A.dual ℳs
    have hcongr_triv :
        valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B
            (Fin.cons (A.tensorProduct A.dual) ℳs) =
          valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B
            (Fin.cons (InvertibleSheaf.trivial 𝒳) ℳs) :=
      valSnapperSheaf_congr_mk K 𝒳 (n + 1) (cokernel Φ_B) ht_B fun i ↦ by
        refine Fin.cases ?_ (fun _ ↦ rfl) i
        simp only [Fin.cons_zero]
        rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel,
          LineBundleClass.mk_trivial]
    have htriv0 :
        valSnapperSheaf K 𝒳 (n + 1) (cokernel Φ_B) ht_B
            (Fin.cons (InvertibleSheaf.trivial 𝒳) ℳs) = 0 := by
      have hs := valSnapperSheaf_succ K 𝒳 n (cokernel Φ_B) ht_B
        (Fin.cons (InvertibleSheaf.trivial 𝒳) ℳs)
      dsimp only at hs
      rw [(hcons_eq _).1, (hcons_eq _).2] at hs
      let et := Classical.choice (LineBundleClass.mk_eq_mk_iff.mp
        (show LineBundleClass.mk (InvertibleSheaf.trivial 𝒳).dual =
            LineBundleClass.mk (InvertibleSheaf.trivial 𝒳) by
          rw [← LineBundleClass.inv_mk, LineBundleClass.mk_trivial, inv_one]))
      have _ : ((InvertibleSheaf.trivial 𝒳).dual.obj ⊗ cokernel Φ_B).IsCoherent :=
        isCoherent_tensor_invertible_proj (R := R) (InvertibleSheaf.trivial 𝒳).dual
          (cokernel Φ_B)
      have heu : (InvertibleSheaf.trivial 𝒳).dual.obj ⊗ cokernel Φ_B ≅ cokernel Φ_B :=
        whiskerRightIso (et ≪≫ InvertibleSheaf.trivialObjIsoUnit 𝒳) (cokernel Φ_B) ≪≫
          λ_ (cokernel Φ_B)
      have hc := valSnapperSheaf_congr_iso K 𝒳 n heu
        (isBaseTorsion_tensor_invertible (InvertibleSheaf.trivial 𝒳).dual ht_B) ht_B ℳs
      linarith [hs, hc]
    linarith [hadd, hcongr_triv, htriv0]
  rw [htens_B, htens_B, hneg_slot 𝒜₁, hneg_slot 𝒜₂] at hdiff_B'
  linarith

end IBPSymmetry

end AlgebraicGeometry.CokernelSnapper
