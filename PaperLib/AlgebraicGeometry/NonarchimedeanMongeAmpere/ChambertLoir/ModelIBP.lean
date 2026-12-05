module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ModelIndependence
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CokernelCaseA

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Helpers
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SpecialFiberFormula
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelLattice
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Basic

/-!
# Extension, Stalk Evaluation, and Shilov Integral Formula for Model Measures

Establishes generic-fiber extension, Shilov-point stalk evaluation, and the Shilov integral
formula for algebraic model measures:

1. **Extension and stalk evaluation**: extending generic-fiber isomorphisms
   `jY^* ℒ₂ ≅ jY^* ℒ₁` by `ϖ^N` via `exists_pow_extend_hom` yields a monomorphism
   `Φ : ℒ₂.obj ⟶ ℒ₁.obj` with base-torsion cokernel, and
   `-Real.log (q_ξ.seminorm (toRes (iB ξ a_ξ)))` equals
   `m₂.relPotential m₁ q_ξ + N * (-Real.log ‖ϖ‖)` at every Shilov point `q_ξ`.
2. **Shilov integral formula**: on a projective integral model `(Y, 𝒴)` dominating a separating
   model `(X, 𝒳₁)`, `∫ f d(algModelMeasure K Ls ms)` equals the weighted Shilov sum over
   `topSpecialFiberPoints K Y 𝒴 h𝒴`, and is invariant under birational `K`-morphisms.

## Main results

- `AlgebraicGeometry.ModelIBP.exists_pow_extend_iso_with_torsion`: extends a generic-fiber
  isomorphism of invertible sheaves by a power of `ϖ` to a monomorphism with base-torsion cokernel.
- `AlgebraicGeometry.ModelIBP.shilov_ratio_eval`: evaluates the stalk ratio of an extended
  morphism at a Shilov point in terms of the relative potential of the induced model metrics.
- `AlgebraicGeometry.ModelIBP.integralContinuous_algModelMeasure_eq_sum_shilov`: expresses the
  integral against `algModelMeasure` as a weighted sum over top-dimensional special fiber points.
- `AlgebraicGeometry.ModelIBP.integralContinuous_algModelMeasure_birational`: proves birational
  invariance of integrals against `algModelMeasure`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter MeasureTheory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentExact AlgebraicGeometry.CokernelSnapper
open AlgebraicGeometry.CokernelEval AlgebraicGeometry.CokernelBound
open AlgebraicGeometry.CokernelCaseA
open scoped BigOperators Cardinal ENNReal NNReal Topology

namespace AlgebraicGeometry.ModelIBP

section GenericExtensionAndStalkEval

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma pullback_scalarEndo {Y 𝒳 : Scheme.{u}} (j : Y ⟶ 𝒳) (a : Γ(𝒳, ⊤))
    (ℒ : 𝒳.Modules) :
    (Scheme.Modules.pullback j).map (scalarEndo a ℒ) =
      scalarEndo (j.appTop a) ((Scheme.Modules.pullback j).obj ℒ) := by
  apply Scheme.Modules.pullback_hom_ext
  intro W s
  rw [Scheme.Hom.pullbackSections_naturality, scalarEndo_app, map_smulₛₗ, scalarEndo_app]
  congr 1
  have h1 := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : W ≤ ⊤)).op) a
  exact h1

private lemma gmUniformizer_eq_baseRingToGlobalSections
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) :
    gmUniformizer K 𝒳 ϖ =
      Scheme.Modules.baseRingToGlobalSections (NormedField.valuationSubring K) 𝒳 ϖ := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply]
  rfl

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma scalarEndo_eq_globalSectionsSmul {𝒳 : Scheme.{u}} (a : Γ(𝒳, ⊤))
    (ℳ : 𝒳.Modules) :
    scalarEndo a ℳ = ℳ.globalSectionsSmul a := by
  ext U s
  rw [scalarEndo_app, Scheme.Modules.globalSectionsSmul_app]
  rfl

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma isIso_scalarEndo_unit {Y : Scheme.{u}} {a : Γ(Y, ⊤)} (ha : IsUnit a)
    (M : Y.Modules) : IsIso (scalarEndo a M) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨scalarEndo (u⁻¹ : Γ(Y, ⊤)ˣ).1 M, ?_, ?_⟩
  · rw [scalarEndo_mul, ← hu]
    ext U s
    simp only [Units.inv_mul, map_one, scalarEndo_app, one_smul, Scheme.Modules.Hom.id_app]
    rfl
  · rw [scalarEndo_mul, ← hu]
    ext U s
    simp only [Units.mul_inv, map_one, scalarEndo_app, one_smul, Scheme.Modules.Hom.id_app]
    rfl

private lemma jY_appTop_gmUniformizer_isUnit {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))] {jY : Y ⟶ 𝒴}
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY) {ϖ : NormedField.valuationSubring K}
    (hϖ0 : (ϖ : K) ≠ 0) (N : ℕ) :
    IsUnit (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N)) := by
  rw [map_pow, j_appTop_modelUniformizer h𝒴 ϖ]
  exact (((IsUnit.mk0 (ϖ : K) hϖ0).map (Scheme.ΓSpecIso (.of K)).inv.hom).map
    (Y ↘ Spec (.of K)).appTop.hom).pow N

private lemma mono_of_exists_pow_extend {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))] {jY : Y ⟶ 𝒴}
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    {ϖ : NormedField.valuationSubring K} (hϖ0 : (ϖ : K) ≠ 0)
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒴} {L_Y : InvertibleSheaf Y}
    (e₁ : (InvertibleSheaf.pullback jY).obj ℒ₁ ≅ L_Y)
    (e₂ : (InvertibleSheaf.pullback jY).obj ℒ₂ ≅ L_Y)
    {N : ℕ} {Φ : ℒ₂.obj ⟶ ℒ₁.obj}
    (hΦ : (Scheme.Modules.pullback jY).map Φ =
      (e₂.hom.hom ≫ e₁.inv.hom) ≫
        scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))
          ((Scheme.Modules.pullback jY).obj ℒ₁.obj)) :
    Mono Φ := by
  have he₂ : e₂.inv.hom ≫ e₂.hom.hom = 𝟙 L_Y.obj :=
    congrArg (fun f ↦ f.hom) e₂.inv_hom_id
  have he₁ : e₁.inv.hom ≫ e₁.hom.hom = 𝟙 L_Y.obj :=
    congrArg (fun f ↦ f.hom) e₁.inv_hom_id
  have he₁' : e₁.hom.hom ≫ e₁.inv.hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom) e₁.hom_inv_id
  have he₂' : e₂.hom.hom ≫ e₂.inv.hom = 𝟙 _ :=
    congrArg (fun f ↦ f.hom) e₂.hom_inv_id
  have h_iso2 : IsIso (scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))
      ((Scheme.Modules.pullback jY).obj ℒ₁.obj)) :=
    isIso_scalarEndo_unit (jY_appTop_gmUniformizer_isUnit h𝒴 hϖ0 N) _
  let ψ : (Scheme.Modules.pullback jY).obj ℒ₂.obj ⟶
      (Scheme.Modules.pullback jY).obj ℒ₁.obj := e₂.hom.hom ≫ e₁.inv.hom
  let ψ' : (Scheme.Modules.pullback jY).obj ℒ₁.obj ⟶
      (Scheme.Modules.pullback jY).obj ℒ₂.obj := e₁.hom.hom ≫ e₂.inv.hom
  have hψ1 : ψ ≫ ψ' = 𝟙 ((Scheme.Modules.pullback jY).obj ℒ₂.obj) := by
    change (e₂.hom.hom ≫ e₁.inv.hom) ≫ (e₁.hom.hom ≫ e₂.inv.hom) = _
    rw [Category.assoc, ← Category.assoc e₁.inv.hom e₁.hom.hom, he₁,
      Category.id_comp, he₂']; rfl
  have hψ2 : ψ' ≫ ψ = 𝟙 ((Scheme.Modules.pullback jY).obj ℒ₁.obj) := by
    change (e₁.hom.hom ≫ e₂.inv.hom) ≫ (e₂.hom.hom ≫ e₁.inv.hom) = _
    rw [Category.assoc, ← Category.assoc e₂.inv.hom e₂.hom.hom, he₂,
      Category.id_comp, he₁']; rfl
  have h_iso_map : IsIso ((Scheme.Modules.pullback jY).map Φ) := by
    obtain ⟨sInv, hs1, hs2⟩ := h_iso2.out
    change (Scheme.Modules.pullback jY).map Φ = ψ ≫ _ at hΦ
    rw [hΦ]
    refine ⟨sInv ≫ ψ', ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc (scalarEndo _ _) sInv,
        hs1, Category.id_comp, hψ1]
    · rw [Category.assoc, ← Category.assoc ψ' ψ, hψ2, Category.id_comp, hs2]
  refine ⟨fun {M} f g hfg ↦ ?_⟩
  ext W m
  apply h𝒴.pullbackSections_injective ℒ₂ W
  have h1 : ((Scheme.Modules.pullback jY).map Φ).app (jY ⁻¹ᵁ W)
      (jY.pullbackSections ℒ₂.obj W (f.app W m)) =
      ((Scheme.Modules.pullback jY).map Φ).app (jY ⁻¹ᵁ W)
        (jY.pullbackSections ℒ₂.obj W (g.app W m)) := by
    rw [Scheme.Hom.pullbackSections_naturality jY ℒ₂.obj W Φ (f.app W m),
      Scheme.Hom.pullbackSections_naturality jY ℒ₂.obj W Φ (g.app W m)]
    have hf : (f ≫ Φ).app W m = (g ≫ Φ).app W m :=
      congrArg (fun u : M ⟶ ℒ₁.obj ↦ u.app W m) hfg
    exact congrArg (jY.pullbackSections ℒ₁.obj W) hf
  have hcancel : Function.Injective
      (((Scheme.Modules.pullback jY).map Φ).app (jY ⁻¹ᵁ W)) :=
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullback jY).map Φ).app (jY ⁻¹ᵁ W))).1
  exact hcancel h1

theorem exists_pow_extend_iso_with_torsion {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))] {jY : Y ⟶ 𝒴}
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    {ϖ : NormedField.valuationSubring K} (hϖ0 : (ϖ : K) ≠ 0)
    [IsLocalization.Away ϖ K]
    (ℒ₁ ℒ₂ : InvertibleSheaf 𝒴) {L_Y : InvertibleSheaf Y}
    (e₁ : (InvertibleSheaf.pullback jY).obj ℒ₁ ≅ L_Y)
    (e₂ : (InvertibleSheaf.pullback jY).obj ℒ₂ ≅ L_Y) :
    ∃ (N : ℕ) (Φ : ℒ₂.obj ⟶ ℒ₁.obj),
      Mono Φ ∧
      IsBaseTorsion (NormedField.valuationSubring K) 𝒴 (cokernel Φ) ∧
      (Scheme.Modules.pullback jY).map Φ =
        (e₂.hom.hom ≫ e₁.inv.hom) ≫
          scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))
            ((Scheme.Modules.pullback jY).obj ℒ₁.obj) := by
  let R := NormedField.valuationSubring K
  let ψ : (Scheme.Modules.pullback jY).obj ℒ₂.obj ⟶
      (Scheme.Modules.pullback jY).obj ℒ₁.obj :=
    e₂.hom.hom ≫ e₁.inv.hom
  let ψ' : (Scheme.Modules.pullback jY).obj ℒ₁.obj ⟶
      (Scheme.Modules.pullback jY).obj ℒ₂.obj :=
    e₁.hom.hom ≫ e₂.inv.hom
  obtain ⟨N, Φ, hΦ⟩ := exists_pow_extend_hom h𝒴 (ϖ := ϖ) ℒ₁ ℒ₂ ψ
  obtain ⟨M, Φ', hΦ'⟩ := exists_pow_extend_hom h𝒴 (ϖ := ϖ) ℒ₂ ℒ₁ ψ'
  have hMono : Mono Φ := mono_of_exists_pow_extend h𝒴 hϖ0 e₁ e₂ hΦ
  have hψ_comp : ψ' ≫ ψ = 𝟙 ((Scheme.Modules.pullback jY).obj ℒ₁.obj) := by
    dsimp only [ψ', ψ]
    have he₂ : e₂.inv.hom ≫ e₂.hom.hom = 𝟙 L_Y.obj :=
      congrArg (fun f ↦ f.hom) e₂.inv_hom_id
    have he₁ : e₁.hom.hom ≫ e₁.inv.hom =
        𝟙 ((Scheme.Modules.pullback jY).obj ℒ₁.obj) :=
      congrArg (fun f ↦ f.hom) e₁.hom_inv_id
    change e₁.hom.hom ≫ (e₂.inv.hom ≫ e₂.hom.hom) ≫ e₁.inv.hom = _
    rw [he₂, Category.id_comp]
    exact he₁
  have hcomp_pb : (Scheme.Modules.pullback jY).map (Φ' ≫ Φ) =
      (Scheme.Modules.pullback jY).map
        (scalarEndo ((gmUniformizer K 𝒴 ϖ) ^ (N + M)) ℒ₁.obj) := by
    have hnat : scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ M))
        ((Scheme.Modules.pullback jY).obj ℒ₂.obj) ≫ ψ =
        ψ ≫ scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ M))
          ((Scheme.Modules.pullback jY).obj ℒ₁.obj) :=
      (scalarEndo_naturality _ ψ).symm
    rw [Functor.map_comp, hΦ', hΦ, Category.assoc ψ' (scalarEndo _ _) _,
      ← Category.assoc (scalarEndo _ _) ψ _, hnat,
      Category.assoc, ← Category.assoc ψ' ψ _, hψ_comp, Category.id_comp,
      scalarEndo_mul, ← map_mul, ← pow_add, ← pullback_scalarEndo]
  have hcomp_eq : Φ' ≫ Φ = scalarEndo ((gmUniformizer K 𝒴 ϖ) ^ (N + M)) ℒ₁.obj := by
    ext W s
    apply h𝒴.pullbackSections_injective ℒ₁ W
    rw [← Scheme.Hom.pullbackSections_naturality, ← Scheme.Hom.pullbackSections_naturality,
      hcomp_pb]
  have htΦ : IsBaseTorsion R 𝒴 (cokernel Φ) := by
    refine ⟨ϖ ^ (N + M), pow_ne_zero (N + M) (fun h ↦ hϖ0 (congrArg Subtype.val h)), ?_⟩
    rw [← cancel_epi (cokernel.π Φ), ← Scheme.Modules.globalSectionsSmul_naturality,
      Limits.comp_zero, map_pow, ← gmUniformizer_eq_baseRingToGlobalSections,
      ← scalarEndo_eq_globalSectionsSmul, ← hcomp_eq, Category.assoc, cokernel.condition,
      Limits.comp_zero]
  exact ⟨N, Φ, hMono, htΦ, hΦ⟩

private lemma seminorm_toRes_iB_unit_eq_one {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [IsIntegral 𝒴] {jY : Y ⟶ 𝒴}
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    {p : Y.BerkovichAnalytification K} (hp : p.point = genericPoint Y)
    {ξ : 𝒴} (hrc : reductionCenter h𝒴 p = ξ)
    (u : (𝒴.presheaf.stalk ξ)ˣ) :
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : 𝒴.presheaf.stalk ξ →+* Y.functionField :=
      jY.functionFieldMap.hom.comp
        (algebraMap (𝒴.presheaf.stalk ξ) 𝒴.functionField)
    let toRes : Y.functionField →+* Y.residueField p.point :=
      (Y.residueFieldCongr hp.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
    p.seminorm (toRes (iB u.1)) = 1 := by
  intro _ iB toRes
  subst hrc
  obtain ⟨𝒰, hξ𝒰, s, hs⟩ := 𝒴.presheaf.exists_germ_eq u.1
  obtain ⟨𝒱, hξ𝒱, s', hs'⟩ := 𝒴.presheaf.exists_germ_eq (u⁻¹).1
  have hle1 : p.seminorm (toRes (iB u.1)) ≤ 1 := by
    have h1 := evalNorm_pullback_le_one_of_mem_reductionCenter h𝒴 p s hξ𝒰
    have hp_mem : p.point ∈ jY ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒴 hξ𝒰
    rw [Y.evalNorm_of_mem _ hp_mem] at h1
    have hgen_mem : genericPoint Y ∈ jY ⁻¹ᵁ 𝒰 := hp ▸ hp_mem
    have _ : Nonempty 𝒰 := ⟨⟨reductionCenter h𝒴 p, hξ𝒰⟩⟩
    have _ : Nonempty (jY ⁻¹ᵁ 𝒰) := ⟨⟨genericPoint Y, hgen_mem⟩⟩
    have hgerm : iB u.1 =
        Y.presheaf.germ (jY ⁻¹ᵁ 𝒰) (genericPoint Y) hgen_mem (jY.app 𝒰 s) := by
      dsimp only [iB]
      rw [← hs, RingHom.comp_apply,
        Scheme.algebraMap_germ_eq_germToFunctionField 𝒴 hξ𝒰 s]
      exact ConcreteCategory.congr_hom (jY.germToFunctionField_functionFieldMap 𝒰) s
    rw [hgerm]
    have hev : toRes
        (Y.presheaf.germ (jY ⁻¹ᵁ 𝒰) (genericPoint Y) hgen_mem (jY.app 𝒰 s)) =
        Y.evaluation (jY ⁻¹ᵁ 𝒰) p.point hp_mem (jY.app 𝒰 s) := by
      have hgen : ∀ {x y : Y} (h : x = y) (hx : x ∈ jY ⁻¹ᵁ 𝒰)
          (hy : y ∈ jY ⁻¹ᵁ 𝒰),
          (Y.residueFieldCongr h).hom (Y.evaluation (jY ⁻¹ᵁ 𝒰) x hx (jY.app 𝒰 s)) =
            Y.evaluation (jY ⁻¹ᵁ 𝒰) y hy (jY.app 𝒰 s) := by
        rintro x _ rfl _ _; simp
      exact hgen hp.symm hgen_mem hp_mem
    rwa [hev]
  have hle2 : p.seminorm (toRes (iB (u⁻¹).1)) ≤ 1 := by
    have h2 := evalNorm_pullback_le_one_of_mem_reductionCenter h𝒴 p s' hξ𝒱
    have hp_mem : p.point ∈ jY ⁻¹ᵁ 𝒱 := mem_of_reductionCenter_mem h𝒴 hξ𝒱
    rw [Y.evalNorm_of_mem _ hp_mem] at h2
    have hgen_mem : genericPoint Y ∈ jY ⁻¹ᵁ 𝒱 := hp ▸ hp_mem
    have _ : Nonempty 𝒱 := ⟨⟨reductionCenter h𝒴 p, hξ𝒱⟩⟩
    have _ : Nonempty (jY ⁻¹ᵁ 𝒱) := ⟨⟨genericPoint Y, hgen_mem⟩⟩
    have hgerm : iB (u⁻¹).1 =
        Y.presheaf.germ (jY ⁻¹ᵁ 𝒱) (genericPoint Y) hgen_mem (jY.app 𝒱 s') := by
      dsimp only [iB]
      rw [← hs', RingHom.comp_apply,
        Scheme.algebraMap_germ_eq_germToFunctionField 𝒴 hξ𝒱 s']
      exact ConcreteCategory.congr_hom (jY.germToFunctionField_functionFieldMap 𝒱) s'
    rw [hgerm]
    have hev : toRes
        (Y.presheaf.germ (jY ⁻¹ᵁ 𝒱) (genericPoint Y) hgen_mem (jY.app 𝒱 s')) =
        Y.evaluation (jY ⁻¹ᵁ 𝒱) p.point hp_mem (jY.app 𝒱 s') := by
      have hgen : ∀ {x y : Y} (h : x = y) (hx : x ∈ jY ⁻¹ᵁ 𝒱)
          (hy : y ∈ jY ⁻¹ᵁ 𝒱),
          (Y.residueFieldCongr h).hom (Y.evaluation (jY ⁻¹ᵁ 𝒱) x hx (jY.app 𝒱 s')) =
            Y.evaluation (jY ⁻¹ᵁ 𝒱) y hy (jY.app 𝒱 s') := by
        rintro x _ rfl _ _; simp
      exact hgen hp.symm hgen_mem hp_mem
    rwa [hev]
  have hmul : p.seminorm (toRes (iB u.1)) * p.seminorm (toRes (iB (u⁻¹).1)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one]
  nlinarith [apply_nonneg p.seminorm (toRes (iB u.1)),
    apply_nonneg p.seminorm (toRes (iB (u⁻¹).1))]

private lemma stalk_basis_unit {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R) {s : M}
    (hs : ∃ r : R, r • s = e.symm 1) : IsUnit (e s) := by
  obtain ⟨r, hr⟩ := hs
  refine ⟨⟨e s, r, ?_, ?_⟩, rfl⟩
  · have h1 := congrArg e hr
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_comm] at h1
    exact h1
  · have h1 := congrArg e hr
    rw [map_smul, e.apply_symm_apply, smul_eq_mul] at h1
    exact h1

private lemma germ_trivializationGenerator_span_stalk {𝒴 : Scheme.{u}} (x : 𝒴)
    (ℒ : InvertibleSheaf 𝒴) {𝒰 : 𝒴.Opens} (hx : x ∈ 𝒰) (s : Γ(ℒ.obj, 𝒰))
    (hs : 𝒰 ≤ ℒ.obj.nonvanishingLocus s) (m : ℒ.obj.presheaf.stalk x) :
    ∃ r : 𝒴.presheaf.stalk x, r • ℒ.obj.presheaf.germ 𝒰 x hx s = m := by
  obtain ⟨𝒱, hx𝒱, t, rfl⟩ := ℒ.obj.presheaf.exists_germ_eq m
  have hle : 𝒰 ⊓ 𝒱 ≤ ℒ.obj.nonvanishingLocus
      (ℒ.obj.presheaf.map
        (homOfLE (inf_le_left : 𝒰 ⊓ 𝒱 ≤ 𝒰)).op s) := fun y hy ↦ by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact ⟨hy, hs hy.1⟩
  obtain ⟨c, hc⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hle
    (ℒ.obj.presheaf.map (homOfLE (inf_le_right : 𝒰 ⊓ 𝒱 ≤ 𝒱)).op t)
  have hxUV : x ∈ 𝒰 ⊓ 𝒱 := ⟨hx, hx𝒱⟩
  refine ⟨𝒴.presheaf.germ (𝒰 ⊓ 𝒱) x hxUV c, ?_⟩
  rw [← ConcreteCategory.congr_hom
      (ℒ.obj.presheaf.germ_res (homOfLE inf_le_left) x hxUV) s,
    ← ConcreteCategory.congr_hom
      (ℒ.obj.presheaf.germ_res (homOfLE inf_le_right) x hxUV) t]
  have hsmul : 𝒴.presheaf.germ (𝒰 ⊓ 𝒱) x hxUV c •
      ℒ.obj.presheaf.germ (𝒰 ⊓ 𝒱) x hxUV
        (ℒ.obj.presheaf.map (homOfLE (inf_le_left : 𝒰 ⊓ 𝒱 ≤ 𝒰)).op s) =
      ℒ.obj.presheaf.germ (𝒰 ⊓ 𝒱) x hxUV
        (c • ℒ.obj.presheaf.map (homOfLE (inf_le_left : 𝒰 ⊓ 𝒱 ≤ 𝒰)).op s) :=
    (ℒ.obj.germ_smul x (𝒰 ⊓ 𝒱) hxUV c _).symm
  dsimp only at hc
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hsmul, hc]

theorem shilov_ratio_eval {Y 𝒴 : Scheme.{u}} [Y.Over (Spec (.of K))]
    [𝒴.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Y] [IsIntegral 𝒴] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {jY : Y ⟶ 𝒴} (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    {ϖ : NormedField.valuationSubring K} (hϖ0 : (ϖ : K) ≠ 0)
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒴} {L_Y : InvertibleSheaf Y}
    (e₁ : (InvertibleSheaf.pullback jY).obj ℒ₁ ≅ L_Y)
    (e₂ : (InvertibleSheaf.pullback jY).obj ℒ₂ ≅ L_Y)
    {m₁ m₂ : ContinuousMetric K L_Y}
    (hm₁ : IsInducedByModel h𝒴 ℒ₁ e₁ m₁)
    (hm₂ : IsInducedByModel h𝒴 ℒ₂ e₂ m₂)
    {N : ℕ} {Φ : ℒ₂.obj ⟶ ℒ₁.obj}
    (hΦ : (Scheme.Modules.pullback jY).map Φ =
      (e₂.hom.hom ≫ e₁.inv.hom) ≫
        scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))
          ((Scheme.Modules.pullback jY).obj ℒ₁.obj))
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (eS₁ : ℒ₁.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1]
      𝒴.presheaf.stalk ξ.1)
    (eS₂ : ℒ₂.obj.presheaf.stalk ξ.1 ≃ₗ[𝒴.presheaf.stalk ξ.1]
      𝒴.presheaf.stalk ξ.1) :
    let _ : IsOpenImmersion jY := isOpenImmersion_of_isProperFlatModelOver K h𝒴
    let iB : 𝒴.presheaf.stalk ξ.1 →+* Y.functionField :=
      jY.functionFieldMap.hom.comp (algebraMap (𝒴.presheaf.stalk ξ.1) 𝒴.functionField)
    let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
    let hq_gen : q_ξ.point = genericPoint Y :=
      (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.1
    let toRes : Y.functionField →+* Y.residueField q_ξ.point :=
      (Y.residueFieldCongr hq_gen.symm).hom.hom.comp (Y.residue (genericPoint Y)).hom
    let a_ξ := eS₁ (stalkMapLinear ξ.1 Φ (eS₂.symm 1));
    -Real.log (q_ξ.seminorm (toRes (iB a_ξ))) =
      m₂.relPotential m₁ q_ξ + (N : ℝ) * (-Real.log ‖(ϖ : K)‖) := by
  intro _ iB hξ_sf hξ_tr q_ξ hq_gen toRes a_ξ
  have hq_rc : reductionCenter h𝒴 q_ξ = ξ.1 :=
    (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec.2
  obtain ⟨𝒰₀, s₁₀, s₂₀, hs₁₀, hs₂₀⟩ :=
    ModelMetric.exists_localFramePair ℒ₁ ℒ₂ ξ.1
  let 𝒰 := ℒ₁.obj.nonvanishingLocus s₁₀ ⊓ ℒ₂.obj.nonvanishingLocus s₂₀
  have h𝒰_le : 𝒰 ≤ 𝒰₀ := inf_le_left.trans (ℒ₁.obj.nonvanishingLocus_le s₁₀)
  let s₁ := ℒ₁.obj.presheaf.map (homOfLE h𝒰_le).op s₁₀
  let s₂ := ℒ₂.obj.presheaf.map (homOfLE h𝒰_le).op s₂₀
  have hξ𝒰 : ξ.1 ∈ 𝒰 := ⟨hs₁₀, hs₂₀⟩
  have hs₁ : 𝒰 ≤ ℒ₁.obj.nonvanishingLocus s₁ := fun y hy ↦ by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hy, hy.1⟩
  have hs₂ : 𝒰 ≤ ℒ₂.obj.nonvanishingLocus s₂ := fun y hy ↦ by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact ⟨hy, hy.2⟩
  obtain ⟨f, hf⟩ :=
    Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hs₁ (Φ.app 𝒰 s₂)
  dsimp only at hf
  have hunit1 : IsUnit (eS₁ (ℒ₁.obj.presheaf.germ 𝒰 ξ.1 hξ𝒰 s₁)) :=
    stalk_basis_unit eS₁
      (germ_trivializationGenerator_span_stalk ξ.1 ℒ₁ hξ𝒰 s₁ hs₁ _)
  have hunit2 : IsUnit (eS₂ (ℒ₂.obj.presheaf.germ 𝒰 ξ.1 hξ𝒰 s₂)) :=
    stalk_basis_unit eS₂
      (germ_trivializationGenerator_span_stalk ξ.1 ℒ₂ hξ𝒰 s₂ hs₂ _)
  obtain ⟨u₁, hu₁⟩ := hunit1
  obtain ⟨u₂, hu₂⟩ := hunit2
  have ha_eq : a_ξ = (u₂⁻¹).1 * 𝒴.presheaf.germ 𝒰 ξ.1 hξ𝒰 f * u₁.1 := by
    have heS₂_inv :
        eS₂.symm 1 = (u₂⁻¹).1 • ℒ₂.obj.presheaf.germ 𝒰 ξ.1 hξ𝒰 s₂ := by
      apply eS₂.injective
      rw [eS₂.apply_symm_apply, map_smul, ← hu₂, smul_eq_mul, Units.inv_mul]
    have hst : stalkMapLinear ξ.1 Φ (ℒ₂.obj.presheaf.germ 𝒰 ξ.1 hξ𝒰 s₂) =
        𝒴.presheaf.germ 𝒰 ξ.1 hξ𝒰 f •
          ℒ₁.obj.presheaf.germ 𝒰 ξ.1 hξ𝒰 s₁ := by
      rw [stalkMapLinear_germ ξ.1 Φ 𝒰 hξ𝒰 s₂, ← hf,
        ℒ₁.obj.germ_smul ξ.1 𝒰 hξ𝒰 f s₁]
    dsimp only [a_ξ]
    rw [heS₂_inv, map_smul, hst, map_smul, map_smul, ← hu₁, smul_eq_mul, smul_eq_mul]
    ring
  have hseminorm_a : q_ξ.seminorm (toRes (iB a_ξ)) =
      q_ξ.seminorm (toRes (iB (𝒴.presheaf.germ 𝒰 ξ.1 hξ𝒰 f))) := by
    rw [ha_eq, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    have hq_u1 := seminorm_toRes_iB_unit_eq_one h𝒴 hq_gen hq_rc u₁
    have hq_u2 := seminorm_toRes_iB_unit_eq_one h𝒴 hq_gen hq_rc (u₂⁻¹)
    rw [hq_u1, hq_u2, one_mul, mul_one]
  have hp_mem : q_ξ.point ∈ jY ⁻¹ᵁ 𝒰 :=
    mem_of_reductionCenter_mem h𝒴 (hq_rc.symm ▸ hξ𝒰)
  have hgen_mem : genericPoint Y ∈ jY ⁻¹ᵁ 𝒰 := hq_gen ▸ hp_mem
  have _ : Nonempty 𝒰 := ⟨⟨ξ.1, hξ𝒰⟩⟩
  have _ : Nonempty (jY ⁻¹ᵁ 𝒰) := ⟨⟨genericPoint Y, hgen_mem⟩⟩
  have hgerm_f : iB (𝒴.presheaf.germ 𝒰 ξ.1 hξ𝒰 f) =
      Y.presheaf.germ (jY ⁻¹ᵁ 𝒰) (genericPoint Y) hgen_mem (jY.app 𝒰 f) := by
    dsimp only [iB]
    rw [RingHom.comp_apply, Scheme.algebraMap_germ_eq_germToFunctionField 𝒴 hξ𝒰 f]
    exact ConcreteCategory.congr_hom (jY.germToFunctionField_functionFieldMap 𝒰) f
  have hev_f : toRes (iB (𝒴.presheaf.germ 𝒰 ξ.1 hξ𝒰 f)) =
      Y.evaluation (jY ⁻¹ᵁ 𝒰) q_ξ.point hp_mem (jY.app 𝒰 f) := by
    rw [hgerm_f]
    have hgen : ∀ {x y : Y} (h : x = y) (hx : x ∈ jY ⁻¹ᵁ 𝒰)
        (hy : y ∈ jY ⁻¹ᵁ 𝒰),
        (Y.residueFieldCongr h).hom (Y.evaluation (jY ⁻¹ᵁ 𝒰) x hx (jY.app 𝒰 f)) =
          Y.evaluation (jY ⁻¹ᵁ 𝒰) y hy (jY.app 𝒰 f) := by
      rintro x _ rfl _ _; simp
    exact hgen hq_gen.symm hgen_mem hp_mem
  have hnorm_f : q_ξ.seminorm (toRes (iB a_ξ)) =
      Y.evalNorm K (jY ⁻¹ᵁ 𝒰) (jY.app 𝒰 f) q_ξ := by
    rw [hseminorm_a, hev_f, Y.evalNorm_of_mem _ hp_mem]
  let e₁M : (Scheme.Modules.pullback jY).obj ℒ₁.obj ≅ L_Y.obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso e₁
  let e₂M : (Scheme.Modules.pullback jY).obj ℒ₂.obj ≅ L_Y.obj :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso e₂
  let t₁ : Γ(L_Y.obj, jY ⁻¹ᵁ 𝒰) :=
    e₁M.hom.app (jY ⁻¹ᵁ 𝒰) (jY.pullbackSections ℒ₁.obj 𝒰 s₁)
  let t₂ : Γ(L_Y.obj, jY ⁻¹ᵁ 𝒰) :=
    e₂M.hom.app (jY ⁻¹ᵁ 𝒰) (jY.pullbackSections ℒ₂.obj 𝒰 s₂)
  have ht₂_nv : jY ⁻¹ᵁ 𝒰 ≤ L_Y.obj.nonvanishingLocus t₂ := fun y hy ↦ by
    have h1 : y ∈ ((Scheme.Modules.pullback jY).obj ℒ₂.obj).nonvanishingLocus
        (jY.pullbackSections ℒ₂.obj 𝒰 s₂) :=
      mem_nonvanishingLocus_pullbackSections jY ℒ₂ s₂ (hs₂ hy)
    have h2 : ((Scheme.Modules.pullback jY).obj ℒ₂.obj).nonvanishingLocus
        (jY.pullbackSections ℒ₂.obj 𝒰 s₂) = L_Y.obj.nonvanishingLocus t₂ :=
      (Scheme.Modules.nonvanishingLocus_hom_app e₂M _).symm
    exact h2 ▸ h1
  have hm₁_t₁ : m₁.norm (jY ⁻¹ᵁ 𝒰) t₁ q_ξ = 1 :=
    (isInducedByModel_iff h𝒴 ℒ₁ e₁ m₁).mp hm₁ q_ξ 𝒰 s₁
      (hs₁ (hq_rc.symm ▸ hξ𝒰))
  have hm₂_t₂ : m₂.norm (jY ⁻¹ᵁ 𝒰) t₂ q_ξ = 1 :=
    (isInducedByModel_iff h𝒴 ℒ₂ e₂ m₂).mp hm₂ q_ξ 𝒰 s₂
      (hs₂ (hq_rc.symm ▸ hξ𝒰))
  have hrel_t : jY.app 𝒰 f • t₁ =
      Y.presheaf.map (homOfLE (le_top : jY ⁻¹ᵁ 𝒰 ≤ ⊤)).op
        (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N)) • t₂ := by
    have hL : e₁M.hom.app (jY ⁻¹ᵁ 𝒰)
        (((Scheme.Modules.pullback jY).map Φ).app (jY ⁻¹ᵁ 𝒰)
          (jY.pullbackSections ℒ₂.obj 𝒰 s₂)) = jY.app 𝒰 f • t₁ := by
      rw [Scheme.Hom.pullbackSections_naturality jY ℒ₂.obj 𝒰 Φ s₂, ← hf,
        map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    let e₂₁ : (Scheme.Modules.pullback jY).obj ℒ₂.obj ⟶
        (Scheme.Modules.pullback jY).obj ℒ₁.obj := e₂M.hom ≫ e₁M.inv
    have hΦ' : (Scheme.Modules.pullback jY).map Φ =
        e₂₁ ≫ scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))
          ((Scheme.Modules.pullback jY).obj ℒ₁.obj) := hΦ
    have hR : e₁M.hom.app (jY ⁻¹ᵁ 𝒰) ((e₂₁ ≫
        scalarEndo (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))
          ((Scheme.Modules.pullback jY).obj ℒ₁.obj)).app (jY ⁻¹ᵁ 𝒰)
        (jY.pullbackSections ℒ₂.obj 𝒰 s₂)) =
        Y.presheaf.map (homOfLE (le_top : jY ⁻¹ᵁ 𝒰 ≤ ⊤)).op
          (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N)) • t₂ := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        scalarEndo_app, Scheme.Modules.Hom.app_smul]
      congr 1
      change (e₁M.inv ≫ e₁M.hom).app (jY ⁻¹ᵁ 𝒰) t₂ = t₂
      rw [e₁M.inv_hom_id, Scheme.Modules.Hom.id_app]
      exact ConcreteCategory.id_apply t₂
    have hΦ_app := congrArg (fun g : (Scheme.Modules.pullback jY).obj ℒ₂.obj ⟶
        (Scheme.Modules.pullback jY).obj ℒ₁.obj ↦
      e₁M.hom.app (jY ⁻¹ᵁ 𝒰)
        (g.app (jY ⁻¹ᵁ 𝒰) (jY.pullbackSections ℒ₂.obj 𝒰 s₂))) hΦ'
    exact hL.symm.trans (hΦ_app.trans hR)
  have hnorm_eq := congrArg (fun sec ↦ m₁.norm (jY ⁻¹ᵁ 𝒰) sec q_ξ) hrel_t
  rw [m₁.norm_smul (jY ⁻¹ᵁ 𝒰) _ t₁ q_ξ, hm₁_t₁, mul_one,
    m₁.norm_smul (jY ⁻¹ᵁ 𝒰) _ t₂ q_ξ] at hnorm_eq
  have hϖ_eval : Y.evalNorm K (jY ⁻¹ᵁ 𝒰)
      (Y.presheaf.map (homOfLE (le_top : jY ⁻¹ᵁ 𝒰 ≤ ⊤)).op
        (jY.appTop ((gmUniformizer K 𝒴 ϖ) ^ N))) q_ξ = ‖(ϖ : K)‖ ^ N := by
    rw [map_pow, j_appTop_modelUniformizer h𝒴 ϖ, ← map_pow, ← map_pow,
      evalNorm_baseScalar ((ϖ : K) ^ N) (jY ⁻¹ᵁ 𝒰) hp_mem, norm_pow]
  rw [hϖ_eval, ← hnorm_f] at hnorm_eq
  have hm₁_t₂_pos : 0 < m₁.norm (jY ⁻¹ᵁ 𝒰) t₂ q_ξ :=
    m₁.norm_pos_of_mem_nonvanishingLocus (jY ⁻¹ᵁ 𝒰) t₂ q_ξ (ht₂_nv hp_mem)
  have hϖ_pos : 0 < ‖(ϖ : K)‖ := norm_pos_iff.mpr hϖ0
  have hrel : m₂.relPotential m₁ q_ξ = -Real.log (m₁.norm (jY ⁻¹ᵁ 𝒰) t₂ q_ξ) := by
    rw [ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus m₂ m₁ (ht₂_nv hp_mem),
      hm₂_t₂, one_div, Real.log_inv]
  rw [hnorm_eq, Real.log_mul (pow_pos hϖ_pos N).ne' hm₁_t₂_pos.ne', Real.log_pow, hrel]
  ring

end GenericExtensionAndStalkEval

section ShilovIntegralFormula

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma trdeg_congr_sf (𝒳 : Scheme.{u})
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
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

private lemma functionFieldDegree_eq_one_of_isIso {Y X : Scheme.{u}}
    [IsIntegral Y] [IsIntegral X] (φ : Y ⟶ X)
    [IsDominant φ] [IsIso φ.functionFieldMap] :
    SchemeWeilDivisor.functionFieldDegree φ = 1 := by
  rw [SchemeWeilDivisor.functionFieldDegree_def]
  have hrange_top : φ.functionFieldMap.hom.fieldRange = ⊤ := by
    ext x
    simp only [Subfield.mem_top, iff_true, RingHom.mem_fieldRange]
    exact (ConcreteCategory.bijective_of_isIso φ.functionFieldMap).2 x
  let eL : Y.functionField ≃ₗ[φ.functionFieldMap.hom.fieldRange]
      φ.functionFieldMap.hom.fieldRange :=
    { toFun := fun x ↦ ⟨x, hrange_top ▸ Subfield.mem_top x⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq eL, Module.finrank_self]

private lemma algModelMeasure_topDim_compl_eq_zero {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i))
    (hind : ∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) :
    (algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K))
      (topDimReductionSet K h𝒳)ᶜ = 0 := by
  classical
  let _ := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let ν := (algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K))
  have hax := algModelMeasure_localization h𝒳 Ls ms ℒs es hnef hind
  let M := (finite_maximal_specialFiber K 𝒳).toFinset
  let M_lt := M.filter fun ξ : 𝒳 ↦
    ∃ hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R,
      (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
       Algebra.trdeg κ (𝒳.residueField ξ) < (X.varietyDim K : Cardinal))
  have hsub : (topDimReductionSet K h𝒳)ᶜ ⊆
      {p : X.BerkovichAnalytification K | Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p))
        (reductionCenter h𝒳 p)}ᶜ ∪
      ⋃ ξ ∈ M_lt, {p : X.BerkovichAnalytification K | reductionCenter h𝒳 p = ξ} := by
    intro p hp
    by_cases hpm : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z =
        (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p)) (reductionCenter h𝒳 p)
    · right
      have hξs : (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p) = IsLocalRing.closedPoint R :=
        reductionCenter_over_eq_closedPoint h𝒳 p
      have hpm' : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
          (reductionCenter h𝒳 p) := by
        simpa only [hξs] using hpm
      have hlt : let _ := (specialFiberResidueFieldHom K 𝒳 hξs).toAlgebra
          Algebra.trdeg κ (𝒳.residueField (reductionCenter h𝒳 p)) <
            (X.varietyDim K : Cardinal) := by
        refine lt_of_le_of_ne
          (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξs) fun heq ↦ ?_
        exact hp ⟨hpm', heq⟩
      refine Set.mem_iUnion₂.mpr ⟨reductionCenter h𝒳 p, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(finite_maximal_specialFiber K 𝒳).mem_toFinset.mpr ⟨hξs, hpm'⟩, hξs, hlt⟩
    · exact Or.inl hpm
  refine measure_mono_null hsub (measure_union_null hax.1 ?_)
  refine (measure_biUnion_null_iff M_lt.countable_toSet).mpr fun ξ hξ ↦ ?_
  obtain ⟨hξ_mem, hξs, hlt⟩ := Finset.mem_filter.mp hξ
  have hξmax := ((finite_maximal_specialFiber K 𝒳).mem_toFinset.mp hξ_mem).2
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳 hξs
  have hVlt : V.varietyDim κ < X.varietyDim K := by
    have hcard : (V.varietyDim κ : Cardinal) < (X.varietyDim K : Cardinal) := by
      rw [hdimV]; exact hlt
    exact Nat.cast_lt.mp hcard
  have hsnap : snapperIntersection κ (X.varietyDim K)
      (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs i)) = 0 :=
    snapperIntersection_eq_zero_of_varietyDim_lt κ hVlt _
  have hmaxV : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z =
      (𝒳 ↘ Spec (.of R)) (ιV (genericPoint V))) (ιV (genericPoint V)) := by
    rw [hgenV, hξs]; exact hξmax
  have hreal := hax.2 V ιV hfacV hmaxV
  rw [hgenV, hsnap, Int.cast_zero, mul_zero] at hreal
  have hfin : ν {p | reductionCenter h𝒳 p = ξ} ≠ ∞ := measure_ne_top ν _
  rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right hfin

private lemma integralContinuous_algModelMeasure_sum_sep
    {X 𝒳₀ 𝒳₁ : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳₀] [IsIntegral 𝒳₁]
    [Scheme.IsProperVarietyOver (X := X) K]
    [CompactSpace (X.BerkovichAnalytification K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (ℒs₀ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
    (es₀ : ∀ i, (InvertibleSheaf.pullback j₀).obj (ℒs₀ i) ≅ Ls i)
    (hnef₀ : ∀ i, IsVerticallyNefOver K 𝒳₀ (ℒs₀ i))
    (hind₀ : ∀ i, IsInducedByModel h𝒳₀ (ℒs₀ i) (es₀ i) (ms i))
    (ℒs₁ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₁)
    (es₁ : ∀ i, (InvertibleSheaf.pullback j₁).obj (ℒs₁ i) ≅ Ls i)
    (hnef₁ : ∀ i, IsVerticallyNefOver K 𝒳₁ (ℒs₁ i))
    (hind₁ : ∀ i, IsInducedByModel h𝒳₁ (ℒs₁ i) (es₁ i) (ms i))
    [DecidablePred (fun ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁ ↦
      π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)]
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    let _ := h𝒳₁.isProper_model
    let R := NormedField.valuationSubring K
    ∫ x, f x ∂(algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K)) =
      ∑ ξ₁ ∈ Finset.univ.filter (fun ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁ ↦
          π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀),
        let hξ₁s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
        let hξ₁_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
        let p₁ := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose
        f p₁ * (((𝒳₁ ↘ Spec (.of R)).fiberMultiplicity ξ₁.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒳₁ hξ₁s (X.varietyDim K) ℒs₁ : ℝ) := by
  classical
  intro _ R
  let _ := h𝒳₀.isProper_model
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let p𝒳₁ := 𝒳₁ ↘ Spec (.of R)
  let ν := (algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K))
  have hfin₀ := finite_topDim_reduction_points h𝒳₀
  let T₀ : Finset (X.BerkovichAnalytification K) := hfin₀.1.toFinset
  have hT₀_null : ν (T₀ : Set (X.BerkovichAnalytification K))ᶜ = 0 := by
    have hcoe : (T₀ : Set (X.BerkovichAnalytification K)) = topDimReductionSet K h𝒳₀ :=
      Set.Finite.coe_toFinset hfin₀.1
    rw [hcoe]
    exact algModelMeasure_topDim_compl_eq_zero h𝒳₀ Ls ms hms ℒs₀ es₀ hnef₀ hind₀
  have hint_T₀ : ∫ x, f x ∂ν = ∑ p ∈ T₀, f p * ν.real {p} := by
    have hint_ae : Integrable f ν :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : ∫ x, f x ∂ν = ∫ x in (T₀ : Set _), f x ∂ν := by
      rw [← setIntegral_univ, ← Set.union_compl_self (T₀ : Set _), setIntegral_union
        disjoint_compl_right (T₀.finite_toSet.isClosed.measurableSet.compl)
        hint_ae.integrableOn hint_ae.integrableOn,
        setIntegral_measure_zero f hT₀_null, add_zero]
    rw [hsplit]
    have hbiu : (T₀ : Set (X.BerkovichAnalytification K)) =
        ⋃ p ∈ T₀, ({p} : Set (X.BerkovichAnalytification K)) := by
      ext p; simp
    rw [hbiu, integral_biUnion_finset T₀
      (fun p _ ↦ isClosed_singleton.measurableSet)
      (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
      (fun _ _ ↦ hint_ae.integrableOn)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_singleton, smul_eq_mul, mul_comm]
  have hax₁ := algModelMeasure_localization h𝒳₁ Ls ms ℒs₁ es₁ hnef₁ hind₁
  have hmass_pt : ∀ p ∈ T₀,
      ν.real {p} =
        ν.real {q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} := fun p hp ↦ by
    have hpT : p ∈ topDimReductionSet K h𝒳₀ := hfin₀.1.mem_toFinset.mp hp
    have hsub_eq : {p} ∩ topDimReductionSet K h𝒳₀ =
        {q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} ∩
          topDimReductionSet K h𝒳₀ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨rfl, hqT⟩ ↦ ⟨rfl, hqT⟩,
        fun ⟨hred, hqT⟩ ↦ ⟨hInj hqT hpT hred, hqT⟩⟩
    have hm : ν {p} = ν {q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} := by
      have h1 : ν {p} = ν ({p} ∩ topDimReductionSet K h𝒳₀) := by
        rw [← measure_inter_add_sdiff {p} (hfin₀.1.isClosed.measurableSet)]
        have h0 : ν ({p} \ topDimReductionSet K h𝒳₀) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2)
            (by rwa [Set.Finite.coe_toFinset] at hT₀_null)
        rw [h0, add_zero]
      have h2 : ν {q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} =
          ν ({q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} ∩
            topDimReductionSet K h𝒳₀) := by
        rw [← measure_inter_add_sdiff _ (hfin₀.1.isClosed.measurableSet)]
        have h0 : ν ({q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} \
            topDimReductionSet K h𝒳₀) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2)
            (by rwa [Set.Finite.coe_toFinset] at hT₀_null)
        rw [h0, add_zero]
      rw [h1, hsub_eq, ← h2]
    simp only [Measure.real_def, hm]
  have hred_mem : ∀ p ∈ T₀,
      π₁₀ (reductionCenter h𝒳₁ p) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀ :=
    fun p hp ↦ by
      have hpT := hfin₀.1.mem_toFinset.mp hp
      have hcomp : π₁₀ (reductionCenter h𝒳₁ p) = reductionCenter h𝒳₀ p :=
        reductionCenter_comp_of_modelHom_self h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀ p
      rw [hcomp]
      exact (mem_topSpecialFiberPoints_iff h𝒳₀).mpr
        ⟨reductionCenter_over_eq_closedPoint h𝒳₀ p, hpT.1, hpT.2⟩
  let T₀_filt := T₀.filter
    fun p ↦ reductionCenter h𝒳₁ p ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁
  have hT₀_sub :
      ∑ p ∈ T₀, f p * ν.real {p} = ∑ p ∈ T₀_filt, f p * ν.real {p} := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun p ↦ reductionCenter h𝒳₁ p ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁) T₀)]
    intro p hp hnot
    have hξ₁s : p𝒳₁ (reductionCenter h𝒳₁ p) = IsLocalRing.closedPoint R :=
      reductionCenter_over_eq_closedPoint h𝒳₁ p
    have h0 : ν.real {p} = 0 := by
      rw [hmass_pt p hp]
      by_cases hmax : Maximal (fun z : 𝒳₁ ↦ p𝒳₁ z = IsLocalRing.closedPoint R)
          (reductionCenter h𝒳₁ p)
      · have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁s).toAlgebra
            Algebra.trdeg κ (𝒳₁.residueField (reductionCenter h𝒳₁ p)) <
              (d : Cardinal) := by
          refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳₁ hξ₁s)
            fun heq ↦ hnot (Finset.mem_filter.mpr
              ⟨hp, (mem_topSpecialFiberPoints_iff h𝒳₁).mpr ⟨hξ₁s, hmax, heq⟩⟩)
        obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, hdimV⟩ :=
          exists_integral_specialFiber_component K 𝒳₁ hξ₁s
        have hVlt : V.varietyDim κ < d := by
          have hc : (V.varietyDim κ : Cardinal) < (d : Cardinal) := by rw [hdimV]; exact htr_lt
          exact Nat.cast_lt.mp hc
        have hmaxV : Maximal (fun z : 𝒳₁ ↦ p𝒳₁ z = p𝒳₁ (ιV (genericPoint V)))
            (ιV (genericPoint V)) := by
          rw [hgenV, hξ₁s]; exact hmax
        have hreal := hax₁.2 V ιV hfacV hmaxV
        rw [hgenV, snapperIntersection_eq_zero_of_varietyDim_lt κ hVlt _, Int.cast_zero,
          mul_zero] at hreal
        exact hreal
      · have hsub_null : {q | reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p} ⊆
            {q | Maximal (fun z : 𝒳₁ ↦ p𝒳₁ z = p𝒳₁ (reductionCenter h𝒳₁ q))
              (reductionCenter h𝒳₁ q)}ᶜ := fun q hq hqm ↦ by
          have hq' : reductionCenter h𝒳₁ q = reductionCenter h𝒳₁ p := hq
          change Maximal (fun z : 𝒳₁ ↦ p𝒳₁ z = p𝒳₁ (reductionCenter h𝒳₁ q))
            (reductionCenter h𝒳₁ q) at hqm
          rw [hq', hξ₁s] at hqm
          exact hmax hqm
        rw [Measure.real_def, measure_mono_null hsub_null hax₁.1, ENNReal.toReal_zero]
    rw [h0, mul_zero]
  rw [hint_T₀, hT₀_sub]
  refine Finset.sum_bij
    (fun p hp ↦ ⟨reductionCenter h𝒳₁ p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hred_mem p (Finset.mem_filter.mp hp).1⟩
  · intro a ha b hb hab
    exact hInj (hfin₀.1.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
      (hfin₀.1.mem_toFinset.mp (Finset.mem_filter.mp hb).1) (congrArg Subtype.val hab)
  · intro ξ₁ hξ₁
    have hξ₀ := (Finset.mem_filter.mp hξ₁).2
    let hξ₁s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
    let hξ₁_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
    let p₁ := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose
    have hp₁_spec := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose_spec
    have hp₁_mem : p₁ ∈ topDimReductionSet K h𝒳₀ := by
      have hξ₀s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
      have hξ₀_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
      have hred₀ : reductionCenter h𝒳₀ p₁ = π₁₀ ξ₁.1 := by
        have h := reductionCenter_comp_of_modelHom_self
          h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀ p₁
        rw [hp₁_spec.2] at h; exact h.symm
      refine ⟨hred₀ ▸ maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀s hξ₀_tr,
        trdeg_congr_sf 𝒳₀ hred₀.symm hξ₀s
          (reductionCenter_over_eq_closedPoint h𝒳₀ p₁) hξ₀_tr⟩
    refine ⟨p₁, Finset.mem_filter.mpr ⟨hfin₀.1.mem_toFinset.mpr hp₁_mem, ?_⟩, ?_⟩
    · rw [hp₁_spec.2]; exact ξ₁.2
    · ext; exact hp₁_spec.2
  · intro p hp
    have hpT := (Finset.mem_filter.mp hp).1
    have hξ₁_mem := (Finset.mem_filter.mp hp).2
    have hξ₀_mem := hred_mem p hpT
    let hξ₁s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₁ hξ₁_mem
    let hξ₁_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₁ hξ₁_mem
    let p₁ := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose
    have hp₁_spec := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose_spec
    have hp₁_mem : p₁ ∈ topDimReductionSet K h𝒳₀ := by
      have hξ₀s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀_mem
      have hξ₀_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀_mem
      have hred₀ : reductionCenter h𝒳₀ p₁ = π₁₀ (reductionCenter h𝒳₁ p) := by
        have h := reductionCenter_comp_of_modelHom_self
          h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀ p₁
        rw [hp₁_spec.2] at h; exact h.symm
      refine ⟨hred₀ ▸ maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀s hξ₀_tr,
        trdeg_congr_sf 𝒳₀ hred₀.symm hξ₀s
          (reductionCenter_over_eq_closedPoint h𝒳₀ p₁) hξ₀_tr⟩
    have hp_eq : p = p₁ := hInj (hfin₀.1.mem_toFinset.mp hpT) hp₁_mem hp₁_spec.2.symm
    rw [hmass_pt p hpT]
    obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, _⟩ :=
      exists_integral_specialFiber_component K 𝒳₁ hξ₁s
    have hmaxV : Maximal (fun z : 𝒳₁ ↦ p𝒳₁ z = p𝒳₁ (ιV (genericPoint V)))
        (ιV (genericPoint V)) := by
      rw [hgenV, hξ₁s]
      exact maximal_of_mem_topSpecialFiberPoints h𝒳₁ hξ₁_mem
    have hreal := hax₁.2 V ιV hfacV hmaxV
    rw [hgenV] at hreal
    rw [hreal,
      ← specialFiberPtSnapper_eq h𝒳₁ hξ₁s ιV hpropV hfacV hgenV le_rfl ℒs₁,
      congrArg f hp_eq]
    ring

private lemma snapperIntersection_finCongr (κ : Type u) [Field κ] {W : Scheme.{u}}
    [W.Over (Spec (.of κ))]
    {a b : ℕ} (hab : a = b) (Ls : Fin b → InvertibleSheaf W) :
    snapperIntersection κ a (fun i ↦ Ls (finCongr hab i)) =
      snapperIntersection κ b Ls := by
  subst hab; rfl

private lemma sum_fiberwise_option_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (g : α → Option β)
    (hmap : ∀ a ∈ S, ∃ b ∈ T, g a = some b) (f : α → ℝ) :
    ∑ a ∈ S, f a = ∑ b ∈ T, ∑ a ∈ S.filter (fun a ↦ g a = some b), f a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := T.image some) fun a ha ↦ by
    obtain ⟨b, hbT, hga⟩ := hmap a ha
    exact Finset.mem_image.mpr ⟨b, hbT, hga.symm⟩]
  exact Finset.sum_image (fun x _ y _ h ↦ Option.some_injective _ h)

private lemma integralContinuous_algModelMeasure_eq_sum_shilov_term
    {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳₀] [IsIntegral 𝒳₁] [IsIntegral 𝒴]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (hdim : Y.varietyDim K = X.varietyDim K)
    (ℒs₀ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
    (f : C(X.BerkovichAnalytification K, ℝ))
    (ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁)
    (hξ₀ : π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    (ξ : topSpecialFiberPoints K Y 𝒴 h𝒴)
    (hξ_pre : ψ ξ.1 = ξ₁.1) :
    let _ := h𝒳₁.isProper_model
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    let d := X.varietyDim K
    let ℒs₁ : Fin d → InvertibleSheaf 𝒳₁ :=
      fun i ↦ (InvertibleSheaf.pullback π₁₀).obj (ℒs₀ i)
    let ℒs_Y : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴 := fun i ↦
      (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs₀ (finCongr hdim i))
    let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
    let hξ₁s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
    let hξ₁_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
    let p₁ := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose
    f (φ.berkovichMap K q_ξ) *
        (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ) =
      f p₁ * (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 *
          Module.finrank (ψ.residueFieldMap ξ.1).hom.fieldRange
            (𝒴.residueField ξ.1) : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁ : ℝ) := by
  intro _ _ R d ℒs₁ ℒs_Y hξ_sf hξ_tr q_ξ hξ₁s hξ₁_tr p₁
  let _ := h𝒳₀.isProper_model
  let κ := IsLocalRing.ResidueField R
  have hp₁_spec := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose_spec
  have hξ₀s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
  have htr₀ := trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
  have hp₁_mem : p₁ ∈ topDimReductionSet K h𝒳₀ := by
    have hred₀ : reductionCenter h𝒳₀ p₁ = π₁₀ ξ₁.1 := by
      have h := reductionCenter_comp_of_modelHom_self
        h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀ p₁
      rw [hp₁_spec.2] at h; exact h.symm
    refine ⟨hred₀ ▸ maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀s htr₀,
      trdeg_congr_sf 𝒳₀ hred₀.symm hξ₀s
        (reductionCenter_over_eq_closedPoint h𝒳₀ p₁) htr₀⟩
  have hq_spec := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose_spec
  have hq_red₁ : reductionCenter h𝒳₁ (φ.berkovichMap K q_ξ) = ξ₁.1 := by
    rw [← reductionCenter_comp_of_modelHom φ h𝒳₁ h𝒴 ψ hψ_over hjψ q_ξ,
      hq_spec.2, hξ_pre]
  have hq_mem : φ.berkovichMap K q_ξ ∈ topDimReductionSet K h𝒳₀ := by
    have hred₀ : reductionCenter h𝒳₀ (φ.berkovichMap K q_ξ) = π₁₀ ξ₁.1 := by
      have h :=
        reductionCenter_comp_of_modelHom_self h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀
          (φ.berkovichMap K q_ξ)
      rw [hq_red₁] at h; exact h.symm
    refine ⟨hred₀ ▸ maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀s htr₀,
      trdeg_congr_sf 𝒳₀ hred₀.symm hξ₀s
        (reductionCenter_over_eq_closedPoint h𝒳₀ (φ.berkovichMap K q_ξ)) htr₀⟩
  have hφ_eq : φ.berkovichMap K q_ξ = p₁ :=
    hInj hq_mem hp₁_mem (hq_red₁.trans hp₁_spec.2.symm)
  obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, htrV⟩ :=
    exists_integral_specialFiber_component K 𝒳₁ hξ₁s
  have hVdim : V.varietyDim κ = d := by
    let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁s).toAlgebra
    exact Nat.cast_injective (htrV.trans hξ₁_tr)
  obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, htrW⟩ :=
    exists_integral_specialFiber_component K 𝒴 hξ_sf
  have hWdim : W.varietyDim κ = Y.varietyDim K := by
    let _ := (specialFiberResidueFieldHom K 𝒴 hξ_sf).toAlgebra
    exact Nat.cast_injective (htrW.trans hξ_tr)
  obtain ⟨g, _, _, hsq, hdeg_g⟩ := exists_lift_specialFiber_component_sf
    ψ hψ_over ιV ιW hfacV hfacW hgenV hgenW hξ_pre
  have hcomp_W : ∀ i : Fin (Y.varietyDim K),
      (InvertibleSheaf.pullback ιW).obj (ℒs_Y i) ≅
        (InvertibleSheaf.pullback g).obj
          ((InvertibleSheaf.pullback ιV).obj (ℒs₁ (finCongr hdim i))) := fun i ↦
    let L₀ := ℒs₀ (finCongr hdim i)
    let eM :=
      ((Scheme.Modules.pullbackComp ιW (ψ ≫ π₁₀)).app L₀.obj) ≪≫
      ((Scheme.Modules.pullbackComp (ιW ≫ ψ) π₁₀).app L₀.obj).symm ≪≫
      ((Scheme.Modules.pullbackCongr (by rw [hsq] : ιW ≫ ψ = g ≫ ιV)).app
        ((InvertibleSheaf.pullback π₁₀).obj L₀).obj) ≪≫
      ((Scheme.Modules.pullbackComp g ιV).app
        ((InvertibleSheaf.pullback π₁₀).obj L₀).obj).symm
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eM
  have hsnap_eq : specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y =
      (Module.finrank (ψ.residueFieldMap ξ.1).hom.fieldRange (𝒴.residueField ξ.1) : ℤ) *
        specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁ := by
    have h1 := specialFiberPtSnapper_eq h𝒴 hξ_sf ιW hpropW hfacW hgenW le_rfl ℒs_Y
    have h2 : snapperIntersection κ (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback ιW).obj (ℒs_Y i)) =
        snapperIntersection κ (Y.varietyDim K)
          (fun i ↦ (InvertibleSheaf.pullback g).obj
            ((InvertibleSheaf.pullback ιV).obj (ℒs₁ (finCongr hdim i)))) :=
      snapperIntersection_congr_iso κ fun i ↦ (hcomp_W i).symm
    have h3 : snapperIntersection κ (Y.varietyDim K)
        (fun i ↦ (InvertibleSheaf.pullback g).obj
          ((InvertibleSheaf.pullback ιV).obj (ℒs₁ (finCongr hdim i)))) =
        snapperIntersection κ d
          (fun j : Fin d ↦ (InvertibleSheaf.pullback g).obj
            ((InvertibleSheaf.pullback ιV).obj (ℒs₁ j))) :=
      snapperIntersection_finCongr κ hdim
        (fun j : Fin d ↦ (InvertibleSheaf.pullback g).obj
          ((InvertibleSheaf.pullback ιV).obj (ℒs₁ j)))
    have h4 := snapperIntersection_pullback_eq_degree_mul κ g
      (hWdim.trans hdim) hVdim
      (fun j : Fin d ↦ (InvertibleSheaf.pullback ιV).obj (ℒs₁ j))
    have h5 := specialFiberPtSnapper_eq h𝒳₁ hξ₁s ιV hpropV hfacV hgenV le_rfl ℒs₁
    change specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y = _
    rw [h1]
    exact h2.trans (h3.trans (h4.trans (by rw [hdeg_g, ← h5])))
  rw [hφ_eq, hsnap_eq, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  ring

private lemma sum_fiber_mult_eq_fiberMultiplicity
    {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳₁] [IsIntegral 𝒴]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (φ : Y ⟶ X) [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (hdim : Y.varietyDim K = X.varietyDim K)
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)]
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁)]
    [DecidableEq (topSpecialFiberPoints K X 𝒳₁ h𝒳₁)]
    (ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁)
    (hξ₀ : π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀) :
    let _ := h𝒳₁.isProper_model
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    let S_filt := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    let mapTo₁ : topSpecialFiberPoints K Y 𝒴 h𝒴 →
        Option (topSpecialFiberPoints K X 𝒳₁ h𝒳₁) := fun ξ ↦
      if h : ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁ then
        some ⟨ψ ξ.1, h⟩ else none
    (∑ ξ ∈ S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁),
      (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 *
        Module.finrank (ψ.residueFieldMap ξ.1).hom.fieldRange
          (𝒴.residueField ξ.1) : ℕ) : ℝ)) =
      (((𝒳₁ ↘ Spec (.of R)).fiberMultiplicity ξ₁.1 : ℕ) : ℝ) := by
  intro _ _ R S_filt mapTo₁
  let _ := Classical.decEq (↥𝒴)
  let p𝒴 := 𝒴 ↘ Spec (.of R)
  have hξ₁s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
  have hξ₁_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
  have hpre := GraphCompactification.preimage_maximal_and_finite K φ hdim h𝒳₁ h𝒴
    ψ hψ_over hjψ hξ₁s hξ₁_tr
  have hdeg_mult :=
    FiberMultiplicity.sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul K φ hdim
      h𝒳₁ h𝒴 ψ hψ_over hjψ hξ₁s hξ₁_tr
  let _ : Fintype (ψ ⁻¹' {ξ₁.1}) := hdeg_mult.1.fintype
  have hfib_eq :
      (S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁)).image Subtype.val =
        hdeg_mult.1.toFinset := by
    ext ξ₂
    dsimp only [S_filt, mapTo₁]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ξ, ⟨_, hmap⟩, rfl⟩
      by_cases hψξ : ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁
      · rw [dite_eq_left hψξ] at hmap
        exact congrArg Subtype.val (Option.some.inj hmap)
      · rw [dite_eq_right hψξ] at hmap
        exact absurd hmap (by simp)
    · intro hξ₂
      have hξ₂_pre : ψ ξ₂ = ξ₁.1 := hξ₂
      obtain ⟨hξ₂s, hmax₂, htr₂⟩ := hpre.2.2 ξ₂ hξ₂_pre
      have hmem_top : ξ₂ ∈ topSpecialFiberPoints K Y 𝒴 h𝒴 :=
        (mem_topSpecialFiberPoints_iff h𝒴).mpr ⟨hξ₂s, hmax₂, hdim ▸ htr₂⟩
      refine ⟨⟨ξ₂, hmem_top⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [hξ₂_pre]; exact hξ₀
      · have hψξ : ψ ξ₂ ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁ :=
          hξ₂_pre ▸ ξ₁.2
        rw [dite_eq_left hψξ]
        exact congrArg some (Subtype.ext hξ₂_pre)
  have hfib_bij :
      (∑ ξ ∈ S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁),
        p𝒴.fiberMultiplicity ξ.1 *
          Module.finrank (ψ.residueFieldMap ξ.1).hom.fieldRange
            (𝒴.residueField ξ.1)) =
      ∑ ξ₂ ∈ hdeg_mult.1.toFinset,
        p𝒴.fiberMultiplicity ξ₂ *
          Module.finrank (ψ.residueFieldMap ξ₂).hom.fieldRange
            (𝒴.residueField ξ₂) := by
    rw [← hfib_eq]
    exact (Finset.sum_image (f := fun ξ₂ : 𝒴 ↦
      p𝒴.fiberMultiplicity ξ₂ *
        Module.finrank (ψ.residueFieldMap ξ₂).hom.fieldRange (𝒴.residueField ξ₂))
      fun a _ b _ h ↦ Subtype.ext h).symm
  have hdeg1 := hdeg_mult.2
  rw [functionFieldDegree_eq_one_of_isIso φ, one_mul] at hdeg1
  have hnat :
      (∑ ξ ∈ S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁),
        p𝒴.fiberMultiplicity ξ.1 *
          Module.finrank (ψ.residueFieldMap ξ.1).hom.fieldRange
            (𝒴.residueField ξ.1)) =
      (𝒳₁ ↘ Spec (.of R)).fiberMultiplicity ξ₁.1 := by
    rw [hfib_bij, ← Finset.sum_coe_sort hdeg_mult.1.toFinset]
    exact (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ hdeg_mult.1.mem_toFinset)
      _ _ fun _ ↦ rfl).trans hdeg1
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast hnat

private lemma integralContinuous_algModelMeasure_eq_sum_shilov_fiber
    {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳₀] [IsIntegral 𝒳₁] [IsIntegral 𝒴]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (hdim : Y.varietyDim K = X.varietyDim K)
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)]
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁)]
    [DecidableEq (topSpecialFiberPoints K X 𝒳₁ h𝒳₁)]
    (ℒs₀ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
    (f : C(X.BerkovichAnalytification K, ℝ))
    (ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁)
    (hξ₀ : π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀) :
    let _ := h𝒳₁.isProper_model
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    let d := X.varietyDim K
    let ℒs₁ : Fin d → InvertibleSheaf 𝒳₁ :=
      fun i ↦ (InvertibleSheaf.pullback π₁₀).obj (ℒs₀ i)
    let ℒs_Y : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴 := fun i ↦
      (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs₀ (finCongr hdim i))
    let S_filt := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
    let mapTo₁ : topSpecialFiberPoints K Y 𝒴 h𝒴 →
        Option (topSpecialFiberPoints K X 𝒳₁ h𝒳₁) := fun ξ ↦
      if h : ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁ then
        some ⟨ψ ξ.1, h⟩ else none
    let hξ₁s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
    let hξ₁_tr := trdeg_of_mem_topSpecialFiberPoints h𝒳₁ ξ₁.2
    let p₁ := (exists_shilovPoint_of_trdeg_eq h𝒳₁ hξ₁s hξ₁_tr).choose
    f p₁ * (((𝒳₁ ↘ Spec (.of R)).fiberMultiplicity ξ₁.1 : ℕ) : ℝ) *
        (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁ : ℝ) =
      ∑ ξ ∈ S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁),
        let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
        f (φ.berkovichMap K q_ξ) *
          (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ) := by
  intro _ _ R d ℒs₁ ℒs_Y S_filt mapTo₁ hξ₁s hξ₁_tr p₁
  let p𝒴 := 𝒴 ↘ Spec (.of R)
  have hterm :
      (∑ ξ ∈ S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁),
        let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
        f (φ.berkovichMap K q_ξ) * ((p𝒴.fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ)) =
      ∑ ξ ∈ S_filt.filter (fun ξ ↦ mapTo₁ ξ = some ξ₁),
        f p₁ *
          ((p𝒴.fiberMultiplicity ξ.1 *
            Module.finrank (ψ.residueFieldMap ξ.1).hom.fieldRange
              (𝒴.residueField ξ.1) : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒳₁ hξ₁s d ℒs₁ : ℝ) := by
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    have hmap_eq : mapTo₁ ξ = some ξ₁ := (Finset.mem_filter.mp hξ).2
    have hξ_pre : ψ ξ.1 = ξ₁.1 := by
      dsimp only [mapTo₁] at hmap_eq
      split_ifs at hmap_eq
      exact congrArg Subtype.val (Option.some.inj hmap_eq)
    exact integralContinuous_algModelMeasure_eq_sum_shilov_term
      h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over
      hj₁₀ hInj φ ψ hψ_over hjψ hdim ℒs₀ f ξ₁ hξ₀ ξ hξ_pre
  have hsum_mult := sum_fiber_mult_eq_fiberMultiplicity
    h𝒳₀ h𝒳₁ h𝒴 π₁₀ φ ψ hψ_over hjψ hdim ξ₁ hξ₀
  symm
  rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hsum_mult]

lemma integralContinuous_algModelMeasure_eq_sum_shilov
    {X Y 𝒳₀ 𝒳₁ 𝒴 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳₀ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳₀] [IsIntegral 𝒳₁] [IsIntegral 𝒴]
    [Scheme.IsProperVarietyOver (X := X) K] [Scheme.IsProperVarietyOver (X := Y) K]
    [CompactSpace (X.BerkovichAnalytification K)]
    {j₀ : X ⟶ 𝒳₀} {j₁ : X ⟶ 𝒳₁} {jY : Y ⟶ 𝒴}
    (h𝒳₀ : IsProperFlatModelOver K X 𝒳₀ j₀)
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁)
    (h𝒴 : IsProperFlatModelOver K Y 𝒴 jY)
    (π₁₀ : 𝒳₁ ⟶ 𝒳₀)
    (hπ₁₀_over : π₁₀ ≫ (𝒳₀ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K)))
    (hj₁₀ : j₁ ≫ π₁₀ = j₀)
    (hInj : Set.InjOn (reductionCenter h𝒳₁) (topDimReductionSet K h𝒳₀))
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (ψ : 𝒴 ⟶ 𝒳₁)
    (hψ_over : ψ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴 ↘ Spec (.of (NormedField.valuationSubring K)))
    (hjψ : jY ≫ ψ = φ ≫ j₁)
    (hdim : Y.varietyDim K = X.varietyDim K)
    [DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (ℒs₀ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₀)
    (es₀ : ∀ i, (InvertibleSheaf.pullback j₀).obj (ℒs₀ i) ≅ Ls i)
    (hnef₀ : ∀ i, IsVerticallyNefOver K 𝒳₀ (ℒs₀ i))
    (hind₀ : ∀ i, IsInducedByModel h𝒳₀ (ℒs₀ i) (es₀ i) (ms i))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    let _ := h𝒴.isProper_model
    let R := NormedField.valuationSubring K
    let ℒs_Y : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴 := fun i ↦
      (InvertibleSheaf.pullback (ψ ≫ π₁₀)).obj (ℒs₀ (finCongr hdim i))
    ∫ x, f x ∂(algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K)) =
      ∑ ξ ∈ Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
          π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀),
        let hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let hξ_tr := trdeg_of_mem_topSpecialFiberPoints h𝒴 ξ.2
        let q_ξ := (exists_shilovPoint_of_trdeg_eq h𝒴 hξ_sf hξ_tr).choose
        f (φ.berkovichMap K q_ξ) *
          (((𝒴 ↘ Spec (.of R)).fiberMultiplicity ξ.1 : ℕ) : ℝ) *
          (specialFiberPtSnapper K 𝒴 hξ_sf (Y.varietyDim K) ℒs_Y : ℝ) := by
  intro _ R ℒs_Y
  let _ := h𝒳₀.isProper_model
  let _ := h𝒳₁.isProper_model
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let p𝒳₁ := 𝒳₁ ↘ Spec (.of R)
  let ℒs₁ : Fin d → InvertibleSheaf 𝒳₁ :=
    fun i ↦ (InvertibleSheaf.pullback π₁₀).obj (ℒs₀ i)
  have hnef₁ : ∀ i, IsVerticallyNefOver K 𝒳₁ (ℒs₁ i) := fun i ↦
    (hnef₀ i).pullback π₁₀ hπ₁₀_over
  have hind₁_ex : ∀ i, ∃ e : (InvertibleSheaf.pullback j₁).obj (ℒs₁ i) ≅ Ls i,
      IsInducedByModel h𝒳₁ (ℒs₁ i) e (ms i) := fun i ↦
    (hind₀ i).pullback_self h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀
  choose es₁ hind₁ using hind₁_ex
  let _ : DecidablePred (fun ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁ ↦
      π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀) := Classical.decPred _
  let S₁_filt := Finset.univ.filter (fun ξ₁ : topSpecialFiberPoints K X 𝒳₁ h𝒳₁ ↦
    π₁₀ ξ₁.1 ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
  have hsum₁ := integralContinuous_algModelMeasure_sum_sep
    h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀ hInj
    Ls ms hms ℒs₀ es₀ hnef₀ hind₀ ℒs₁ es₁ hnef₁ hind₁ f
  dsimp only at hsum₁
  rw [hsum₁]
  let S_filt := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
    π₁₀ (ψ ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
  let _ : DecidablePred (fun ξ : topSpecialFiberPoints K Y 𝒴 h𝒴 ↦
      ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁) := Classical.decPred _
  let mapTo₁ : topSpecialFiberPoints K Y 𝒴 h𝒴 →
      Option (topSpecialFiberPoints K X 𝒳₁ h𝒳₁) := fun ξ ↦
    if h : ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁ then
      some ⟨ψ ξ.1, h⟩ else none
  let _ : DecidableEq (topSpecialFiberPoints K X 𝒳₁ h𝒳₁) := Classical.decEq _
  have hmaps :
      ∀ ξ ∈ S_filt, ∃ ξ₁ ∈ S₁_filt, mapTo₁ ξ = some ξ₁ := fun ξ hξ ↦ by
    have hξ₀ := (Finset.mem_filter.mp hξ).2
    have hξs := closedPoint_of_mem_topSpecialFiberPoints h𝒴 ξ.2
    have hξ₁s : p𝒳₁ (ψ ξ.1) = IsLocalRing.closedPoint R := by
      change (ψ ≫ p𝒳₁) ξ.1 = IsLocalRing.closedPoint R; rw [hψ_over]; exact hξs
    have hξ₀s := closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
    have htr₀ := trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
    have htr₁ : let _ := (specialFiberResidueFieldHom K 𝒳₁ hξ₁s).toAlgebra
        Algebra.trdeg κ (𝒳₁.residueField (ψ ξ.1)) = (d : Cardinal) := by
      refine le_antisymm (trdeg_residueField_le_varietyDim_of_model K h𝒳₁ hξ₁s) ?_
      have h1 := GraphCompactification.trdeg_le_of_hom_specialFiber
        K π₁₀ hπ₁₀_over hξ₁s hξ₀s
      exact htr₀ ▸ h1
    have hmem₁ : ψ ξ.1 ∈ topSpecialFiberPoints K X 𝒳₁ h𝒳₁ :=
      (mem_topSpecialFiberPoints_iff h𝒳₁).mpr
        ⟨hξ₁s, maximal_of_trdeg_eq_varietyDim h𝒳₁ hξ₁s htr₁, htr₁⟩
    refine ⟨⟨ψ ξ.1, hmem₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ₀⟩, ?_⟩
    dsimp only [mapTo₁]; split_ifs <;> [rfl; exact absurd hmem₁ ‹_›]
  rw [sum_fiberwise_option_eq S_filt S₁_filt mapTo₁ hmaps]
  refine Finset.sum_congr rfl fun ξ₁ hξ₁ ↦ ?_
  exact integralContinuous_algModelMeasure_eq_sum_shilov_fiber
    h𝒳₀ h𝒳₁ h𝒴 π₁₀ hπ₁₀_over
    hj₁₀ hInj φ ψ hψ_over hjψ hdim ℒs₀ f ξ₁ (Finset.mem_filter.mp hξ₁).2

lemma integralContinuous_algModelMeasure_birational
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [Scheme.IsProperVarietyOver (X := X) K] [Scheme.IsProperVarietyOver (X := Y) K]
    [CompactSpace (X.BerkovichAnalytification K)]
    [CompactSpace (Y.BerkovichAnalytification K)]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] [IsIso φ.functionFieldMap]
    (hdim : Y.varietyDim K = X.varietyDim K)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    let Ls_Y : Fin (Y.varietyDim K) → InvertibleSheaf Y :=
      fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls (finCongr hdim i))
    let ms_Y : ∀ i, ContinuousMetric K (Ls_Y i) :=
      fun i ↦ (ms (finCongr hdim i)).pullback φ
    let hms_Y : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms_Y i) :=
      fun i ↦ (hms (finCongr hdim i)).pullback φ
    ∫ x, f x ∂(algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K)) =
      ∫ y, f (φ.berkovichMap K y) ∂(algModelMeasure K Ls_Y ms_Y hms_Y :
        Measure (Y.BerkovichAnalytification K)) := by
  classical
  intro Ls_Y ms_Y hms_Y
  obtain ⟨𝒳₀, _, _, j₀, h𝒳₀, ℒs₀, es₀, hnef₀, hind₀⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  have hfin₀ := finite_topDim_reduction_points h𝒳₀
  obtain ⟨𝒳₁, _, _, j₁, h𝒳₁, π₁₀, _, hπ₁₀_over, hj₁₀, hInj₀⟩ :=
    exists_separating_integral_model K h𝒳₀ (topDimReductionSet K h𝒳₀) hfin₀.1 hfin₀.2
  obtain ⟨𝒴₀, _, _, jY₀, h𝒴₀, ψ₀, _, hψ₀_over, hjψ₀⟩ :=
    exists_dominating_integral_model K φ h𝒳₁
  let ℒs_Y₀ : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴₀ :=
    fun i ↦ (InvertibleSheaf.pullback (ψ₀ ≫ π₁₀)).obj (ℒs₀ (finCongr hdim i))
  have hnef_Y₀ : ∀ i, IsVerticallyNefOver K 𝒴₀ (ℒs_Y₀ i) := fun i ↦
    (hnef₀ (finCongr hdim i)).pullback (ψ₀ ≫ π₁₀)
      (by rw [Category.assoc, hπ₁₀_over, hψ₀_over])
  have hind_Y₀_ex : ∀ i, ∃ e : (InvertibleSheaf.pullback jY₀).obj (ℒs_Y₀ i) ≅ Ls_Y i,
      IsInducedByModel h𝒴₀ (ℒs_Y₀ i) e (ms_Y i) := fun i ↦ by
    obtain ⟨e₁, he₁⟩ :=
      (hind₀ (finCongr hdim i)).pullback_self h𝒳₀ h𝒳₁ π₁₀ hπ₁₀_over hj₁₀
    obtain ⟨e₂, he₂⟩ := he₁.pullback φ h𝒳₁ h𝒴₀ ψ₀ hψ₀_over hjψ₀
    let e_mid : ℒs_Y₀ i ≅
        (InvertibleSheaf.pullback ψ₀).obj ((InvertibleSheaf.pullback π₁₀).obj
          (ℒs₀ (finCongr hdim i))) :=
      ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴₀)
        ((Scheme.Modules.pullbackComp ψ₀ π₁₀).app (ℒs₀ (finCongr hdim i)).obj).symm
    refine ⟨(InvertibleSheaf.pullback jY₀).mapIso e_mid ≪≫ e₂, ?_⟩
    rw [isInducedByModel_iff]
    intro p 𝒰 s hs
    have hs' : reductionCenter h𝒴₀ p ∈
        ((InvertibleSheaf.pullback ψ₀).obj ((InvertibleSheaf.pullback π₁₀).obj
          (ℒs₀ (finCongr hdim i)))).obj.nonvanishingLocus (e_mid.hom.hom.app 𝒰 s) := by
      let eMod : (ℒs_Y₀ i).obj ≅
          ((InvertibleSheaf.pullback ψ₀).obj ((InvertibleSheaf.pullback π₁₀).obj
            (ℒs₀ (finCongr hdim i)))).obj :=
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴₀).ι.mapIso e_mid
      exact (Scheme.Modules.nonvanishingLocus_hom_app eMod s) ▸ hs
    have h1 : (((InvertibleSheaf.pullback jY₀).mapIso e_mid ≪≫ e₂).hom.hom.app
          (jY₀ ⁻¹ᵁ 𝒰))
        (jY₀.pullbackSections (ℒs_Y₀ i).obj 𝒰 s) =
        e₂.hom.hom.app (jY₀ ⁻¹ᵁ 𝒰)
          (jY₀.pullbackSections
            ((InvertibleSheaf.pullback ψ₀).obj ((InvertibleSheaf.pullback π₁₀).obj
              (ℒs₀ (finCongr hdim i)))).obj 𝒰 (e_mid.hom.hom.app 𝒰 s)) := by
      change e₂.hom.hom.app (jY₀ ⁻¹ᵁ 𝒰)
        (((Scheme.Modules.pullback jY₀).map e_mid.hom.hom).app (jY₀ ⁻¹ᵁ 𝒰)
          (jY₀.pullbackSections (ℒs_Y₀ i).obj 𝒰 s)) = _
      rw [Scheme.Hom.pullbackSections_naturality]
    rw [h1]
    exact (isInducedByModel_iff h𝒴₀ _ e₂ (ms_Y i)).mp he₂ p 𝒰
      (e_mid.hom.hom.app 𝒰 s) hs'
  choose es_Y₀ hind_Y₀ using hind_Y₀_ex
  have hfinY₀ := finite_topDim_reduction_points h𝒴₀
  obtain ⟨𝒴₁, _, _, jY₁, h𝒴₁, πY, _, hπY_over, hjY₁₀, hInjY₀⟩ :=
    exists_separating_integral_model K h𝒴₀
      (topDimReductionSet K h𝒴₀) hfinY₀.1 hfinY₀.2
  let _ := h𝒳₀.isProper_model
  let _ := h𝒳₁.isProper_model
  let _ := h𝒴₀.isProper_model
  let _ := h𝒴₁.isProper_model
  let _ : IsIso (Scheme.Hom.functionFieldMap (𝟙 Y)) := by
    rw [Scheme.Hom.functionFieldMap_id]; infer_instance
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  have hlhs := integralContinuous_algModelMeasure_eq_sum_shilov
    h𝒳₀ h𝒳₁ h𝒴₁ π₁₀ hπ₁₀_over hj₁₀
    hInj₀ φ (πY ≫ ψ₀) (by rw [Category.assoc, hψ₀_over, hπY_over])
    (by rw [← Category.assoc, hjY₁₀, hjψ₀]) hdim Ls ms hms ℒs₀ es₀ hnef₀ hind₀ f
  have hrhs := integralContinuous_algModelMeasure_eq_sum_shilov
    h𝒴₀ h𝒴₁ h𝒴₁ πY hπY_over hjY₁₀
    hInjY₀ (𝟙 Y) (𝟙 𝒴₁) (Category.id_comp _) (by simp) rfl
    Ls_Y ms_Y hms_Y ℒs_Y₀ es_Y₀ hnef_Y₀ hind_Y₀ (f.comp (φ.berkovichMap K))
  simp only [ContinuousMap.coe_comp, Function.comp_apply] at hrhs
  dsimp only at hlhs hrhs
  rw [hlhs, hrhs]
  let S_X := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴₁ h𝒴₁ ↦
    π₁₀ ((πY ≫ ψ₀) ξ.1) ∈ topSpecialFiberPoints K X 𝒳₀ h𝒳₀)
  let S_Y := Finset.univ.filter (fun ξ : topSpecialFiberPoints K Y 𝒴₁ h𝒴₁ ↦
    πY ((𝟙 𝒴₁) ξ.1) ∈ topSpecialFiberPoints K Y 𝒴₀ h𝒴₀)
  have hsub : S_X ⊆ S_Y := fun ξ hξ ↦ by
    have hξ₀ := (Finset.mem_filter.mp hξ).2
    have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴₁ ξ.2
    have hξY₀_sf : (𝒴₀ ↘ Spec (.of R)) (πY ξ.1) = IsLocalRing.closedPoint R := by
      change (πY ≫ (𝒴₀ ↘ Spec (.of R))) ξ.1 = IsLocalRing.closedPoint R
      rw [hπY_over]; exact hξ_sf
    have hξ₀_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
    have htr₀ := trdeg_of_mem_topSpecialFiberPoints h𝒳₀ hξ₀
    have htrY₀ : let _ := (specialFiberResidueFieldHom K 𝒴₀ hξY₀_sf).toAlgebra
        Algebra.trdeg κ (𝒴₀.residueField (πY ξ.1)) = (Y.varietyDim K : Cardinal) := by
      refine le_antisymm (trdeg_residueField_le_varietyDim_of_model K h𝒴₀ hξY₀_sf) ?_
      have h1 := GraphCompactification.trdeg_le_of_hom_specialFiber K (ψ₀ ≫ π₁₀)
        (by rw [Category.assoc, hπ₁₀_over, hψ₀_over]) hξY₀_sf hξ₀_sf
      rw [hdim, ← htr₀]
      exact h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_topSpecialFiberPoints_iff h𝒴₀).mpr
        ⟨hξY₀_sf, maximal_of_trdeg_eq_varietyDim h𝒴₀ hξY₀_sf htrY₀, htrY₀⟩⟩
  let ℒs_lhs : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴₁ := fun i ↦
    (InvertibleSheaf.pullback ((πY ≫ ψ₀) ≫ π₁₀)).obj (ℒs₀ (finCongr hdim i))
  let ℒs_rhs : Fin (Y.varietyDim K) → InvertibleSheaf 𝒴₁ := fun i ↦
    (InvertibleSheaf.pullback (𝟙 𝒴₁ ≫ πY)).obj (ℒs_Y₀ (finCongr rfl i))
  have hsnap_iso : ∀ ξ : topSpecialFiberPoints K Y 𝒴₁ h𝒴₁,
      specialFiberPtSnapper K 𝒴₁ (closedPoint_of_mem_topSpecialFiberPoints h𝒴₁ ξ.2)
          (Y.varietyDim K) ℒs_lhs =
        specialFiberPtSnapper K 𝒴₁ (closedPoint_of_mem_topSpecialFiberPoints h𝒴₁ ξ.2)
          (Y.varietyDim K) ℒs_rhs := fun ξ ↦ by
    have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴₁ ξ.2
    obtain ⟨W, _, _, ιW, _, hpropW, hfacW, hgenW, _⟩ :=
      exists_integral_specialFiber_component K 𝒴₁ hξ_sf
    rw [specialFiberPtSnapper_eq h𝒴₁ hξ_sf ιW hpropW hfacW hgenW le_rfl ℒs_lhs,
      specialFiberPtSnapper_eq h𝒴₁ hξ_sf ιW hpropW hfacW hgenW le_rfl ℒs_rhs]
    refine snapperIntersection_congr_iso κ fun i ↦ ?_
    have hcomp_iso : ℒs_lhs i ≅ ℒs_rhs i := by
      refine ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒴₁) ?_
      exact ((Scheme.Modules.pullbackCongr (by simp [Category.assoc] :
          (πY ≫ ψ₀) ≫ π₁₀ = (𝟙 𝒴₁ ≫ πY) ≫ (ψ₀ ≫ π₁₀))).app
          (ℒs₀ (finCongr hdim i)).obj) ≪≫
        ((Scheme.Modules.pullbackComp (𝟙 𝒴₁ ≫ πY) (ψ₀ ≫ π₁₀)).app
          (ℒs₀ (finCongr hdim i)).obj).symm
    exact (InvertibleSheaf.pullback ιW).mapIso hcomp_iso.symm
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [Scheme.Hom.berkovichMap_id, ContinuousMap.id_apply]
    rw [hsnap_iso ξ]
  · intro ξ _ hnot
    have hξ_sf := closedPoint_of_mem_topSpecialFiberPoints h𝒴₁ ξ.2
    have hξ₀_sf : (𝒳₀ ↘ Spec (.of R)) (((πY ≫ ψ₀) ≫ π₁₀) ξ.1) =
        IsLocalRing.closedPoint R := by
      change (((πY ≫ ψ₀) ≫ π₁₀) ≫ (𝒳₀ ↘ Spec (.of R))) ξ.1 =
        IsLocalRing.closedPoint R
      rw [Category.assoc, Category.assoc, hπ₁₀_over, hψ₀_over, hπY_over]; exact hξ_sf
    have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳₀ hξ₀_sf).toAlgebra
        Algebra.trdeg κ (𝒳₀.residueField (((πY ≫ ψ₀) ≫ π₁₀) ξ.1)) <
          (Y.varietyDim K : Cardinal) := by
      rw [hdim]
      refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳₀ hξ₀_sf)
        fun heq ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_topSpecialFiberPoints_iff h𝒳₀).mpr
            ⟨hξ₀_sf, maximal_of_trdeg_eq_varietyDim h𝒳₀ hξ₀_sf heq, heq⟩⟩)
    have hzero := specialFiberPtSnapper_pullback_eq_zero_of_target_trdeg_lt h𝒳₀ h𝒴₁
      ((πY ≫ ψ₀) ≫ π₁₀)
      (by rw [Category.assoc, Category.assoc, hπ₁₀_over, hψ₀_over, hπY_over])
      hξ_sf hξ₀_sf htr_lt (fun i ↦ ℒs₀ (finCongr hdim i))
    rw [← hsnap_iso ξ]
    change _ * _ * (specialFiberPtSnapper K 𝒴₁ hξ_sf (Y.varietyDim K) ℒs_lhs : ℝ) = 0
    rw [hzero, Int.cast_zero, mul_zero]

end ShilovIntegralFormula

end AlgebraicGeometry.ModelIBP
