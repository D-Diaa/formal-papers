module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.ModelFunction

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Construction
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-!
# Blowup Model Metric Evaluation, Vertical Nefness, and Master Existence Theorem

Verifies that the twisted line bundle `ℒ' = π^* ℒ₁ ⊗ E` on the blowup `𝒳' = Bl_I(𝒳)` induces the
target continuous metric `m'` with exact norm formula
`‖e₁(j^* s₁)‖_{m'}(p) = (max 1 (‖ϖ‖^{-N} * |j^* g|(p)))^{-1}`, proves vertical nefness of
`ℒ'` whenever `ℒ₁` and `ℒ₂` are vertically nef, and assembles the master theorem
`exists_blowup_model_of_hom`.

## Main declarations

- `AlgebraicGeometry.exists_blowup_model_of_hom`: master blowup model metric existence and
  vertical-nefness preservation theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

open BlowupModelMetric

section BlowupEvaluation

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Step 7: Verify that `(𝒳', ℒ', e')` induces the target metric `m'`. -/
private lemma blowup_isInducedByModel {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ϖ : NormedField.valuationSubring K} [IsLocalization.Away ϖ K]
    (hϖ_ne : (ϖ : K) ≠ 0)
    {L : InvertibleSheaf X} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L)
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    [Scheme.Over (blowupIdeal K ϖ φ N).blowup (Spec (.of (NormedField.valuationSubring K)))]
    (hπ_over : (blowupIdeal K ϖ φ N).blowupToBase ≫
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      ((blowupIdeal K ϖ φ N).blowup ↘ Spec (.of (NormedField.valuationSubring K))))
    {j' : X ⟶ (blowupIdeal K ϖ φ N).blowup}
    (hj'π : j' ≫ (blowupIdeal K ϖ φ N).blowupToBase = j)
    (h𝒳' : IsProperFlatModelOver K X (blowupIdeal K ϖ φ N).blowup j')
    (m' : ContinuousMetric K L)
    (hm' : ∀ (p : X.BerkovichAnalytification K) (𝒰 : 𝒳.affineOpens)
      (s₁ : Γ(ℒ₁.obj, 𝒰)) (s₂ : Γ(ℒ₂.obj, 𝒰)) (g : Γ(𝒳, 𝒰)),
      reductionCenter h𝒳 p ∈ 𝒰.1 →
      𝒰.1 ≤ ℒ₁.obj.nonvanishingLocus s₁ →
      𝒰.1 ≤ ℒ₂.obj.nonvanishingLocus s₂ →
      φ.app 𝒰 s₂ = g • s₁ →
      m'.norm (j ⁻¹ᵁ 𝒰) (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₁.obj 𝒰 s₁)) p =
        (max 1 (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p))⁻¹) :
    IsInducedByModel h𝒳' (blowupLineBundle ϖ φ N)
      (blowupGenericFiberIso h𝒳 hϖ_ne e₁ φ N hj'π) m' := by
  let I := blowupIdeal K ϖ φ N; let 𝒳' := I.blowup; let π := I.blowupToBase
  let E := I.comap π; have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  let ℒ' := blowupLineBundle ϖ φ N; let ι_E := blowupLineBundleIncl π ℒ₁ hE
  let ϖu : Kˣ := Units.mk0 (ϖ : K) hϖ_ne
  let e' := blowupGenericFiberIso h𝒳 hϖ_ne e₁ φ N hj'π
  refine isInducedByModel_of_exists h𝒳' ℒ' e' m' fun p ↦ ?_
  let x' := reductionCenter h𝒳' p
  obtain ⟨𝒰, s₁, s₂, g, 𝒱, _, h𝒱𝒰, h, hx𝒰, hx'𝒱, hs₁, hs₂, hg, hh, hE𝒱⟩ :=
    blowup_local_chart ϖ φ N x' ⊤ trivial
  obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hba⟩ := blowup_local_magic ϖ φ N h𝒱𝒰 hs₁ hs₂ hg hh hE𝒱
  have hred : π x' = reductionCenter h𝒳 p :=
    reductionCenter_map_of_domination h𝒳 h𝒳' π hj'π hπ_over p
  have hred𝒰 : reductionCenter h𝒳 p ∈ 𝒰.1 := hred ▸ hx𝒰
  let s₁' : Γ(((InvertibleSheaf.pullback π).obj ℒ₁).obj, 𝒱.1) :=
    π.pullbackSectionsLE ℒ₁.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₁
  have hs₁' := le_nonvanishingLocus_pullbackSectionsLE π ℒ₁ h𝒱𝒰 hs₁
  let σ : Γ(ℒ'.obj, 𝒱.1) :=
    ContinuousMetric.tensorSection 𝒱.1 s₁'
      (effectiveCartierSection hE h (E.mem_sections_of_ideal_eq_span hE𝒱))
  have hσ_nv : x' ∈ ℒ'.obj.nonvanishingLocus σ :=
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (hs₁' hx'𝒱)
      (le_nonvanishingLocus_effectiveCartierSection hE hh hE𝒱 hx'𝒱)
  refine ⟨𝒱.1, σ, hσ_nv, ?_⟩
  have hle_j : j' ⁻¹ᵁ 𝒱.1 ≤ j ⁻¹ᵁ 𝒰.1 := by
    rw [← hj'π, Scheme.Hom.comp_preimage]
    exact Set.preimage_mono h𝒱𝒰
  have hp𝒱 : p.point ∈ j' ⁻¹ᵁ 𝒱.1 := mem_of_reductionCenter_mem h𝒳' hx'𝒱
  have hsec_e' : e'.hom.hom.app (j' ⁻¹ᵁ 𝒱.1) (j'.pullbackSections ℒ'.obj 𝒱.1 σ) =
      (X.presheaf.map (homOfLE (le_top : j' ⁻¹ᵁ 𝒱.1 ≤ ⊤)).op
          ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (((ϖu ^ N)⁻¹ : Kˣ) : K))) *
        j'.app 𝒱.1 h) •
      L.obj.presheaf.map (homOfLE hle_j).op
        (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰.1) (j.pullbackSections ℒ₁.obj 𝒰.1 s₁)) := by
    let t₁' : Γ(((InvertibleSheaf.pullback j').obj ((InvertibleSheaf.pullback π).obj ℒ₁)).obj,
        j' ⁻¹ᵁ 𝒱.1) :=
      j'.pullbackSections ((InvertibleSheaf.pullback π).obj ℒ₁).obj 𝒱.1 s₁'
    have h1 : ((Scheme.Modules.pullback j').map ι_E).app (j' ⁻¹ᵁ 𝒱.1)
        (j'.pullbackSections ℒ'.obj 𝒱.1 σ) = j'.app 𝒱.1 h • t₁' := by
      rw [Scheme.Hom.pullbackSections_naturality]
      dsimp only [ι_E, σ, t₁']
      rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, map_smulₛₗ]
      rfl
    have h2 : (pullbackDominationIso hj'π ℒ₁).hom.hom.app (j' ⁻¹ᵁ 𝒱.1) t₁' =
        ((InvertibleSheaf.pullback j).obj ℒ₁).obj.presheaf.map (homOfLE hle_j).op
          (j.pullbackSections ℒ₁.obj 𝒰.1 s₁) := by
      have hcomp := Scheme.Hom.pullbackSectionsLE_comp_hom π ℒ₁.obj 𝒰.1 j' 𝒱.1 h𝒱𝒰 le_rfl s₁
      have hcongr := Scheme.Hom.pullbackSectionsLE_congr (j' ≫ π) ℒ₁.obj 𝒰.1 (j' ⁻¹ᵁ 𝒱.1)
        (Set.preimage_mono h𝒱𝒰) hj'π s₁
      have hself : j'.pullbackSections ((Scheme.Modules.pullback π).obj ℒ₁.obj) 𝒱.1 s₁' =
          j'.pullbackSectionsLE ((Scheme.Modules.pullback π).obj ℒ₁.obj) 𝒱.1 (j' ⁻¹ᵁ 𝒱.1)
            le_rfl (π.pullbackSectionsLE ℒ₁.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₁) := by
        rw [Scheme.Hom.pullbackSectionsLE_self]
      change ((Scheme.Modules.pullbackCongr hj'π).hom.app ℒ₁.obj).app (j' ⁻¹ᵁ 𝒱.1)
          (((Scheme.Modules.pullbackComp j' π).hom.app ℒ₁.obj).app (j' ⁻¹ᵁ 𝒱.1)
            (j'.pullbackSections ((Scheme.Modules.pullback π).obj ℒ₁.obj) 𝒱.1 s₁')) =
        ((Scheme.Modules.pullback j).obj ℒ₁.obj).presheaf.map (homOfLE hle_j).op
          (j.pullbackSections ℒ₁.obj 𝒰.1 s₁)
      rw [hself, hcomp, hcongr, Scheme.Hom.pullbackSectionsLE_apply]
    have h3 : (e₁.hom.hom.app (j' ⁻¹ᵁ 𝒱.1))
        (((InvertibleSheaf.pullback j).obj ℒ₁).obj.presheaf.map (homOfLE hle_j).op
          (j.pullbackSections ℒ₁.obj 𝒰.1 s₁)) =
        L.obj.presheaf.map (homOfLE hle_j).op
          (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰.1) (j.pullbackSections ℒ₁.obj 𝒰.1 s₁)) :=
      (hom_app_naturality e₁.hom.hom (homOfLE hle_j) _).symm
    change (scalarAut (ϖu ^ N)⁻¹ L).hom.hom.app (j' ⁻¹ᵁ 𝒱.1)
      (e₁.hom.hom.app (j' ⁻¹ᵁ 𝒱.1)
        ((pullbackDominationIso hj'π ℒ₁).hom.hom.app (j' ⁻¹ᵁ 𝒱.1)
          (((Scheme.Modules.pullback j').map ι_E).app (j' ⁻¹ᵁ 𝒱.1)
            (j'.pullbackSections ℒ'.obj 𝒱.1 σ)))) = _
    rw [h1, Scheme.Modules.Hom.app_smul, h2, Scheme.Modules.Hom.app_smul, h3,
      Scheme.Modules.Hom.app_smul, scalarAut_hom_app, smul_smul, mul_comm]
  have hmax_a : max (X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 a₁) p)
      (X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 a₂) p) = 1 := by
    have ha₁_le := evalNorm_pullback_le_one_of_mem_reductionCenter h𝒳' p a₁ hx'𝒱
    have ha₂_le := evalNorm_pullback_le_one_of_mem_reductionCenter h𝒳' p a₂ hx'𝒱
    have hdisj_a : x' ∈ 𝒳'.basicOpen a₁ ∨ x' ∈ 𝒳'.basicOpen a₂ := by
      by_contra hnot
      push Not at hnot
      have hm₁ : 𝒳'.presheaf.germ 𝒱.1 x' hx'𝒱 a₁ ∈
          IsLocalRing.maximalIdeal (𝒳'.presheaf.stalk x') :=
        (IsLocalRing.mem_maximalIdeal _).mpr
          (mt (𝒳'.mem_basicOpen a₁ x' hx'𝒱).mpr hnot.1)
      have hm₂ : 𝒳'.presheaf.germ 𝒱.1 x' hx'𝒱 a₂ ∈
          IsLocalRing.maximalIdeal (𝒳'.presheaf.stalk x') :=
        (IsLocalRing.mem_maximalIdeal _).mpr
          (mt (𝒳'.mem_basicOpen a₂ x' hx'𝒱).mpr hnot.2)
      have h1mem : (1 : 𝒳'.presheaf.stalk x') ∈
          IsLocalRing.maximalIdeal (𝒳'.presheaf.stalk x') := by
        have hg1 := congrArg (𝒳'.presheaf.germ 𝒱.1 x' hx'𝒱) hba
        rw [map_add, map_mul, map_mul, map_one] at hg1
        rw [← hg1]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm₁) (Ideal.mul_mem_left _ _ hm₂)
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    rcases hdisj_a with h1 | h2
    · rw [evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳' p a₁ h1]
      exact max_eq_left ha₂_le
    · rw [evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳' p a₂ h2]
      exact max_eq_right ha₁_le
  have hev_a1h : X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 (a₁ * h)) p = ‖(ϖ : K)‖ ^ N := by
    rw [ha₁]
    have hnat := ConcreteCategory.congr_hom (j'.naturality (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op)
      (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))
    change j'.app 𝒱.1 (𝒳'.presheaf.map (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op
        (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))) =
      X.presheaf.map (homOfLE (le_top : j' ⁻¹ᵁ 𝒱.1 ≤ ⊤)).op
        (j'.appTop (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))) at hnat
    have hjπ_top : j'.appTop (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) =
        j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hj'π]
    rw [hnat, hjπ_top, map_pow, j_appTop_modelUniformizer h𝒳 ϖ, ← map_pow, ← map_pow,
      evalNorm_baseScalar ((ϖ : K) ^ N) (j' ⁻¹ᵁ 𝒱.1) hp𝒱, norm_pow]
  have hev_a2h : X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 (a₂ * h)) p =
      X.evalNorm K (j ⁻¹ᵁ 𝒰.1) (j.app 𝒰.1 g) p := by
    rw [ha₂]
    have hnat : j'.app 𝒱.1 (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) =
        X.presheaf.map (homOfLE hle_j).op (j.app 𝒰.1 g) := by
      have h1 := ConcreteCategory.congr_hom (j'.naturality (homOfLE h𝒱𝒰).op) (π.app 𝒰.1 g)
      change j'.app 𝒱.1 (𝒳'.presheaf.map (homOfLE h𝒱𝒰).op (π.app 𝒰.1 g)) =
        X.presheaf.map (homOfLE (Set.preimage_mono h𝒱𝒰)).op
          (j'.app (π ⁻¹ᵁ 𝒰.1) (π.app 𝒰.1 g)) at h1
      have h2 : j'.app (π ⁻¹ᵁ 𝒰.1) (π.app 𝒰.1 g) =
          X.presheaf.map (eqToHom (by rw [← Scheme.Hom.comp_preimage, hj'π]) :
            j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰.1) ⟶ j ⁻¹ᵁ 𝒰.1).op (j.app 𝒰.1 g) := by
        have hc := ConcreteCategory.congr_hom (Scheme.Hom.congr_app hj'π 𝒰.1) g
        dsimp only [π, I]
        rw [Scheme.Hom.comp_app, ConcreteCategory.comp_apply] at hc
        exact hc
      change j'.app 𝒱.1 (𝒳'.presheaf.map (homOfLE h𝒱𝒰).op (π.app 𝒰.1 g)) = _
      rw [h1, h2]
      change (X.presheaf.map (eqToHom (by rw [← Scheme.Hom.comp_preimage, hj'π]) :
          j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰.1) ⟶ j ⁻¹ᵁ 𝒰.1).op ≫
        X.presheaf.map (homOfLE (Set.preimage_mono h𝒱𝒰) :
          j' ⁻¹ᵁ 𝒱.1 ⟶ j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰.1)).op) (j.app 𝒰.1 g) = _
      rw [← Functor.map_comp, ← op_comp]
      rfl
    rw [hnat, X.evalNorm_res hle_j _ hp𝒱]
  have hinv_norm : ‖(((ϖu ^ N)⁻¹ : Kˣ) : K)‖ = ‖(ϖ : K)‖⁻¹ ^ N := by
    simp [ϖu]
  have hcoeff : ‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 h) p =
      max 1 (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰.1) (j.app 𝒰.1 g) p) := by
    have hnn : 0 ≤ ‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 h) p :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _) (X.evalNorm_nonneg _ _ _)
    calc
      ‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 h) p
        = (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 h) p) *
            max (X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 a₁) p)
              (X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 a₂) p) := by
          rw [hmax_a, mul_one]
      _ = max (‖(ϖ : K)‖⁻¹ ^ N *
              (X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 a₁) p *
                X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 h) p))
            (‖(ϖ : K)‖⁻¹ ^ N *
              (X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 a₂) p *
                X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 h) p)) := by
          rw [mul_max_of_nonneg _ _ hnn]
          congr 1 <;> ring
      _ = max (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 (a₁ * h)) p)
            (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j' ⁻¹ᵁ 𝒱.1) (j'.app 𝒱.1 (a₂ * h)) p) := by
          rw [← X.evalNorm_mul, ← X.evalNorm_mul, ← map_mul, ← map_mul]
      _ = max (‖(ϖ : K)‖⁻¹ ^ N * ‖(ϖ : K)‖ ^ N)
            (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰.1) (j.app 𝒰.1 g) p) := by
          rw [hev_a1h, hev_a2h]
      _ = max 1 (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰.1) (j.app 𝒰.1 g) p) := by
          rw [← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hϖ_ne), one_pow]
  rw [hsec_e', m'.norm_smul, X.evalNorm_mul, evalNorm_baseScalar _ (j' ⁻¹ᵁ 𝒱.1) hp𝒱,
    hinv_norm, m'.norm_res hle_j _ p hp𝒱,
    hm' p 𝒰 s₁ s₂ g hred𝒰 hs₁ hs₂ hg, hcoeff]
  have hpos : (0 : ℝ) < max 1 (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰.1) (j.app 𝒰.1 g) p) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact mul_inv_cancel₀ hpos.ne'

/-- Step 8: Vertical nefness of `ℒ' = π^* ℒ₁ ⊗ E` when both `ℒ₁` and `ℒ₂` are vertically nef. -/
theorem blowup_isVerticallyNefOver {𝒳 : Scheme.{u}}
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    [Scheme.Over (blowupIdeal K ϖ φ N).blowup (Spec (.of (NormedField.valuationSubring K)))]
    (hπ_over : (blowupIdeal K ϖ φ N).blowupToBase ≫
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      ((blowupIdeal K ϖ φ N).blowup ↘ Spec (.of (NormedField.valuationSubring K))))
    (hnef₁ : IsVerticallyNefOver K 𝒳 ℒ₁) (hnef₂ : IsVerticallyNefOver K 𝒳 ℒ₂) :
    IsVerticallyNefOver K (blowupIdeal K ϖ φ N).blowup (blowupLineBundle ϖ φ N) := by
  let R := NormedField.valuationSubring K
  let I := blowupIdeal K ϖ φ N
  let 𝒳' := I.blowup
  let π := I.blowupToBase
  let E := I.comap π
  have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
  let ℒ' := blowupLineBundle ϖ φ N
  let ι_E := blowupLineBundleIncl π ℒ₁ hE
  have hι_E_inj := blowupLineBundleIncl_injective ϖ φ N
  obtain ⟨α₁, α₂, hα₁, hα₂⟩ := exists_blowup_lifts ϖ φ N
  rw [isVerticallyNefOver_iff]
  intro C _ _ _ _ hdim f hf
  let κ := IsLocalRing.ResidueField R
  have hkrull : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have _ : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of κ)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (C ↘ Spec (.of κ))).mpr hkrull.le
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    InvertibleSheaf.finiteDimensional_cohomology_zero κ
      (TauCeti.AlgebraicGeometry.coheight_le_of_relativeDimensionLE_of_field (d := 1)
        (C ↘ Spec (.of κ)))
      (InvertibleSheaf.trivial C)
  have _ : FiniteDimensional κ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_isProper κ hkrull
  obtain ⟨y⟩ : Nonempty C := inferInstance
  obtain ⟨𝒰, s₁, s₂, g, 𝒱, _, h𝒱𝒰, h, _, hfy𝒱, hs₁, hs₂, hg, hh, hE𝒱⟩ :=
    blowup_local_chart ϖ φ N (f y) ⊤ trivial
  obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hba⟩ := blowup_local_magic ϖ φ N h𝒱𝒰 hs₁ hs₂ hg hh hE𝒱
  have h1_ne_0 : (1 : Γ(C, f ⁻¹ᵁ 𝒱.1)) ≠ 0 := by
    intro h10
    have hgerm := congrArg (C.presheaf.germ (f ⁻¹ᵁ 𝒱.1) y hfy𝒱) h10
    rw [map_one, map_zero] at hgerm
    exact one_ne_zero hgerm
  have ha_or : f.app 𝒱.1 a₁ ≠ 0 ∨ f.app 𝒱.1 a₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 := congrArg (f.app 𝒱.1) hba
    rw [map_add, map_mul, map_mul, map_one, hboth.1, hboth.2, mul_zero, mul_zero, add_zero] at h0
    exact h1_ne_0 h0.symm
  let s₁' : Γ(((InvertibleSheaf.pullback π).obj ℒ₁).obj, 𝒱.1) :=
    π.pullbackSectionsLE ℒ₁.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₁
  let s₂' : Γ(((InvertibleSheaf.pullback π).obj ℒ₂).obj, 𝒱.1) :=
    π.pullbackSectionsLE ℒ₂.obj 𝒰.1 𝒱.1 h𝒱𝒰 s₂
  have hs₁' := le_nonvanishingLocus_pullbackSectionsLE π ℒ₁ h𝒱𝒰 hs₁
  let σ : Γ(ℒ'.obj, 𝒱.1) :=
    ContinuousMetric.tensorSection 𝒱.1 s₁'
      (effectiveCartierSection hE h (E.mem_sections_of_ideal_eq_span hE𝒱))
  have hσ_nv : 𝒱.1 ≤ ℒ'.obj.nonvanishingLocus σ := fun z hz ↦
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem (hs₁' hz)
      (le_nonvanishingLocus_effectiveCartierSection hE hh hE𝒱 hz)
  have hfσ_nv : f ⁻¹ᵁ 𝒱.1 ≤ ((InvertibleSheaf.pullback f).obj ℒ').obj.nonvanishingLocus
      (f.pullbackSections ℒ'.obj 𝒱.1 σ) := fun z hz ↦
    mem_nonvanishingLocus_pullbackSections f ℒ' σ (hσ_nv hz)
  have hdeg_of_hom : ∀ (ℒᵢ : InvertibleSheaf 𝒳) (hnef : IsVerticallyNefOver K 𝒳 ℒᵢ)
      (α : ((InvertibleSheaf.pullback π).obj ℒᵢ).obj ⟶ ℒ'.obj),
      (Scheme.Modules.pullback f).map α ≠ 0 →
      0 ≤ LineBundleClass.intersectionNumber κ f (LineBundleClass.mk ℒ') := by
    intro ℒᵢ hnef α hα_ne
    let M : InvertibleSheaf C :=
      (InvertibleSheaf.pullback f).obj ((InvertibleSheaf.pullback π).obj ℒᵢ)
    let N' : InvertibleSheaf C := (InvertibleSheaf.pullback f).obj ℒ'
    obtain ⟨τ, hτ⟩ := nonzero_section_of_nonzero_hom (M := M) (N := N')
      ((Scheme.Modules.pullback f).map α) hα_ne
    have hτ_deg : 0 ≤ (N'.tensorProduct M.dual).eulerDegree κ :=
      InvertibleSheaf.eulerDegree_nonneg_of_ne_zero κ (N'.tensorProduct M.dual) τ hτ
    rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mul_of_isIntegral,
      LineBundleClass.eulerDegree_inv_of_isIntegral] at hτ_deg
    have hN' : LineBundleClass.eulerDegree κ (LineBundleClass.mk N') =
        LineBundleClass.intersectionNumber κ f (LineBundleClass.mk ℒ') := by
      rw [LineBundleClass.intersectionNumber_mk, LineBundleClass.eulerDegree_mk]
    have hM : LineBundleClass.eulerDegree κ (LineBundleClass.mk M) =
        LineBundleClass.intersectionNumber κ (f ≫ π) (LineBundleClass.mk ℒᵢ) := by
      rw [LineBundleClass.eulerDegree_mk, ← LineBundleClass.intersectionNumber_mk,
        ← LineBundleClass.pullback_mk π ℒᵢ, LineBundleClass.intersectionNumber_pullback]
    rw [hN', hM] at hτ_deg
    have hℒᵢ_nonneg : 0 ≤ LineBundleClass.intersectionNumber κ (f ≫ π) (LineBundleClass.mk ℒᵢ) :=
      (isVerticallyNefOver_iff ..).mp hnef C hdim (f ≫ π) (by rw [Category.assoc, hπ_over, hf])
    omega
  rcases ha_or with ha₁_ne | ha₂_ne
  · apply hdeg_of_hom ℒ₁ hnef₁ α₁
    intro h0
    have hα₁_s₁ : α₁.app 𝒱.1 s₁' = a₁ • σ := hι_E_inj 𝒱.1 (by
      have happ := congrArg (fun m ↦ m.app 𝒱.1 s₁') hα₁
      change ι_E.app 𝒱.1 (α₁.app 𝒱.1 s₁') =
        (scalarEndo (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) _).app 𝒱.1 s₁' at happ
      have hRHS : ι_E.app 𝒱.1 (a₁ • σ) =
          (𝒳'.presheaf.map (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op
            (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))) • s₁' := by
        rw [Scheme.Modules.Hom.app_smul]
        dsimp only [ι_E, σ]
        rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, smul_smul, ha₁]
      exact happ.trans hRHS.symm)
    have hfeq := congrArg (fun m ↦ m.app (f ⁻¹ᵁ 𝒱.1) (f.pullbackSections _ 𝒱.1 s₁')) h0
    rw [Scheme.Hom.pullbackSections_naturality f ((InvertibleSheaf.pullback π).obj ℒ₁).obj 𝒱.1
      α₁ s₁', hα₁_s₁, map_smulₛₗ] at hfeq
    have hfeq0 : (f.app 𝒱.1 a₁) • f.pullbackSections ℒ'.obj 𝒱.1 σ = 0 := hfeq
    have hfa₁0 : f.app 𝒱.1 a₁ = 0 :=
      Scheme.Modules.injective_smul_of_le_nonvanishingLocus hfσ_nv
        (hfeq0.trans (zero_smul _ _).symm)
    exact ha₁_ne hfa₁0
  · apply hdeg_of_hom ℒ₂ hnef₂ α₂
    intro h0
    have hα₂_s₂ : α₂.app 𝒱.1 s₂' = a₂ • σ := hι_E_inj 𝒱.1 (by
      have happ := congrArg (fun m ↦ m.app 𝒱.1 s₂') hα₂
      change ι_E.app 𝒱.1 (α₂.app 𝒱.1 s₂') = ((Scheme.Modules.pullback π).map φ).app 𝒱.1 s₂' at happ
      have hRHS : ι_E.app 𝒱.1 (a₂ • σ) = (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) • s₁' := by
        rw [Scheme.Modules.Hom.app_smul]
        dsimp only [ι_E, σ]
        rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, smul_smul, ha₂]
      have hnat : ((Scheme.Modules.pullback π).map φ).app 𝒱.1 s₂' =
          (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) • s₁' :=
        (Scheme.Hom.pullbackSectionsLE_naturality π ℒ₂.obj 𝒰.1 𝒱.1 h𝒱𝒰 φ s₂).trans (by
          rw [hg, map_smulₛₗ]; rfl)
      exact (happ.trans hnat).trans hRHS.symm)
    have hfeq := congrArg (fun m ↦ m.app (f ⁻¹ᵁ 𝒱.1) (f.pullbackSections _ 𝒱.1 s₂')) h0
    rw [Scheme.Hom.pullbackSections_naturality f ((InvertibleSheaf.pullback π).obj ℒ₂).obj 𝒱.1
      α₂ s₂', hα₂_s₂, map_smulₛₗ] at hfeq
    have hfeq0 : (f.app 𝒱.1 a₂) • f.pullbackSections ℒ'.obj 𝒱.1 σ = 0 := hfeq
    have hfa₂0 : f.app 𝒱.1 a₂ = 0 :=
      Scheme.Modules.injective_smul_of_le_nonvanishingLocus hfσ_nv
        (hfeq0.trans (zero_smul _ _).symm)
    exact ha₂_ne hfa₂0

/-- **Master Blowup Construction**: blowing up `I = (ϖ^N) + im(φ ⊗ ℒ₁^∨)` produces a proper flat
model `(𝒳', j')` with line bundle `ℒ' = π^* ℒ₁ ⊗ E` inducing any continuous metric `m'` whose
norm on trivializing frames matches `(max 1 (‖ϖ‖^{-N} * |j^* g|(p)))⁻¹`, and `ℒ'` is vertically
nef whenever both `ℒ₁` and `ℒ₂` are vertically nef. -/
theorem exists_blowup_model_of_hom
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ϖ : NormedField.valuationSubring K} [IsLocalization.Away ϖ K]
    {L : InvertibleSheaf X} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L)
    (φ : ℒ₂.obj ⟶ ℒ₁.obj) (N : ℕ)
    (m' : ContinuousMetric K L)
    (hm' : ∀ (p : X.BerkovichAnalytification K) (𝒰 : 𝒳.affineOpens)
      (s₁ : Γ(ℒ₁.obj, 𝒰)) (s₂ : Γ(ℒ₂.obj, 𝒰)) (g : Γ(𝒳, 𝒰)),
      reductionCenter h𝒳 p ∈ 𝒰.1 →
      𝒰.1 ≤ ℒ₁.obj.nonvanishingLocus s₁ →
      𝒰.1 ≤ ℒ₂.obj.nonvanishingLocus s₂ →
      φ.app 𝒰 s₂ = g • s₁ →
      m'.norm (j ⁻¹ᵁ 𝒰) (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₁.obj 𝒰 s₁)) p =
        (max 1 (‖(ϖ : K)‖⁻¹ ^ N * X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p))⁻¹) :
    IsAlgebraicModelMetric K m' ∧
      (IsVerticallyNefOver K 𝒳 ℒ₁ → IsVerticallyNefOver K 𝒳 ℒ₂ →
        IsAlgebraicSemipositiveModelMetric K m') := by
  have hϖ_ne : (ϖ : K) ≠ 0 := by
    intro h0
    have hzero : ϖ = 0 := Subtype.ext h0
    have hunit : IsUnit (algebraMap (NormedField.valuationSubring K) K ϖ) :=
      IsLocalization.Away.algebraMap_isUnit (S := K) ϖ
    rw [hzero, map_zero] at hunit
    exact not_isUnit_zero hunit
  let I := blowupIdeal K ϖ φ N
  let 𝒳' := I.blowup
  let π := I.blowupToBase
  let _ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))) :=
    ⟨π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))⟩
  obtain ⟨j', hj'π, h𝒳'⟩ := blowup_properFlatModel h𝒳 ϖ φ N
  let ℒ' := blowupLineBundle ϖ φ N
  let e' := blowupGenericFiberIso h𝒳 hϖ_ne e₁ φ N hj'π
  have hind' : IsInducedByModel h𝒳' ℒ' e' m' :=
    blowup_isInducedByModel h𝒳 hϖ_ne e₁ φ N rfl hj'π h𝒳' m' hm'
  exact ⟨(isAlgebraicModelMetric_iff K m').mpr ⟨𝒳', inferInstance, j', h𝒳', ℒ', e', hind'⟩,
    fun hnef₁ hnef₂ ↦ (isAlgebraicSemipositiveModelMetric_iff K m').mpr
      ⟨𝒳', inferInstance, j', h𝒳', ℒ', e',
        blowup_isVerticallyNefOver ϖ φ N rfl hnef₁ hnef₂, hind'⟩⟩

end BlowupEvaluation

end AlgebraicGeometry
