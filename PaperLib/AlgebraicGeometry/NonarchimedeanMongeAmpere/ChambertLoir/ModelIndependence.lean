module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ModelMeasure

import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Construction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Evaluation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.BlowupModelMetric.Helpers
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperKleiman
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricStability
import TauCeti.RingTheory.Length

/-!
# Model Independence of Chambert–Loir Measures for Algebraic Semipositive Model Metrics

Proves that `modelMeasureOfModel K h𝒳 ℒs` depends only on the tuple of induced continuous
metrics `ms : ∀ i, ContinuousMetric K (Ls i)`, not on the choice of integral proper flat model
`(𝒳, j)` or vertically nef model bundles `ℒs`. Constructs the canonical Chambert–Loir measure
`algModelMeasure` for tuples of algebraic semipositive model metrics
(`IsAlgebraicSemipositiveModelMetric`), and establishes its basic properties: permutation and
isomorphism invariance, tensor-product coordinate additivity, total mass, invariance under constant
log-norm twists, power scaling, Radon regularity, and special-fiber localization.
-/

@[expose] public section

universe u

open CategoryTheory Filter Limits MeasureTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry.BlowupModelMetric TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

section Helpers

private lemma mem_basicOpen_reductionCenter_of_evalNorm_eq_one
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (p : X.BerkovichAnalytification K) {𝒰 : 𝒳.Opens} (u : Γ(𝒳, 𝒰))
    (hmem𝒰 : reductionCenter h𝒳 p ∈ 𝒰)
    (heq : X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 u) p = 1) :
    reductionCenter h𝒳 p ∈ 𝒳.basicOpen u := by
  by_contra hnot
  have hlt := evalNorm_pullback_lt_one_of_notMem_basicOpen_reductionCenter
    h𝒳 p u hmem𝒰 hnot
  linarith

private lemma fiberMultiplicity_pos_of_maximal
    {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hmax : Maximal (fun z : 𝒳 ↦
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ) :
    0 < (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity ξ := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let iκ : Spec (.of κ) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let 𝒳s : Scheme.{u} := Limits.pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := Limits.pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := Limits.pullback.snd p𝒳 iκ
  let _ : 𝒳s.Over (Spec (.of κ)) := ⟨snd⟩
  have hpb : IsPullback fst (𝒳s ↘ Spec (.of κ)) p𝒳 iκ :=
    IsPullback.of_hasPullback p𝒳 iκ
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  have _ : IsProper (𝒳s ↘ Spec (.of κ)) := MorphismProperty.of_isPullback hpb h𝒳.isProper_model
  have _ : LocallyOfFiniteType (𝒳s ↘ Spec (.of κ)) := inferInstance
  have _ : IsNoetherian 𝒳s :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝒳s ↘ Spec (.of κ))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst := MorphismProperty.of_isPullback hpb.flip ‹IsClosedImmersion iκ›
  have hrange_iκ : Set.range iκ = {IsLocalRing.closedPoint R} := by
    ext q
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      apply PrimeSpectrum.ext
      ext r
      have hbot : x.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right x.isPrime.ne_top
      change IsLocalRing.residue R r ∈ x.asIdeal ↔ r ∈ IsLocalRing.maximalIdeal R
      rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
    · rintro rfl
      refine ⟨IsLocalRing.closedPoint κ, PrimeSpectrum.ext ?_⟩
      ext r
      have hbot : (IsLocalRing.closedPoint κ).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint κ).isPrime.ne_top
      change IsLocalRing.residue R r ∈ (IsLocalRing.closedPoint κ).asIdeal ↔
        r ∈ IsLocalRing.maximalIdeal R
      rw [hbot, Ideal.mem_bot, IsLocalRing.residue_eq_zero_iff]
  have hrange : Set.range fst = {w : 𝒳 | p𝒳 w = IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, hrange_iκ]; rfl
  obtain ⟨z, hz⟩ : ξ ∈ Set.range fst := hrange.symm ▸ hξ
  have hzmax : IsMax z := fun w hle ↦ by
    have hsp : fst w ⤳ fst z := (Scheme.le_iff_specializes.mp hle).map fst.continuous
    have hfw : p𝒳 (fst w) = IsLocalRing.closedPoint R := by
      change fst w ∈ {x : 𝒳 | p𝒳 x = IsLocalRing.closedPoint R}
      rw [← hrange]; exact ⟨w, rfl⟩
    have hle_X : fst w ≤ fst z := by
      rw [hz]; exact hmax.2 hfw (by rw [← hz]; exact Scheme.le_iff_specializes.mpr hsp)
    exact le_of_eq (fst.isClosedEmbedding.injective
      ((Scheme.le_iff_specializes.mp hle_X).antisymm hsp).eq.symm)
  have hmax_fst : Maximal (fun w : 𝒳 ↦ p𝒳 w = IsLocalRing.closedPoint R) (fst z) := by
    rw [hz]; exact hmax
  have hcoht : Order.coheight z = 0 := Order.coheight_eq_zero.mpr hzmax
  have _ : IsArtinianRing (𝒳s.presheaf.stalk z) :=
    Scheme.isArtinianRing_stalk_of_coheight_eq_zero hcoht
  have hfin : Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  have hpos_len : 0 < Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z) :=
    Module.length_pos
  have hm := length_stalk_specialFiber_eq_fiberMultiplicity 𝒳 hmax_fst
  change (Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z)).toNat =
    p𝒳.fiberMultiplicity (fst z) at hm
  rw [hz] at hm
  rw [← hm]
  cases hl : Module.length (𝒳s.presheaf.stalk z) (𝒳s.presheaf.stalk z) with
  | top => exact absurd hl hfin
  | coe n =>
    simp only [ENat.toNat_natCast]
    exact_mod_cast (by simpa [hl] using hpos_len : 0 < (n : ℕ∞))

private lemma topologicalKrullDim_support_le_of_isEffectiveCartier {X : Scheme.{u}}
    [IsLocallyNoetherian X] {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    {d : ℕ} (hdim : topologicalKrullDim X ≤ ((d + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (I.support : Set X) ≤ (d : WithBot ℕ∞) := by
  have hsub_dim : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞) := by
    by_cases hne : Nonempty I.subscheme
    · have hadd := hI.topologicalKrullDim_subscheme_add_one_le.trans hdim
      cases hK : topologicalKrullDim I.subscheme using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe m =>
        cases m using ENat.recTopCoe with
        | top =>
          rw [hK] at hadd
          have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
          rw [htop] at hadd
          exact absurd (top_le_iff.mp (WithBot.coe_le_coe.mp hadd)) (ENat.natCast_ne_top (d + 1))
        | coe n =>
          rw [hK] at hadd
          have hle : n + 1 ≤ d + 1 := by
            have h1 : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
                (((d + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
              simpa [Nat.cast_add] using hadd
            exact_mod_cast h1
          exact_mod_cast (show n ≤ d by omega)
    · have hbot : topologicalKrullDim I.subscheme = ⊥ :=
        Order.krullDim_eq_bot_iff.mpr ⟨fun C ↦ hne ⟨C.isIrreducible.nonempty.some⟩⟩
      rw [hbot]; exact bot_le
  have hrange : Set.range I.subschemeι = (I.support : Set X) := I.range_subschemeι
  have heq_range : topologicalKrullDim I.subscheme = topologicalKrullDim (Set.range I.subschemeι) :=
    (topologicalKrullDim_range_of_isPreimmersion I.subschemeι).symm
  rw [← hrange, ← heq_range]; exact hsub_dim

private lemma snapperIntersection_mono_of_nonzero_hom (κ : Type u) [Field κ]
    {V : Scheme.{u}} [V.Over (Spec (.of κ))] [IsIntegral V]
    [IsProper (V ↘ Spec (.of κ))] {d : ℕ} (hdim : V.varietyDim κ = d)
    (Ms : Fin d → InvertibleSheaf V) (hnef : ∀ r, IsNefOver κ (Ms r))
    (k : Fin d) {A B : InvertibleSheaf V} (α : A.obj ⟶ B.obj) (hα : α ≠ 0) :
    snapperIntersection κ d (Function.update Ms k A) ≤
      snapperIntersection κ d (Function.update Ms k B) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Fin.elim0 k
  obtain ⟨d₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  obtain ⟨τ, hτ⟩ := nonzero_section_of_nonzero_hom (M := A) (N := B) α hα
  let D : InvertibleSheaf V := B.tensorProduct A.dual
  let σ : Equiv.Perm (Fin (d₀ + 1)) := Equiv.swap 0 k
  let Ms' : Fin (d₀ + 1) → InvertibleSheaf V := Ms ∘ σ
  have hMs'_nef : ∀ r, IsNefOver κ (Ms' r) := fun r ↦ hnef (σ r)
  have hpermA :
      Function.update Ms' 0 A = (Function.update Ms k A) ∘ σ := by
    ext r
    by_cases hr : r = 0
    · subst hr; simp [σ]
    · have hsr : σ r ≠ k := fun h ↦ hr (σ.injective (by simp [σ, h]))
      simp [Ms', σ, hr, hsr]
  have hpermB :
      Function.update Ms' 0 B = (Function.update Ms k B) ∘ σ := by
    ext r
    by_cases hr : r = 0
    · subst hr; simp [σ]
    · have hsr : σ r ≠ k := fun h ↦ hr (σ.injective (by simp [σ, h]))
      simp [Ms', σ, hr, hsr]
  rw [← snapperIntersection_perm κ σ (Function.update Ms k A),
    ← snapperIntersection_perm κ σ (Function.update Ms k B),
    ← hpermA, ← hpermB]
  have hmk_B : LineBundleClass.mk B = LineBundleClass.mk (A.tensorProduct D) := by
    dsimp only [D]
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, mul_left_comm, mul_inv_cancel, mul_one]
  have hswap : snapperIntersection κ (d₀ + 1) (Function.update Ms' 0 B) =
      snapperIntersection κ (d₀ + 1) (Function.update Ms' 0 (A.tensorProduct D)) := by
    simp only [snapperIntersection_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hr : r = 0
    · subst hr; simp [hmk_B]
    · simp [hr]
  have hV_krull : topologicalKrullDim V ≤ ((d₀ + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]
  rw [hswap, snapperIntersection_update_tensorProduct κ hV_krull Ms' 0 A D]
  have hD_eq : (Function.update Ms' 0 D) 0 = D := Function.update_self 0 D Ms'
  let e0 : D.obj ≅ (Function.update Ms' 0 D 0).obj :=
    eqToIso (congrArg (fun L : InvertibleSheaf V ↦ L.obj) hD_eq.symm)
  let τ' : Γ((Function.update Ms' 0 D 0).obj, ⊤) := e0.hom.app ⊤ τ
  have hτ' : τ' ≠ 0 := by
    intro h0
    apply hτ
    have hinv : e0.inv.app ⊤ τ' = τ := by
      change (e0.hom ≫ e0.inv).app ⊤ τ = τ
      rw [e0.hom_inv_id]; rfl
    rw [← hinv, h0, map_zero]
  obtain ⟨I, hI, _, hcart⟩ :=
    snapperIntersection_cons_isEffectiveCartier κ hdim (Function.update Ms' 0 D) hτ'
  have _ : IsNoetherian V := isNoetherian_of_finiteType (V ↘ Spec (.of κ))
  have _ : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have _ : ((Scheme.Modules.pushforward I.subschemeι).obj
      (𝟙_ I.subscheme.Modules)).IsCoherent :=
    Scheme.Modules.isCoherent_pushforward_of_isFinite I.subschemeι _
  have hI_dim : topologicalKrullDim (I.support : Set V) ≤ (d₀ : WithBot ℕ∞) :=
    topologicalKrullDim_support_le_of_isEffectiveCartier hI hV_krull
  have hI_supp : IsSupportedOn ((Scheme.Modules.pushforward I.subschemeι).obj
      (𝟙_ I.subscheme.Modules)) I.support :=
    isSupportedOn_pushforward_of_isClosedImmersion I.subschemeι _ I.support
      I.range_subschemeι.le
  have hD_nonneg : 0 ≤ snapperIntersection κ (d₀ + 1) (Function.update Ms' 0 D) := by
    rw [hcart]
    exact snapperSheaf_nonneg_of_isNefOver κ (d₀ + 1) hV_krull I.support hI_dim _ hI_supp
      (fun j ↦ (Function.update Ms' 0 D) j.succ)
      (fun j ↦ by simp only [Function.update_of_ne (Fin.succ_ne_zero j)]; exact hMs'_nef j.succ)
  omega

end Helpers

section SingleCoordinateIndependence

private lemma modelMeasureOfModel_update_eq_blowup {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 𝒳' 𝒳'' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳'' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [IsIntegral 𝒳'] [IsIntegral 𝒳'']
    [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} {j' : X ⟶ 𝒳'} {j'' : X ⟶ 𝒳''}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (h𝒳' : IsProperFlatModelOver K X 𝒳' j')
    (h𝒳'' : IsProperFlatModelOver K X 𝒳'' j'')
    (π : 𝒳' ⟶ 𝒳) (hπ_over : π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) (hj'π : j' ≫ π = j)
    (π' : 𝒳'' ⟶ 𝒳') (hπ'_over : π' ≫ (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳'' ↘ Spec (.of (NormedField.valuationSubring K))) (hπ'_comm : j'' ≫ π' = j')
    (hInj : Set.InjOn (reductionCenter h𝒳'') (topDimReductionSet K h𝒳'))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (hnef : ∀ r, IsVerticallyNefOver K 𝒳 (ℒs r))
    (k : Fin (X.varietyDim K))
    {L : InvertibleSheaf X} {ℒ' : InvertibleSheaf 𝒳'} (hnef' : IsVerticallyNefOver K 𝒳' ℒ')
    (e' : (InvertibleSheaf.pullback j').obj ℒ' ≅ L)
    {ℒᵢ : InvertibleSheaf 𝒳} (hnefᵢ : IsVerticallyNefOver K 𝒳 ℒᵢ)
    (eᵢ : (InvertibleSheaf.pullback j).obj ℒᵢ ≅ L)
    (αᵢ : ((InvertibleSheaf.pullback π).obj ℒᵢ).obj ⟶ ℒ'.obj)
    (hnonvan : ∀ (ξ'' : 𝒳'')
      (hξ'' : (𝒳'' ↘ Spec (.of (NormedField.valuationSubring K))) ξ'' =
        IsLocalRing.closedPoint (NormedField.valuationSubring K))
      (_htr'' : let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
        Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
          (𝒳''.residueField ξ'') = (X.varietyDim K : Cardinal)),
      ∀ {V : Scheme.{u}}
        [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
        [IsIntegral V] (ιV : V ⟶ 𝒳'') [IsClosedImmersion ιV],
        ιV (genericPoint V) = ξ'' →
        (Scheme.Modules.pullback ιV).map ((Scheme.Modules.pullback π').map αᵢ) ≠ 0) :
    modelMeasureOfModel K h𝒳 (Function.update ℒs k ℒᵢ) =
      modelMeasureOfModel K h𝒳' (Function.update
        (fun r ↦ (InvertibleSheaf.pullback π).obj (ℒs r)) k ℒ') := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  have _ : IsProper (𝒳'' ↘ Spec (.of R)) := h𝒳''.isProper_model
  let ℒs' : Fin d → InvertibleSheaf 𝒳' := fun r ↦ (InvertibleSheaf.pullback π).obj (ℒs r)
  have hnef_s' : ∀ r, IsVerticallyNefOver K 𝒳' (ℒs' r) :=
    fun r ↦ (hnef r).pullback π hπ_over
  let ℒs'' : Fin d → InvertibleSheaf 𝒳'' := fun r ↦ (InvertibleSheaf.pullback π').obj (ℒs' r)
  let ℒᵢ' := (InvertibleSheaf.pullback π).obj ℒᵢ
  let ℒᵢ'' := (InvertibleSheaf.pullback π').obj ℒᵢ'
  let ℒ''' := (InvertibleSheaf.pullback π').obj ℒ'
  have hpb_model :
      modelMeasureOfModel K h𝒳 (Function.update ℒs k ℒᵢ) =
        modelMeasureOfModel K h𝒳' (Function.update ℒs' k ℒᵢ') := by
    rw [← modelMeasureOfModel_pullback K h𝒳 h𝒳' π hπ_over hj'π (Function.update ℒs k ℒᵢ)]
    refine modelMeasureOfModel_congr_iso K h𝒳' fun r ↦ ?_
    by_cases hr : r = k
    · subst hr; simp only [Function.update_self]; exact Iso.refl _
    · simp only [Function.update_of_ne hr]; exact Iso.refl _
  rw [hpb_model,
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳' h𝒳'' π' hπ'_over hπ'_comm hInj
      (Function.update ℒs' k ℒᵢ'),
    modelMeasureOfModel_eq_separatingModelMeasure K h𝒳' h𝒳'' π' hπ'_over hπ'_comm hInj
      (Function.update ℒs' k ℒ')]
  have hsnap_le : ∀ (ξ'' : 𝒳'')
      (hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R)
      (htr'' : let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
        Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal)),
      specialFiberPtSnapper K 𝒳'' hξ'' d
          (fun r ↦ (InvertibleSheaf.pullback π').obj (Function.update ℒs' k ℒᵢ' r)) ≤
        specialFiberPtSnapper K 𝒳'' hξ'' d
          (fun r ↦ (InvertibleSheaf.pullback π').obj (Function.update ℒs' k ℒ' r)) := by
    intro ξ'' hξ'' htr''
    obtain ⟨V, _, _, ιV, _, hpropV, hfacV, hgenV, htrV⟩ :=
      exists_integral_specialFiber_component K 𝒳'' hξ''
    have hVdim : V.varietyDim κ = d := by
      let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
      exact Nat.cast_injective (htrV.trans htr'')
    rw [specialFiberPtSnapper_eq h𝒳'' hξ'' ιV hpropV hfacV hgenV le_rfl _,
      specialFiberPtSnapper_eq h𝒳'' hξ'' ιV hpropV hfacV hgenV le_rfl _]
    have hV_nef : ∀ r, IsNefOver κ ((InvertibleSheaf.pullback ιV).obj (ℒs'' r)) :=
      fun r ↦ ((hnef_s' r).pullback π' hπ'_over).isNefOver_pullback ιV hfacV
    have hnz := hnonvan ξ'' hξ'' htr'' ιV hgenV
    let αV : ((InvertibleSheaf.pullback ιV).obj ℒᵢ'').obj ⟶
        ((InvertibleSheaf.pullback ιV).obj ℒ''').obj :=
      (Scheme.Modules.pullback ιV).map ((Scheme.Modules.pullback π').map αᵢ)
    have heq1 : snapperIntersection κ d (fun r ↦ (InvertibleSheaf.pullback ιV).obj
          ((InvertibleSheaf.pullback π').obj (Function.update ℒs' k ℒᵢ' r))) =
        snapperIntersection κ d (Function.update
          (fun r ↦ (InvertibleSheaf.pullback ιV).obj (ℒs'' r)) k
          ((InvertibleSheaf.pullback ιV).obj ℒᵢ'')) := by
      refine snapperIntersection_congr_iso κ fun r ↦ ?_
      by_cases hr : r = k
      · subst hr; simp only [Function.update_self]; exact Iso.refl _
      · simp only [Function.update_of_ne hr]; exact Iso.refl _
    have heq2 : snapperIntersection κ d (fun r ↦ (InvertibleSheaf.pullback ιV).obj
          ((InvertibleSheaf.pullback π').obj (Function.update ℒs' k ℒ' r))) =
        snapperIntersection κ d (Function.update
          (fun r ↦ (InvertibleSheaf.pullback ιV).obj (ℒs'' r)) k
          ((InvertibleSheaf.pullback ιV).obj ℒ''')) := by
      refine snapperIntersection_congr_iso κ fun r ↦ ?_
      by_cases hr : r = k
      · subst hr; simp only [Function.update_self]; exact Iso.refl _
      · simp only [Function.update_of_ne hr]; exact Iso.refl _
    rw [heq1, heq2]
    exact snapperIntersection_mono_of_nonzero_hom κ hVdim _ hV_nef k αV hnz
  have hmass_eq :
      ((separatingModelMeasure K h𝒳''
          (fun r ↦ (InvertibleSheaf.pullback π').obj (Function.update ℒs' k ℒᵢ' r)) :
        Measure (X.BerkovichAnalytification K)).real Set.univ) =
      ((separatingModelMeasure K h𝒳''
          (fun r ↦ (InvertibleSheaf.pullback π').obj (Function.update ℒs' k ℒ' r)) :
        Measure (X.BerkovichAnalytification K)).real Set.univ) := by
    have htm₁ := modelMeasureOfModel_totalMass K h𝒳' (Function.update ℒs' k ℒᵢ')
      (fun r ↦ by
        by_cases hr : r = k
        · subst hr; simp only [Function.update_self]; exact hnefᵢ.pullback π hπ_over
        · simp only [Function.update_of_ne hr]; exact hnef_s' r)
    have htm₂ := modelMeasureOfModel_totalMass K h𝒳' (Function.update ℒs' k ℒ')
      (fun r ↦ by
        by_cases hr : r = k
        · subst hr; simp only [Function.update_self]; exact hnef'
        · simp only [Function.update_of_ne hr]; exact hnef_s' r)
    rw [modelMeasureOfModel_eq_separatingModelMeasure K h𝒳' h𝒳'' π' hπ'_over hπ'_comm hInj]
      at htm₁ htm₂
    rw [htm₁, htm₂]
    congr 1
    refine snapperIntersection_congr_iso K fun r ↦ ?_
    by_cases hr : r = k
    · subst hr
      simp only [Function.update_self]
      exact e' ≪≫ eᵢ.symm ≪≫ (pullbackDominationIso hj'π ℒᵢ).symm
    · simp only [Function.update_of_ne hr]; exact Iso.refl _
  have hreal_sum : ∀ (ℒs_u : Fin d → InvertibleSheaf 𝒳'')
      (_ : ∀ r, IsVerticallyNefOver K 𝒳'' (ℒs_u r)),
      ((separatingModelMeasure K h𝒳'' ℒs_u :
          Measure (X.BerkovichAnalytification K)).real Set.univ) =
        ∑ ξ'' ∈ (finite_maximal_specialFiber K 𝒳'').toFinset,
          (((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' : ℕ) : ℝ) *
            (if hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R then
              if _ : let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
                  Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal) then
                (specialFiberPtSnapper K 𝒳'' hξ'' d ℒs_u : ℝ)
              else 0
            else 0) := fun ℒs_u hnef_u ↦ by
    have hsum_apply : ∀ (S : Finset 𝒳'') (f : 𝒳'' → FiniteMeasure (X.BerkovichAnalytification K))
        (A : Set (X.BerkovichAnalytification K)),
        ((∑ i ∈ S, f i : FiniteMeasure (X.BerkovichAnalytification K)) :
            Measure (X.BerkovichAnalytification K)) A =
          ∑ i ∈ S, (f i : Measure (X.BerkovichAnalytification K)) A := by
      classical
      intro S f A
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        have hadd : (((f a + ∑ i ∈ s, f i : FiniteMeasure (X.BerkovichAnalytification K))) :
            Measure (X.BerkovichAnalytification K)) =
            (f a : Measure (X.BerkovichAnalytification K)) +
              ((∑ i ∈ s, f i : FiniteMeasure (X.BerkovichAnalytification K)) :
                Measure (X.BerkovichAnalytification K)) := rfl
        rw [hadd, add_apply, ih]
    change (((∑ ξ'' ∈ (finite_maximal_specialFiber K 𝒳'').toFinset,
        separatingPtTerm K h𝒳'' ℒs_u ξ'' :
        FiniteMeasure (X.BerkovichAnalytification K)) :
        Measure (X.BerkovichAnalytification K)).real Set.univ) = _
    rw [measureReal_def, hsum_apply, ENNReal.toReal_sum (fun ξ'' _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun ξ'' _ ↦ ?_
    change ((if hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R then
        if htr'' : (let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
            Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal)) then
          natDirac ((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' *
              (specialFiberPtSnapper K 𝒳'' hξ'' d ℒs_u).toNat)
            (exists_shilovPoint_of_trdeg_eq h𝒳'' hξ'' htr'').choose
        else 0 else 0 : FiniteMeasure (X.BerkovichAnalytification K)) :
      Measure (X.BerkovichAnalytification K)).real Set.univ = _
    split_ifs with hξ'' htr''
    · rw [measureReal_def, coe_natDirac, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ENNReal.toReal_natCast,
        Nat.cast_mul]
      have hnn := specialFiberPtSnapper_nonneg_of_isVerticallyNefOver h𝒳'' hξ'' le_rfl
        ℒs_u hnef_u
      have htoNat : ((specialFiberPtSnapper K 𝒳'' hξ'' d ℒs_u).toNat : ℝ) =
          (specialFiberPtSnapper K 𝒳'' hξ'' d ℒs_u : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [htoNat]
    · simp [mul_zero]
    · simp [mul_zero]
  have hsum_eq :
      (∑ ξ'' ∈ (finite_maximal_specialFiber K 𝒳'').toFinset,
        (((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' : ℕ) : ℝ) *
          (if hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R then
            if _ : let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
                Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal) then
              (specialFiberPtSnapper K 𝒳'' hξ'' d
                (fun r ↦ (InvertibleSheaf.pullback π').obj
                  (Function.update ℒs' k ℒ' r)) : ℝ) -
                (specialFiberPtSnapper K 𝒳'' hξ'' d
                  (fun r ↦ (InvertibleSheaf.pullback π').obj
                    (Function.update ℒs' k ℒᵢ' r)) : ℝ)
            else 0
          else 0)) = 0 := by
    have hdiff0 :
        ((separatingModelMeasure K h𝒳''
            (fun r ↦ (InvertibleSheaf.pullback π').obj
              (Function.update ℒs' k ℒ' r)) :
          Measure (X.BerkovichAnalytification K)).real Set.univ) -
        ((separatingModelMeasure K h𝒳''
            (fun r ↦ (InvertibleSheaf.pullback π').obj
              (Function.update ℒs' k ℒᵢ' r)) :
          Measure (X.BerkovichAnalytification K)).real Set.univ) = 0 :=
      sub_eq_zero.mpr hmass_eq.symm
    rw [hreal_sum _ (fun r ↦ by
          by_cases hr : r = k
          · subst hr; simp only [Function.update_self]; exact hnef'.pullback π' hπ'_over
          · simp only [Function.update_of_ne hr]; exact (hnef_s' r).pullback π' hπ'_over),
        hreal_sum _ (fun r ↦ by
          by_cases hr : r = k
          · subst hr; simp only [Function.update_self]
            exact (hnefᵢ.pullback π hπ_over).pullback π' hπ'_over
          · simp only [Function.update_of_ne hr]
            exact (hnef_s' r).pullback π' hπ'_over),
        ← Finset.sum_sub_distrib] at hdiff0
    refine Eq.trans (Finset.sum_congr rfl fun ξ'' _ ↦ ?_) hdiff0
    split_ifs <;> first | exact mul_sub _ _ _ | simp
  change (∑ ξ'' ∈ (finite_maximal_specialFiber K 𝒳'').toFinset,
      separatingPtTerm K h𝒳'' _ ξ'') =
    ∑ ξ'' ∈ (finite_maximal_specialFiber K 𝒳'').toFinset,
      separatingPtTerm K h𝒳'' _ ξ''
  refine Finset.sum_congr rfl fun ξ'' hξ''_mem ↦ ?_
  change (if hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R then
      if htr'' : (let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
          Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal)) then
        natDirac ((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' *
            (specialFiberPtSnapper K 𝒳'' hξ'' d _).toNat)
          (exists_shilovPoint_of_trdeg_eq h𝒳'' hξ'' htr'').choose
      else 0 else 0) =
    if hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R then
      if htr'' : (let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
          Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal)) then
        natDirac ((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' *
            (specialFiberPtSnapper K 𝒳'' hξ'' d _).toNat)
          (exists_shilovPoint_of_trdeg_eq h𝒳'' hξ'' htr'').choose
      else 0 else 0
  split_ifs with hξ'' htr''
  · have hterm_0 :
        (((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' : ℕ) : ℝ) *
          ((specialFiberPtSnapper K 𝒳'' hξ'' d
              (fun r ↦ (InvertibleSheaf.pullback π').obj
                (Function.update ℒs' k ℒ' r)) : ℝ) -
            (specialFiberPtSnapper K 𝒳'' hξ'' d
              (fun r ↦ (InvertibleSheaf.pullback π').obj
                (Function.update ℒs' k ℒᵢ' r)) : ℝ)) = 0 := by
      have hnonneg : ∀ η ∈ (finite_maximal_specialFiber K 𝒳'').toFinset,
          0 ≤ (((𝒳'' ↘ Spec (.of R)).fiberMultiplicity η : ℕ) : ℝ) *
            (if hη : (𝒳'' ↘ Spec (.of R)) η = IsLocalRing.closedPoint R then
              if htr : let _ := (specialFiberResidueFieldHom K 𝒳'' hη).toAlgebra
                  Algebra.trdeg κ (𝒳''.residueField η) = (d : Cardinal) then
                (specialFiberPtSnapper K 𝒳'' hη d
                    (fun r ↦ (InvertibleSheaf.pullback π').obj
                      (Function.update ℒs' k ℒ' r)) : ℝ) -
                  (specialFiberPtSnapper K 𝒳'' hη d
                    (fun r ↦ (InvertibleSheaf.pullback π').obj
                      (Function.update ℒs' k ℒᵢ' r)) : ℝ)
              else 0
            else 0) := fun η _ ↦ by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        split_ifs with hη htr
        · exact sub_nonneg.mpr (Int.cast_le.mpr (hsnap_le η hη htr))
        · exact le_rfl
        · exact le_rfl
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq ξ'' hξ''_mem
      rwa [dite_eq_left hξ'', dite_eq_left htr''] at h0
    have hmax'' := ((finite_maximal_specialFiber K 𝒳'').mem_toFinset.mp hξ''_mem).2
    have hmult_pos : (0 : ℝ) < ((𝒳'' ↘ Spec (.of R)).fiberMultiplicity ξ'' : ℝ) :=
      Nat.cast_pos.mpr (fiberMultiplicity_pos_of_maximal h𝒳'' hξ'' hmax'')
    have hdiff0 :
        (specialFiberPtSnapper K 𝒳'' hξ'' d
            (fun r ↦ (InvertibleSheaf.pullback π').obj
              (Function.update ℒs' k ℒ' r)) : ℝ) -
          (specialFiberPtSnapper K 𝒳'' hξ'' d
            (fun r ↦ (InvertibleSheaf.pullback π').obj
              (Function.update ℒs' k ℒᵢ' r)) : ℝ) = 0 :=
      (mul_eq_zero.mp hterm_0).resolve_left hmult_pos.ne'
    have hsnap_eq :
        specialFiberPtSnapper K 𝒳'' hξ'' d
            (fun r ↦ (InvertibleSheaf.pullback π').obj
              (Function.update ℒs' k ℒᵢ' r)) =
          specialFiberPtSnapper K 𝒳'' hξ'' d
            (fun r ↦ (InvertibleSheaf.pullback π').obj
              (Function.update ℒs' k ℒ' r)) :=
      Int.cast_injective (sub_eq_zero.mp hdiff0).symm
    rw [hsnap_eq]
  · rfl
  · rfl

private lemma pullback_comp_map_ne_zero {V 𝒳' 𝒳'' : Scheme.{u}} [IsIntegral V]
    (ιV : V ⟶ 𝒳'') (π' : 𝒳'' ⟶ 𝒳')
    {ℒᵢ' ℒ' : InvertibleSheaf 𝒳'} (αᵢ : ℒᵢ'.obj ⟶ ℒ'.obj)
    {𝒱 : 𝒳'.Opens} (sᵢ' : Γ(ℒᵢ'.obj, 𝒱)) (σ : Γ(ℒ'.obj, 𝒱))
    (aᵢ : Γ(𝒳', 𝒱)) (hαs : αᵢ.app 𝒱 sᵢ' = aᵢ • σ)
    (hσ_nv : 𝒱 ≤ ℒ'.obj.nonvanishingLocus σ)
    (hmem : (ιV ≫ π') (genericPoint V) ∈ 𝒳'.basicOpen aᵢ) :
    (Scheme.Modules.pullback ιV).map ((Scheme.Modules.pullback π').map αᵢ) ≠ 0 := by
  intro h0
  let f : V ⟶ 𝒳' := ιV ≫ π'
  have hfσ_nv : f ⁻¹ᵁ 𝒱 ≤ ((InvertibleSheaf.pullback f).obj ℒ').obj.nonvanishingLocus
      (f.pullbackSections ℒ'.obj 𝒱 σ) := fun z hz ↦
    mem_nonvanishingLocus_pullbackSections f ℒ' σ (hσ_nv hz)
  have hf0 : (Scheme.Modules.pullback f).map αᵢ = 0 := by
    have hcomp := (Scheme.Modules.pullbackComp ιV π').hom.naturality αᵢ
    have hcomp0 : (Scheme.Modules.pullbackComp ιV π').hom.app ℒᵢ'.obj ≫
        (Scheme.Modules.pullback f).map αᵢ = 0 := by
      rw [← hcomp, show (Scheme.Modules.pullback π' ⋙ Scheme.Modules.pullback ιV).map αᵢ =
        (Scheme.Modules.pullback ιV).map ((Scheme.Modules.pullback π').map αᵢ) from rfl,
        h0, CategoryTheory.Limits.zero_comp]
    exact (cancel_epi ((Scheme.Modules.pullbackComp ιV π').hom.app ℒᵢ'.obj)).mp
      (hcomp0.trans (CategoryTheory.Limits.comp_zero).symm)
  have hfeq := congrArg (fun m ↦ m.app (f ⁻¹ᵁ 𝒱) (f.pullbackSections _ 𝒱 sᵢ')) hf0
  rw [Scheme.Hom.pullbackSections_naturality f ℒᵢ'.obj 𝒱 αᵢ sᵢ', hαs, map_smulₛₗ] at hfeq
  have hfa0 : f.app 𝒱 aᵢ = 0 :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus hfσ_nv
      (hfeq.trans (zero_smul _ (f.pullbackSections ℒ'.obj 𝒱 σ)).symm)
  have hgen_in : genericPoint V ∈ V.basicOpen (f.app 𝒱 aᵢ) := by
    rw [← Scheme.preimage_basicOpen f aᵢ]
    exact hmem
  rw [hfa0, Scheme.basicOpen_zero] at hgen_in
  exact hgen_in

/-- Replacing coordinate `k` of a vertically nef tuple `ℒs` by another vertically nef sheaf
inducing the same continuous metric on `X` leaves `modelMeasureOfModel` unchanged. -/
theorem modelMeasureOfModel_update_eq_of_same_metric {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (hnef : ∀ r, IsVerticallyNefOver K 𝒳 (ℒs r))
    (k : Fin (X.varietyDim K))
    {L : InvertibleSheaf X} {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳}
    (hnef₁ : IsVerticallyNefOver K 𝒳 ℒ₁) (hnef₂ : IsVerticallyNefOver K 𝒳 ℒ₂)
    (e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L)
    (e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L)
    {m : ContinuousMetric K L}
    (hind₁ : IsInducedByModel h𝒳 ℒ₁ e₁ m) (hind₂ : IsInducedByModel h𝒳 ℒ₂ e₂ m) :
    modelMeasureOfModel K h𝒳 (Function.update ℒs k ℒ₁) =
      modelMeasureOfModel K h𝒳 (Function.update ℒs k ℒ₂) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  obtain ⟨ϖ, hϖ_pos, -, -, _⟩ := exists_uniformizer_isLocalization_away K
  have hϖ_ne : (ϖ : K) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hϖ_pos; exact lt_irrefl 0 hϖ_pos
  let ψ : (Scheme.Modules.pullback j).obj ℒ₂.obj ⟶
      (Scheme.Modules.pullback j).obj ℒ₁.obj :=
    (e₂ ≪≫ e₁.symm).hom.hom
  obtain ⟨N, φ, hφ⟩ := exists_pow_extend_hom (ϖ := ϖ) h𝒳 ℒ₁ ℒ₂ ψ
  let I := blowupIdeal K ϖ φ N
  let 𝒳' := I.blowup
  let π := I.blowupToBase
  let _ : 𝒳'.Over (Spec (.of R)) := ⟨π ≫ (𝒳 ↘ Spec (.of R))⟩
  have hπ_over : π ≫ (𝒳 ↘ Spec (.of R)) = (𝒳' ↘ Spec (.of R)) := rfl
  obtain ⟨j', hj'π, h𝒳'⟩ := blowup_properFlatModel h𝒳 ϖ φ N
  have _ : IsIntegral 𝒳' := isIntegral_of_isProperFlatModelOver K h𝒳'
  let ℒ' := blowupLineBundle ϖ φ N
  have hnef' : IsVerticallyNefOver K 𝒳' ℒ' :=
    blowup_isVerticallyNefOver ϖ φ N hπ_over hnef₁ hnef₂
  let e' := blowupGenericFiberIso h𝒳 hϖ_ne e₁ φ N hj'π
  obtain ⟨α₁, α₂, hα₁, hα₂⟩ := exists_blowup_lifts ϖ φ N
  obtain ⟨𝒳'', _, _, j'', h𝒳'', π', _, hπ'_over, hπ'_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳' (topDimReductionSet K h𝒳')
      (finite_topDim_reduction_points h𝒳').1 (finite_topDim_reduction_points h𝒳').2
  let hmeasure_eq_L' : ∀ {ℒᵢ : InvertibleSheaf 𝒳},
      IsVerticallyNefOver K 𝒳 ℒᵢ →
      ∀ (eᵢ : (InvertibleSheaf.pullback j).obj ℒᵢ ≅ L)
        (αᵢ : ((InvertibleSheaf.pullback π).obj ℒᵢ).obj ⟶ ℒ'.obj),
        (∀ (ξ'' : 𝒳'')
          (hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R)
          (htr'' : let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
            Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal)),
          ∀ {V : Scheme.{u}} [V.Over (Spec (.of κ))] [IsIntegral V] (ιV : V ⟶ 𝒳'')
            [IsClosedImmersion ιV], ιV (genericPoint V) = ξ'' →
            (Scheme.Modules.pullback ιV).map
              ((Scheme.Modules.pullback π').map αᵢ) ≠ 0) →
        modelMeasureOfModel K h𝒳 (Function.update ℒs k ℒᵢ) =
          modelMeasureOfModel K h𝒳' (Function.update
            (fun r ↦ (InvertibleSheaf.pullback π).obj (ℒs r)) k ℒ') :=
    fun hnefᵢ eᵢ αᵢ hnonvan ↦
      modelMeasureOfModel_update_eq_blowup h𝒳 h𝒳' h𝒳'' π hπ_over hj'π π' hπ'_over hπ'_comm
        hInj ℒs hnef k hnef' e' hnefᵢ eᵢ αᵢ hnonvan
  have hnonvan_both :
      ∀ (ξ'' : 𝒳'')
        (hξ'' : (𝒳'' ↘ Spec (.of R)) ξ'' = IsLocalRing.closedPoint R)
        (htr'' : let _ := (specialFiberResidueFieldHom K 𝒳'' hξ'').toAlgebra
          Algebra.trdeg κ (𝒳''.residueField ξ'') = (d : Cardinal)),
        ∀ {V : Scheme.{u}} [V.Over (Spec (.of κ))] [IsIntegral V] (ιV : V ⟶ 𝒳'')
          [IsClosedImmersion ιV], ιV (genericPoint V) = ξ'' →
          (Scheme.Modules.pullback ιV).map ((Scheme.Modules.pullback π').map α₁) ≠ 0 ∧
            (Scheme.Modules.pullback ιV).map ((Scheme.Modules.pullback π').map α₂) ≠ 0 := by
    intro ξ'' hξ'' htr'' V _ _ ιV _ hgenV
    let p := (exists_shilovPoint_of_trdeg_eq h𝒳'' hξ'' htr'').choose
    have hp_spec := (exists_shilovPoint_of_trdeg_eq h𝒳'' hξ'' htr'').choose_spec
    have hp_red' : reductionCenter h𝒳' p = π' ξ'' := by
      have h := reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳') (h𝒳' := h𝒳'')
        π' hπ'_over hπ'_comm p
      rw [hp_spec.2] at h; exact h.symm
    obtain ⟨𝒰, s₁, s₂, g, 𝒱, _, h𝒱𝒰, h, _, hred𝒱, hs₁, hs₂, hg, hh, hE𝒱⟩ :=
      blowup_local_chart ϖ φ N (reductionCenter h𝒳' p) ⊤ trivial
    have hred𝒰 : reductionCenter h𝒳 p ∈ 𝒰.1 := by
      have hπ_red : reductionCenter h𝒳 p = π (reductionCenter h𝒳' p) :=
        (reductionCenter_comp_of_modelHom_self (h𝒳 := h𝒳) (h𝒳' := h𝒳')
          π hπ_over hj'π p).symm
      rw [hπ_red]; exact h𝒱𝒰 hred𝒱
    obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hba⟩ :=
      blowup_local_magic ϖ φ N h𝒱𝒰 hs₁ hs₂ hg hh hE𝒱
    let t₁ : Γ(L.obj, j ⁻¹ᵁ 𝒰) :=
      e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₁.obj 𝒰 s₁)
    let t₂ : Γ(L.obj, j ⁻¹ᵁ 𝒰) :=
      e₂.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)
    have hp𝒰 : p.point ∈ j ⁻¹ᵁ 𝒰.1 := mem_of_reductionCenter_mem h𝒳 hred𝒰
    have hm₁_t₁ : m.norm (j ⁻¹ᵁ 𝒰) t₁ p = 1 :=
      (isInducedByModel_iff ..).mp hind₁ p 𝒰.1 s₁ (hs₁ hred𝒰)
    have hm₂_t₂ : m.norm (j ⁻¹ᵁ 𝒰) t₂ p = 1 :=
      (isInducedByModel_iff ..).mp hind₂ p 𝒰.1 s₂ (hs₂ hred𝒰)
    have hsec_eq : j.app 𝒰 g • t₁ =
        X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
          (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) • t₂ := by
      have hLHS : ((Scheme.Modules.pullback j).map φ).app (j ⁻¹ᵁ 𝒰)
          (j.pullbackSections ℒ₂.obj 𝒰 s₂) =
          j.app 𝒰 g • j.pullbackSections ℒ₁.obj 𝒰 s₁ := by
        rw [Scheme.Hom.pullbackSections_naturality, hg, map_smulₛₗ]
      have hRHS : ((Scheme.Modules.pullback j).map φ).app (j ⁻¹ᵁ 𝒰)
          (j.pullbackSections ℒ₂.obj 𝒰 s₂) =
          X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
            (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
            (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) := by
        have happ := congrArg (fun m ↦ m.app (j ⁻¹ᵁ 𝒰) (j.pullbackSections ℒ₂.obj 𝒰 s₂)) hφ
        rw [happ]
        change (scalarEndo (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) _).app (j ⁻¹ᵁ 𝒰)
          (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) = _
        rw [scalarEndo_app]
      have heq := congrArg (e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)) (hLHS.symm.trans hRHS)
      have hcancel : e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) = t₂ := by
        change (e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) ≫ e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)) t₂ = t₂
        rw [← Scheme.Modules.Hom.comp_app]
        have hid : e₁.inv.hom ≫ e₁.hom.hom = 𝟙 L.obj := congrArg (fun m ↦ m.hom) e₁.inv_hom_id
        rw [hid, Scheme.Modules.Hom.id_app]; rfl
      let w₁ : Γ(((InvertibleSheaf.pullback j).obj ℒ₁).obj, j ⁻¹ᵁ 𝒰) :=
        j.pullbackSections ℒ₁.obj 𝒰 s₁
      have hsm₁ : e₁.hom.hom.app (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g • w₁) = j.app 𝒰 g • t₁ :=
        Scheme.Modules.Hom.app_smul e₁.hom.hom (j.app 𝒰 g) w₁
      have hsm₂ : e₁.hom.hom.app (j ⁻¹ᵁ 𝒰)
          (X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
            (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) •
            e₁.inv.hom.app (j ⁻¹ᵁ 𝒰) t₂) =
          X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ 𝒰.1 ≤ ⊤)).op
            (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) • t₂ := by
        rw [Scheme.Modules.Hom.app_smul, hcancel]
      exact hsm₁.symm.trans (heq.trans hsm₂)
    have hnorm_g : X.evalNorm K (j ⁻¹ᵁ 𝒰) (j.app 𝒰 g) p = ‖(ϖ : K)‖ ^ N := by
      have hn := congrArg (fun s ↦ m.norm (j ⁻¹ᵁ 𝒰) s p) hsec_eq
      rw [m.norm_smul, m.norm_smul, hm₁_t₁, hm₂_t₂, mul_one, mul_one, map_pow,
        j_appTop_modelUniformizer h𝒳 ϖ, ← map_pow, ← map_pow,
        evalNorm_baseScalar ((ϖ : K) ^ N) (j ⁻¹ᵁ 𝒰) hp𝒰, norm_pow] at hn
      exact hn
    have hp𝒱 : p.point ∈ j' ⁻¹ᵁ 𝒱.1 := mem_of_reductionCenter_mem h𝒳' hred𝒱
    have hle_j : j' ⁻¹ᵁ 𝒱.1 ≤ j ⁻¹ᵁ 𝒰.1 := by
      rw [← hj'π, Scheme.Hom.comp_preimage]
      exact Scheme.Hom.preimage_mono j' h𝒱𝒰
    have ha₁_le : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₁) p ≤ 1 :=
      evalNorm_pullback_le_one_of_reductionCenter_mem h𝒳' p a₁ hred𝒱
    have ha₂_le : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₂) p ≤ 1 :=
      evalNorm_pullback_le_one_of_reductionCenter_mem h𝒳' p a₂ hred𝒱
    have hb₁_le : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 b₁) p ≤ 1 :=
      evalNorm_pullback_le_one_of_reductionCenter_mem h𝒳' p b₁ hred𝒱
    have hb₂_le : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 b₂) p ≤ 1 :=
      evalNorm_pullback_le_one_of_reductionCenter_mem h𝒳' p b₂ hred𝒱
    have hha₁ : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 h) p *
        X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₁) p = ‖(ϖ : K)‖ ^ N := by
      rw [← X.evalNorm_mul, ← map_mul, mul_comm h a₁, ha₁]
      have hres : j'.app 𝒱 (𝒳'.presheaf.map (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op
          (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))) =
          X.presheaf.map (homOfLE (le_top : j' ⁻¹ᵁ 𝒱.1 ≤ ⊤)).op
            (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) := by
        have hnat := ConcreteCategory.congr_hom (j'.naturality (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op)
          (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))
        change j'.app 𝒱.1 (𝒳'.presheaf.map (homOfLE (le_top : 𝒱.1 ≤ ⊤)).op
            (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))) =
          X.presheaf.map (homOfLE (le_top : j' ⁻¹ᵁ 𝒱.1 ≤ ⊤)).op
            (j'.appTop (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))) at hnat
        have htop : j'.appTop (π.appTop ((gmUniformizer K 𝒳 ϖ) ^ N)) =
            j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N) := by
          rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hj'π]
        rw [hnat, htop]
      rw [hres, map_pow, j_appTop_modelUniformizer h𝒳 ϖ, ← map_pow, ← map_pow,
        evalNorm_baseScalar ((ϖ : K) ^ N) (j' ⁻¹ᵁ 𝒱) hp𝒱, norm_pow]
    have hha₂ : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 h) p *
        X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₂) p = ‖(ϖ : K)‖ ^ N := by
      rw [← X.evalNorm_mul, ← map_mul, mul_comm h a₂, ha₂]
      have hcomm : j'.app 𝒱 (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) =
          X.presheaf.map (homOfLE hle_j).op (j.app 𝒰.1 g) := by
        have h1 := ConcreteCategory.congr_hom
          (j'.naturality (homOfLE h𝒱𝒰).op) (π.app 𝒰.1 g)
        simp only [ConcreteCategory.comp_apply] at h1
        have h2 : j'.app (π ⁻¹ᵁ 𝒰.1) (π.app 𝒰.1 g) =
            X.presheaf.map (eqToHom (by rw [← Scheme.Hom.comp_preimage, hj'π]) :
              j' ⁻¹ᵁ (π ⁻¹ᵁ 𝒰.1) ⟶ j ⁻¹ᵁ 𝒰.1).op (j.app 𝒰.1 g) := by
          have hc := ConcreteCategory.congr_hom (Scheme.Hom.congr_app hj'π 𝒰.1) g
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
      rw [hcomm, X.evalNorm_res hle_j _ hp𝒱, hnorm_g]
    have hh_ne : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 h) p ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hha₁
      exact (pow_pos hϖ_pos N).ne' hha₁.symm
    have ha₁₂_eq : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₁) p =
        X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₂) p :=
      mul_left_cancel₀ hh_ne (hha₁.trans hha₂.symm)
    have h1_le : (1 : ℝ) ≤ max (X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₁) p)
        (X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₂) p) := by
      have h1 : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (1 : Γ(X, j' ⁻¹ᵁ 𝒱)) p = 1 :=
        X.evalNorm_one hp𝒱
      have h1map : j'.app 𝒱.1 (1 : Γ(𝒳', 𝒱.1)) = (1 : Γ(X, j' ⁻¹ᵁ 𝒱.1)) :=
        map_one (j'.app 𝒱.1).hom
      rw [← h1map, ← hba, map_add, map_mul, map_mul] at h1
      have htri := (X.evalNorm_add_le_max (j' ⁻¹ᵁ 𝒱)
          (j'.app 𝒱 b₁ * j'.app 𝒱 a₁) (j'.app 𝒱 b₂ * j'.app 𝒱 a₂) p).trans (max_le
        (((X.evalNorm_mul (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 b₁) (j'.app 𝒱 a₁) p).le.trans
          (mul_le_of_le_one_left (X.evalNorm_nonneg (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₁) p) hb₁_le)).trans
          (le_max_left _ _))
        (((X.evalNorm_mul (j' ⁻¹ᵁ 𝒱) (j' ⁻¹ᵁ 𝒱 |> fun _ ↦ j'.app 𝒱 b₂) (j'.app 𝒱 a₂) p).le.trans
          (mul_le_of_le_one_left (X.evalNorm_nonneg (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₂) p) hb₂_le)).trans
          (le_max_right _ _)))
      rwa [h1] at htri
    rw [ha₁₂_eq, max_self] at h1_le
    have ha₂_eq1 : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₂) p = 1 :=
      le_antisymm ha₂_le h1_le
    have ha₁_eq1 : X.evalNorm K (j' ⁻¹ᵁ 𝒱) (j'.app 𝒱 a₁) p = 1 :=
      ha₁₂_eq.trans ha₂_eq1
    have hmem_a₁ : (ιV ≫ π') (genericPoint V) ∈ 𝒳'.basicOpen a₁ := by
      change π' (ιV (genericPoint V)) ∈ 𝒳'.basicOpen a₁
      rw [hgenV, ← hp_red']
      exact mem_basicOpen_reductionCenter_of_evalNorm_eq_one h𝒳' p a₁ hred𝒱 ha₁_eq1
    have hmem_a₂ : (ιV ≫ π') (genericPoint V) ∈ 𝒳'.basicOpen a₂ := by
      change π' (ιV (genericPoint V)) ∈ 𝒳'.basicOpen a₂
      rw [hgenV, ← hp_red']
      exact mem_basicOpen_reductionCenter_of_evalNorm_eq_one h𝒳' p a₂ hred𝒱 ha₂_eq1
    let E := I.comap π
    have hE : E.IsEffectiveCartier := I.isEffectiveCartier_comap_blowupToBase
    let ι_E := blowupLineBundleIncl π ℒ₁ hE
    have hι_E_inj := blowupLineBundleIncl_injective ϖ φ N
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
    have hα₂_s₂ : α₂.app 𝒱.1 s₂' = a₂ • σ := hι_E_inj 𝒱.1 (by
      have happ := congrArg (fun m ↦ m.app 𝒱.1 s₂') hα₂
      change ι_E.app 𝒱.1 (α₂.app 𝒱.1 s₂') = ((Scheme.Modules.pullback π).map φ).app 𝒱.1 s₂'
        at happ
      have hRHS : ι_E.app 𝒱.1 (a₂ • σ) = (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) • s₁' := by
        rw [Scheme.Modules.Hom.app_smul]
        dsimp only [ι_E, σ]
        rw [blowupLineBundleIncl_tensor, effectiveCartierIncl_app_section, smul_smul, ha₂]
      have hnat : ((Scheme.Modules.pullback π).map φ).app 𝒱.1 s₂' =
          (π.appLE 𝒰.1 𝒱.1 h𝒱𝒰 g) • s₁' :=
        (Scheme.Hom.pullbackSectionsLE_naturality π ℒ₂.obj 𝒰.1 𝒱.1 h𝒱𝒰 φ s₂).trans (by
          rw [hg, map_smulₛₗ]; rfl)
      exact (happ.trans hnat).trans hRHS.symm)
    exact ⟨pullback_comp_map_ne_zero ιV π' α₁ s₁' σ a₁ hα₁_s₁ hσ_nv hmem_a₁,
      pullback_comp_map_ne_zero ιV π' α₂ s₂' σ a₂ hα₂_s₂ hσ_nv hmem_a₂⟩
  exact (hmeasure_eq_L' hnef₁ e₁ α₁ fun ξ'' hξ'' htr'' V _ _ ιV _ hgenV ↦
      (hnonvan_both ξ'' hξ'' htr'' ιV hgenV).1).trans
    (hmeasure_eq_L' hnef₂ e₂ α₂ fun ξ'' hξ'' htr'' V _ _ ιV _ hgenV ↦
      (hnonvan_both ξ'' hξ'' htr'' ιV hgenV).2).symm

end SingleCoordinateIndependence

section AlgebraicModelMeasure

/-- Model independence: `modelMeasureOfModel` depends only on the induced tuple of continuous
metrics `ms`, not on the choice of integral proper flat model `(𝒳, j)` or vertically nef model
line bundles `ℒs`. -/
theorem modelMeasureOfModel_eq_of_isInducedByModel {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K]
    {X 𝒳₁ 𝒳₂ : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳₁] [IsIntegral 𝒳₂] [X.IsProperVarietyOver K]
    {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂}
    (h𝒳₁ : IsProperFlatModelOver K X 𝒳₁ j₁) (h𝒳₂ : IsProperFlatModelOver K X 𝒳₂ j₂)
    {Ls : Fin (X.varietyDim K) → InvertibleSheaf X}
    {ms : ∀ i, ContinuousMetric K (Ls i)}
    (ℒs₁ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₁)
    (ℒs₂ : Fin (X.varietyDim K) → InvertibleSheaf 𝒳₂)
    (es₁ : ∀ i, (InvertibleSheaf.pullback j₁).obj (ℒs₁ i) ≅ Ls i)
    (es₂ : ∀ i, (InvertibleSheaf.pullback j₂).obj (ℒs₂ i) ≅ Ls i)
    (hnef₁ : ∀ i, IsVerticallyNefOver K 𝒳₁ (ℒs₁ i))
    (hnef₂ : ∀ i, IsVerticallyNefOver K 𝒳₂ (ℒs₂ i))
    (hind₁ : ∀ i, IsInducedByModel h𝒳₁ (ℒs₁ i) (es₁ i) (ms i))
    (hind₂ : ∀ i, IsInducedByModel h𝒳₂ (ℒs₂ i) (es₂ i) (ms i)) :
    modelMeasureOfModel K h𝒳₁ ℒs₁ = modelMeasureOfModel K h𝒳₂ ℒs₂ := by
  classical
  obtain ⟨𝒳, _, _, j, h𝒳, π₂, π₁, _, _, hπ₂_over, hπ₁_over, hπ₂_comm, hπ₁_comm⟩ :=
    exists_dominating_integral_model_of_models K (𝟙 X) h𝒳₁ h𝒳₂
  have hj₁ : j ≫ π₁ = j₁ := by simpa [Category.id_comp] using hπ₁_comm
  let ℒs₁' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳 :=
    fun i ↦ (InvertibleSheaf.pullback π₁).obj (ℒs₁ i)
  let ℒs₂' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳 :=
    fun i ↦ (InvertibleSheaf.pullback π₂).obj (ℒs₂ i)
  have hpb₁ := modelMeasureOfModel_pullback K h𝒳₁ h𝒳 π₁ hπ₁_over hj₁ ℒs₁
  have hpb₂ := modelMeasureOfModel_pullback K h𝒳₂ h𝒳 π₂ hπ₂_over hπ₂_comm ℒs₂
  have hnefs₁' : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs₁' i) :=
    fun i ↦ (hnef₁ i).pullback π₁ hπ₁_over
  have hnefs₂' : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs₂' i) :=
    fun i ↦ (hnef₂ i).pullback π₂ hπ₂_over
  have hind₁' : ∀ i, ∃ e, IsInducedByModel h𝒳 (ℒs₁' i) e (ms i) := fun i ↦
    (hind₁ i).pullback_self h𝒳₁ h𝒳 π₁ hπ₁_over hj₁
  have hind₂' : ∀ i, ∃ e, IsInducedByModel h𝒳 (ℒs₂' i) e (ms i) := fun i ↦
    (hind₂ i).pullback_self h𝒳₂ h𝒳 π₂ hπ₂_over hπ₂_comm
  choose es₁' hes₁' using hind₁'
  choose es₂' hes₂' using hind₂'
  have hstep : ∀ k : ℕ, k ≤ X.varietyDim K →
      modelMeasureOfModel K h𝒳 (fun i ↦ if i.1 < k then ℒs₂' i else ℒs₁' i) =
        modelMeasureOfModel K h𝒳 ℒs₁' := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < X.varietyDim K := Nat.lt_of_succ_le hk
      let idx : Fin (X.varietyDim K) := ⟨k, hk_lt⟩
      let cur : Fin (X.varietyDim K) → InvertibleSheaf 𝒳 :=
        fun i ↦ if i.1 < k then ℒs₂' i else ℒs₁' i
      have hcur_nef : ∀ r, IsVerticallyNefOver K 𝒳 (cur r) := fun r ↦ by
        dsimp only [cur]; split_ifs
        · exact hnefs₂' r
        · exact hnefs₁' r
      have heq_next : (fun i : Fin (X.varietyDim K) ↦ if i.1 < k + 1 then ℒs₂' i else ℒs₁' i) =
          Function.update cur idx (ℒs₂' idx) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [cur, hi, hlt]
      have heq_cur : cur = Function.update cur idx (ℒs₁' idx) := by
        ext i
        by_cases hi : i = idx
        · subst hi; simp [cur, idx]
        · simp [cur, hi]
      rw [heq_next,
        modelMeasureOfModel_update_eq_of_same_metric h𝒳 cur hcur_nef idx
          (hnefs₂' idx) (hnefs₁' idx) (es₂' idx) (es₁' idx) (hes₂' idx) (hes₁' idx),
        ← heq_cur, ih (Nat.le_of_succ_le hk)]
  have hfinal := hstep (X.varietyDim K) le_rfl
  have hall : (fun i : Fin (X.varietyDim K) ↦ if i.1 < X.varietyDim K then ℒs₂' i else ℒs₁' i) =
      ℒs₂' := by
    ext i; simp [i.isLt]
  rw [hall] at hfinal
  exact hpb₁.symm.trans (hfinal.symm.trans hpb₂)

section AlgModelDef

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Canonical Chambert–Loir measure attached to a `d`-tuple of algebraic semipositive model metrics
`ms : ∀ i, ContinuousMetric K (Ls i)` on an integral proper `K`-variety `X`. -/
noncomputable def algModelMeasure {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    FiniteMeasure (X.BerkovichAnalytification K) :=
  let h := exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  let _ : h.choose.Over (Spec (.of (NormedField.valuationSubring K))) := h.choose_spec.choose
  let _ : IsIntegral h.choose := h.choose_spec.choose_spec.choose
  let h𝒳 := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let ℒs := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  modelMeasureOfModel K h𝒳 ℒs

/-- Characterization of `algModelMeasure`: it equals `modelMeasureOfModel K h𝒳 ℒs` for any choice of
integral proper flat model `(𝒳, j)` and vertically nef model bundles `ℒs` inducing `ms`. -/
theorem algModelMeasure_eq_modelMeasureOfModel {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {Ls : Fin (X.varietyDim K) → InvertibleSheaf X}
    {ms : ∀ i, ContinuousMetric K (Ls i)}
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i))
    (hind : ∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) :
    algModelMeasure K Ls ms hms = modelMeasureOfModel K h𝒳 ℒs := by
  dsimp only [algModelMeasure]
  let h := exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  let _ : h.choose.Over (Spec (.of (NormedField.valuationSubring K))) := h.choose_spec.choose
  let _ : IsIntegral h.choose := h.choose_spec.choose_spec.choose
  let h𝒳₀ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let ℒs₀ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let es₀ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hspec :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact modelMeasureOfModel_eq_of_isInducedByModel h𝒳₀ h𝒳 ℒs₀ ℒs es₀ es hspec.1 hnef hspec.2 hind

variable {K}

/-- Permutation invariance of `algModelMeasure`. -/
theorem algModelMeasure_perm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (σ : Equiv.Perm (Fin (X.varietyDim K)))
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    algModelMeasure K (Ls ∘ σ) (fun i ↦ ms (σ i)) (fun i ↦ hms (σ i)) =
      algModelMeasure K Ls ms hms := by
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  change algModelMeasure K (fun i ↦ Ls (σ i)) (fun i ↦ ms (σ i)) (fun i ↦ hms (σ i)) = _
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 (fun i ↦ hms (σ i))
      (fun i ↦ ℒs (σ i)) (fun i ↦ es (σ i)) (fun i ↦ hnef (σ i)) (fun i ↦ hind (σ i)),
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms ℒs es hnef hind]
  exact modelMeasureOfModel_perm K h𝒳 σ ℒs

/-- Isomorphism invariance of `algModelMeasure`. -/
theorem algModelMeasure_congr_iso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls Ls' : Fin (X.varietyDim K) → InvertibleSheaf X)
    (e : ∀ i, Ls i ≅ Ls' i)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    algModelMeasure K Ls' (fun i ↦ (ms i).ofIso (e i)) (fun i ↦ (hms i).ofIso (e i)) =
      algModelMeasure K Ls ms hms := by
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 (fun i ↦ (hms i).ofIso (e i))
      ℒs (fun i ↦ es i ≪≫ e i) hnef (fun i ↦ (hind i).ofIso (e i)),
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms ℒs es hnef hind]

omit [IsUltrametricDist K] in
private lemma updateMetric_apply_heq' {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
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
private lemma pred_of_heq_metric {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {P : ∀ {L : InvertibleSheaf X}, ContinuousMetric K L → Prop}
    {L₁ L₂ : InvertibleSheaf X} {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hL : L₁ = L₂) (hm : HEq m₁ m₂) (hP : P m₂) : P m₁ := by
  subst hL; rw [eq_of_heq hm]; exact hP

private noncomputable def updIso {X 𝒳 : Scheme.{u}} {j : X ⟶ 𝒳} {n : ℕ}
    (ℒs : Fin n → InvertibleSheaf 𝒳) (Ls : Fin n → InvertibleSheaf X)
    (es : ∀ k, (InvertibleSheaf.pullback j).obj (ℒs k) ≅ Ls k)
    (i : Fin n) {ℳ : InvertibleSheaf 𝒳} {M : InvertibleSheaf X}
    (eM : (InvertibleSheaf.pullback j).obj ℳ ≅ M) (k : Fin n) :
    (InvertibleSheaf.pullback j).obj (Function.update ℒs i ℳ k) ≅
      Function.update Ls i M k :=
  if hk : k = i then
    eqToIso (by rw [hk, Function.update_self]) ≪≫ eM ≪≫
      eqToIso (by rw [hk, Function.update_self])
  else
    eqToIso (by rw [Function.update_of_ne hk]) ≪≫ es k ≪≫
      eqToIso (by rw [Function.update_of_ne hk])

private lemma isInducedByModel_of_eq {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ℒ₁ ℒ₂ : InvertibleSheaf 𝒳} {L₁ L₂ : InvertibleSheaf X}
    {e₁ : (InvertibleSheaf.pullback j).obj ℒ₁ ≅ L₁}
    {e₂ : (InvertibleSheaf.pullback j).obj ℒ₂ ≅ L₂}
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hℒ : ℒ₁ = ℒ₂) (hL : L₁ = L₂) (he : e₁ = eqToIso (congrArg _ hℒ) ≪≫ e₂ ≪≫ eqToIso hL.symm)
    (hm : HEq m₁ m₂) (h : IsInducedByModel h𝒳 ℒ₂ e₂ m₂) :
    IsInducedByModel h𝒳 ℒ₁ e₁ m₁ := by
  subst hℒ hL he
  rw [eq_of_heq hm]
  simpa using h

private lemma induced_updIso {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ k, ContinuousMetric K (Ls k))
    (es : ∀ k, (InvertibleSheaf.pullback j).obj (ℒs k) ≅ Ls k)
    (hes : ∀ k, IsInducedByModel h𝒳 (ℒs k) (es k) (ms k))
    (i : Fin (X.varietyDim K)) {ℳ : InvertibleSheaf 𝒳} {M : InvertibleSheaf X}
    (eM : (InvertibleSheaf.pullback j).obj ℳ ≅ M) {mM : ContinuousMetric K M}
    (hmM : IsInducedByModel h𝒳 ℳ eM mM) (k : Fin (X.varietyDim K)) :
    IsInducedByModel h𝒳 (Function.update ℒs i ℳ k) (updIso ℒs Ls es i eM k)
      (updateMetric ms i mM k) := by
  by_cases hk : k = i
  · exact isInducedByModel_of_eq h𝒳 (hk.symm ▸ Function.update_self i ℳ ℒs)
      (hk.symm ▸ Function.update_self i M Ls) (by simp [updIso, hk])
      ((updateMetric_apply_heq' ms i mM k).1 hk) hmM
  · exact isInducedByModel_of_eq h𝒳 (Function.update_of_ne hk ℳ ℒs)
      (Function.update_of_ne hk M Ls) (by simp [updIso, hk])
      ((updateMetric_apply_heq' ms i mM k).2 hk) (hes k)

/-- Tensor-product coordinate additivity for `algModelMeasure`. -/
theorem algModelMeasure_update_tensorProduct {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (i : Fin (X.varietyDim K)) {L' L'' : InvertibleSheaf X}
    (m' : ContinuousMetric K L') (m'' : ContinuousMetric K L'')
    (hm' : IsAlgebraicSemipositiveModelMetric K m')
    (hm'' : IsAlgebraicSemipositiveModelMetric K m'')
    (hm_tp : IsAlgebraicSemipositiveModelMetric K (m'.tensorProduct m'')) :
    algModelMeasure K (Function.update Ls i (L'.tensorProduct L''))
        (updateMetric ms i (m'.tensorProduct m''))
        (fun k ↦ by
          by_cases hk : k = i
          · exact pred_of_heq_metric (hk.symm ▸ Function.update_self i (L'.tensorProduct L'') Ls)
              ((updateMetric_apply_heq' ms i _ k).1 hk) hm_tp
          · exact pred_of_heq_metric (Function.update_of_ne hk (L'.tensorProduct L'') Ls)
              ((updateMetric_apply_heq' ms i _ k).2 hk) (hms k)) =
      algModelMeasure K (Function.update Ls i L') (updateMetric ms i m')
        (fun k ↦ by
          by_cases hk : k = i
          · exact pred_of_heq_metric (hk.symm ▸ Function.update_self i L' Ls)
              ((updateMetric_apply_heq' ms i m' k).1 hk) hm'
          · exact pred_of_heq_metric (Function.update_of_ne hk L' Ls)
              ((updateMetric_apply_heq' ms i m' k).2 hk) (hms k)) +
      algModelMeasure K (Function.update Ls i L'') (updateMetric ms i m'')
        (fun k ↦ by
          by_cases hk : k = i
          · exact pred_of_heq_metric (hk.symm ▸ Function.update_self i L'' Ls)
              ((updateMetric_apply_heq' ms i m'' k).1 hk) hm''
          · exact pred_of_heq_metric (Function.update_of_ne hk L'' Ls)
              ((updateMetric_apply_heq' ms i m'' k).2 hk) (hms k)) := by
  obtain ⟨𝒳₀, _, _, j₀, h𝒳₀, ℒs₀, es₀, hnef₀, hind₀⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  obtain ⟨𝒳', _, j', h𝒳', 𝒜₀, e𝒜₀, hnef𝒜₀, hind𝒜₀⟩ :=
    (isAlgebraicSemipositiveModelMetric_iff K m').mp hm'
  have _ : IsIntegral 𝒳' := isIntegral_of_isProperFlatModelOver K h𝒳'
  obtain ⟨𝒳'', _, j'', h𝒳'', ℬ₀, eℬ₀, hnefℬ₀, hindℬ₀⟩ :=
    (isAlgebraicSemipositiveModelMetric_iff K m'').mp hm''
  have _ : IsIntegral 𝒳'' := isIntegral_of_isProperFlatModelOver K h𝒳''
  obtain ⟨𝒳₁₂, _, _, j₁₂, h𝒳₁₂, π'', π', _, _, hπ''_over, hπ'_over, hπ''_comm, hπ'_comm⟩ :=
    exists_dominating_integral_model_of_models K (𝟙 X) h𝒳' h𝒳''
  have hj' : j₁₂ ≫ π' = j' := by simpa [Category.id_comp] using hπ'_comm
  obtain ⟨𝒳, _, _, j, h𝒳, π₁₂, π₀, _, _, hπ₁₂_over, hπ₀_over, hπ₁₂_comm, hπ₀_comm⟩ :=
    exists_dominating_integral_model_of_models K (𝟙 X) h𝒳₀ h𝒳₁₂
  have hj₀ : j ≫ π₀ = j₀ := by simpa [Category.id_comp] using hπ₀_comm
  let ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳 :=
    fun r ↦ (InvertibleSheaf.pullback π₀).obj (ℒs₀ r)
  let 𝒜 : InvertibleSheaf 𝒳 :=
    (InvertibleSheaf.pullback π₁₂).obj ((InvertibleSheaf.pullback π').obj 𝒜₀)
  let ℬ : InvertibleSheaf 𝒳 :=
    (InvertibleSheaf.pullback π₁₂).obj ((InvertibleSheaf.pullback π'').obj ℬ₀)
  have hnef : ∀ r, IsVerticallyNefOver K 𝒳 (ℒs r) :=
    fun r ↦ (hnef₀ r).pullback π₀ hπ₀_over
  have hnef𝒜 : IsVerticallyNefOver K 𝒳 𝒜 :=
    (hnef𝒜₀.pullback π' hπ'_over).pullback π₁₂ hπ₁₂_over
  have hnefℬ : IsVerticallyNefOver K 𝒳 ℬ :=
    (hnefℬ₀.pullback π'' hπ''_over).pullback π₁₂ hπ₁₂_over
  have hind_s : ∀ r, ∃ e, IsInducedByModel h𝒳 (ℒs r) e (ms r) := fun r ↦
    (hind₀ r).pullback_self h𝒳₀ h𝒳 π₀ hπ₀_over hj₀
  choose es hes using hind_s
  obtain ⟨e𝒜₁₂, hind𝒜₁₂⟩ := hind𝒜₀.pullback_self h𝒳' h𝒳₁₂ π' hπ'_over hj'
  obtain ⟨e𝒜, hind𝒜⟩ := hind𝒜₁₂.pullback_self h𝒳₁₂ h𝒳 π₁₂ hπ₁₂_over hπ₁₂_comm
  obtain ⟨eℬ₁₂, hindℬ₁₂⟩ := hindℬ₀.pullback_self h𝒳'' h𝒳₁₂ π'' hπ''_over hπ''_comm
  obtain ⟨eℬ, hindℬ⟩ := hindℬ₁₂.pullback_self h𝒳₁₂ h𝒳 π₁₂ hπ₁₂_over hπ₁₂_comm
  obtain ⟨e𝒜ℬ, hind𝒜ℬ⟩ := hind𝒜.tensorProduct hindℬ
  let hms_tp : ∀ k, IsAlgebraicSemipositiveModelMetric K
      (updateMetric ms i (m'.tensorProduct m'') k) := fun k ↦ by
    by_cases hk : k = i
    · exact pred_of_heq_metric (hk.symm ▸ Function.update_self i (L'.tensorProduct L'') Ls)
        ((updateMetric_apply_heq' ms i _ k).1 hk) hm_tp
    · exact pred_of_heq_metric (Function.update_of_ne hk (L'.tensorProduct L'') Ls)
        ((updateMetric_apply_heq' ms i _ k).2 hk) (hms k)
  let hms' : ∀ k, IsAlgebraicSemipositiveModelMetric K (updateMetric ms i m' k) := fun k ↦ by
    by_cases hk : k = i
    · exact pred_of_heq_metric (hk.symm ▸ Function.update_self i L' Ls)
        ((updateMetric_apply_heq' ms i m' k).1 hk) hm'
    · exact pred_of_heq_metric (Function.update_of_ne hk L' Ls)
        ((updateMetric_apply_heq' ms i m' k).2 hk) (hms k)
  let hms'' : ∀ k, IsAlgebraicSemipositiveModelMetric K (updateMetric ms i m'' k) := fun k ↦ by
    by_cases hk : k = i
    · exact pred_of_heq_metric (hk.symm ▸ Function.update_self i L'' Ls)
        ((updateMetric_apply_heq' ms i m'' k).1 hk) hm''
    · exact pred_of_heq_metric (Function.update_of_ne hk L'' Ls)
        ((updateMetric_apply_heq' ms i m'' k).2 hk) (hms k)
  have hLHS : algModelMeasure K (Function.update Ls i (L'.tensorProduct L''))
      (updateMetric ms i (m'.tensorProduct m'')) hms_tp =
      modelMeasureOfModel K h𝒳 (Function.update ℒs i (𝒜.tensorProduct ℬ)) :=
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms_tp
      (Function.update ℒs i (𝒜.tensorProduct ℬ)) (updIso ℒs Ls es i e𝒜ℬ)
      (fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact hnef𝒜.tensorProduct K hnefℬ
        · simp only [Function.update_of_ne hk]; exact hnef k)
      (induced_updIso h𝒳 ℒs Ls ms es hes i e𝒜ℬ hind𝒜ℬ)
  have hRHS₁ : algModelMeasure K (Function.update Ls i L') (updateMetric ms i m') hms' =
      modelMeasureOfModel K h𝒳 (Function.update ℒs i 𝒜) :=
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms' (Function.update ℒs i 𝒜)
      (updIso ℒs Ls es i e𝒜)
      (fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact hnef𝒜
        · simp only [Function.update_of_ne hk]; exact hnef k)
      (induced_updIso h𝒳 ℒs Ls ms es hes i e𝒜 hind𝒜)
  have hRHS₂ : algModelMeasure K (Function.update Ls i L'') (updateMetric ms i m'') hms'' =
      modelMeasureOfModel K h𝒳 (Function.update ℒs i ℬ) :=
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms'' (Function.update ℒs i ℬ)
      (updIso ℒs Ls es i eℬ)
      (fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [Function.update_self]; exact hnefℬ
        · simp only [Function.update_of_ne hk]; exact hnef k)
      (induced_updIso h𝒳 ℒs Ls ms es hes i eℬ hindℬ)
  rw [hLHS, hRHS₁, hRHS₂]
  exact modelMeasureOfModel_update_tensorProduct K h𝒳 ℒs i 𝒜 ℬ hnef hnef𝒜 hnefℬ

/-- Tensor product of two algebraic semipositive model metrics is an algebraic semipositive model
metric. -/
theorem IsAlgebraicSemipositiveModelMetric.tensorProduct {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsAlgebraicSemipositiveModelMetric K m₁)
    (hm₂ : IsAlgebraicSemipositiveModelMetric K m₂) :
    IsAlgebraicSemipositiveModelMetric K (m₁.tensorProduct m₂) := by
  obtain ⟨𝒳₁, _, j₁, h𝒳₁, ℒ₁, e₁, hnef₁, hind₁⟩ :=
    (isAlgebraicSemipositiveModelMetric_iff K m₁).mp hm₁
  have _ : IsIntegral 𝒳₁ := isIntegral_of_isProperFlatModelOver K h𝒳₁
  obtain ⟨𝒳₂, _, j₂, h𝒳₂, ℒ₂, e₂, hnef₂, hind₂⟩ :=
    (isAlgebraicSemipositiveModelMetric_iff K m₂).mp hm₂
  have _ : IsIntegral 𝒳₂ := isIntegral_of_isProperFlatModelOver K h𝒳₂
  obtain ⟨𝒳, _, _, j, h𝒳, π₂, π₁, _, _, hπ₂_over, hπ₁_over, hπ₂_comm, hπ₁_comm⟩ :=
    exists_dominating_integral_model_of_models K (𝟙 X) h𝒳₁ h𝒳₂
  have hj₁ : j ≫ π₁ = j₁ := by simpa [Category.id_comp] using hπ₁_comm
  obtain ⟨e₁', hind₁'⟩ := hind₁.pullback_self h𝒳₁ h𝒳 π₁ hπ₁_over hj₁
  obtain ⟨e₂', hind₂'⟩ := hind₂.pullback_self h𝒳₂ h𝒳 π₂ hπ₂_over hπ₂_comm
  obtain ⟨e, hind⟩ := hind₁'.tensorProduct hind₂'
  exact (isAlgebraicSemipositiveModelMetric_iff K (m₁.tensorProduct m₂)).mpr
    ⟨𝒳, inferInstance, j, h𝒳,
      ((InvertibleSheaf.pullback π₁).obj ℒ₁).tensorProduct ((InvertibleSheaf.pullback π₂).obj ℒ₂),
      e, (hnef₁.pullback π₁ hπ₁_over).tensorProduct K (hnef₂.pullback π₂ hπ₂_over), hind⟩

/-- Total mass of `algModelMeasure` equals the Snapper–Kleiman intersection number. -/
theorem algModelMeasure_totalMass {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    ((algModelMeasure K Ls ms hms :
        Measure (X.BerkovichAnalytification K)).real Set.univ) =
      (snapperIntersection K (X.varietyDim K) Ls : ℝ) := by
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms ℒs es hnef hind,
    modelMeasureOfModel_totalMass K h𝒳 ℒs hnef]
  congr 1
  exact snapperIntersection_congr_iso K (fun i ↦ (es i).symm)

/-- Twisting coordinate `i` by `Real.log ‖(a : K)‖` (`a : Kˣ`) leaves `algModelMeasure`
unchanged. -/
theorem algModelMeasure_twist_const_log_norm {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (i : Fin (X.varietyDim K)) (a : Kˣ) :
    algModelMeasure K Ls
        (fun k ↦ if k = i then (ms k).twist (ContinuousMap.const _ (Real.log ‖(a : K)‖))
          else ms k)
        (fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp only [↓reduceIte]; exact (hms k).twist_const_log_norm a
          · simp only [hk, ↓reduceIte]; exact hms k) =
      algModelMeasure K Ls ms hms := by
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  have htw : ∀ k, ∃ e', IsInducedByModel h𝒳 (ℒs k) e'
      (if k = i then (ms k).twist (ContinuousMap.const _ (Real.log ‖(a : K)‖)) else ms k) :=
    fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]; exact (hind k).twist_const_log_norm a
      · simp only [hk, ↓reduceIte]; exact ⟨es k, hind k⟩
  choose es' hes' using htw
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 _ ℒs es' hnef hes',
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms ℒs es hnef hind]

/-- Scaling every coordinate `i` by `(ms i).pow (a i)` scales `algModelMeasure` by
`((∏ i, a i : ℕ) : ℝ≥0)`. -/
theorem algModelMeasure_npow_all {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i))
    (a : Fin (X.varietyDim K) → ℕ) :
    algModelMeasure K (fun i ↦ (Ls i).npow (a i)) (fun i ↦ (ms i).pow (a i))
        (fun i ↦ (hms i).pow (a i)) =
      ((∏ i : Fin (X.varietyDim K), a i : ℕ) : ℝ≥0) • algModelMeasure K Ls ms hms := by
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  have hpow : ∀ i, ∃ e', IsInducedByModel h𝒳 ((ℒs i).npow (a i)) e' ((ms i).pow (a i)) :=
    fun i ↦ (hind i).pow (a i)
  choose es' hes' using hpow
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 _ (fun i ↦ (ℒs i).npow (a i)) es'
      (fun i ↦ IsVerticallyNefOver.pow K (hnef i) (a i)) hes',
    algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms ℒs es hnef hind]
  exact modelMeasureOfModel_npow_all K h𝒳 ℒs a hnef

/-- `algModelMeasure` is always Radon regular (`Measure.Regular`). -/
theorem algModelMeasure_regular {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    (algModelMeasure K Ls ms hms : Measure (X.BerkovichAnalytification K)).Regular := by
  obtain ⟨𝒳, _, _, j, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 hms ℒs es hnef hind]
  exact modelMeasureOfModel_regular K h𝒳 ℒs

/-- Special-fiber localization for `algModelMeasure` on any model `(𝒳, j)` and vertically nef
model bundles `ℒs` inducing `ms`. -/
theorem algModelMeasure_localization {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [X.IsProperVarietyOver K]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳)
    (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒳 (ℒs i))
    (hind : ∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) :
    ((algModelMeasure K Ls ms (fun i ↦ (isAlgebraicSemipositiveModelMetric_iff K (ms i)).mpr
        ⟨𝒳, inferInstance, j, h𝒳, ℒs i, es i, hnef i, hind i⟩) :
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
      ((algModelMeasure K Ls ms (fun i ↦ (isAlgebraicSemipositiveModelMetric_iff K (ms i)).mpr
          ⟨𝒳, inferInstance, j, h𝒳, ℒs i, es i, hnef i, hind i⟩) :
          Measure (X.BerkovichAnalytification K)).real
        {p | reductionCenter h𝒳 p = ι (genericPoint V)}) =
        (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
            (ι (genericPoint V)) : ℕ) : ℝ) *
          (snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K))
            (X.varietyDim K) (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) : ℝ)) := by
  rw [algModelMeasure_eq_modelMeasureOfModel K h𝒳 _ ℒs es hnef hind]
  exact modelMeasureOfModel_localization K h𝒳 ℒs hnef

end AlgModelDef

end AlgebraicModelMeasure

end AlgebraicGeometry
