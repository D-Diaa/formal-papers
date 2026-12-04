module

public import PaperLib.MeasureTheory.OptimalTransport.RadonProbMeasure
public import PaperLib.Topology.MetricSpace.BoundedCompleteCat
public import PaperLib.Topology.MetricSpace.BoundedMetricCombinators
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

/-!
# The Kantorovich $W_1$ Metric on Radon Probability Measures

Develops the Kantorovich--Wasserstein-$1$ distance `MeasureTheory.RadonProbMeasure.kantorovichEDist`
and `MeasureTheory.RadonProbMeasure.kantorovichDist` on `MeasureTheory.RadonProbMeasure X` for an
arbitrary metric space `X`, without assuming `SecondCountableTopology X`.

By pulling back along supporting closed separable (and $\sigma$-compact) subspaces `Z ⊆ X`, we
identify `kantorovichEDist` with `TauCeti.wassersteinEDist 1` on `Z`, deduce attainment of optimal
Radon couplings whenever `X` is complete, equip `RadonProbMeasure X` with a complete 1-bounded
metric space structure when `X` is 1-bounded (and complete), establish non-expansiveness of
continuous pushforwards (`mapNonExpansive`) and isometric embedding of Dirac masses
(`isometry_dirac`), and construct the Kantorovich probability endofunctor
`CategoryTheory.BoundedCompleteMetricCat.radonProbFunctor` together with its Dirac natural
transformation `CategoryTheory.BoundedCompleteMetricCat.radonDiracNatTrans`. All results are
proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.RadonProbMeasure.kantorovichEDist`, `kantorovichDist`: Kantorovich extended
  distance and real-valued distance on `RadonProbMeasure X`.
- `MeasureTheory.RadonProbMeasure.kantorovichEDist_eq_wassersteinEDist_comap_of_measurable`,
  `kantorovichEDist_eq_wassersteinEDist_comap`: identification with `TauCeti.wassersteinEDist 1`
  on any Borel (or closed) separable support `Z ⊆ X`.
- `MeasureTheory.RadonProbMeasure.exists_optimal_radonCoupling`,
  `exists_optimal_radonCoupling_dist`: existence of optimal Radon couplings on complete spaces.
- `MeasureTheory.RadonProbMeasure.instMetricSpace`, `instIsOneBoundedMetric`, `instCompleteSpace`:
  1-bounded metric space (complete whenever `X` is complete) on `RadonProbMeasure X`.
- `MeasureTheory.RadonProbMeasure.kantorovichEDist_map_le`, `dist_map_le`, `mapNonExpansive`,
  `kantorovichEDist_dirac_dirac`, `dist_dirac_dirac`, `isometry_dirac`, `diracNonExpansive`,
  `dist_dirac_bool`: non-expansive pushforwards, Dirac isometry, and non-degenerate witness.
- `CategoryTheory.BoundedCompleteMetricCat.radonProbObj`, `radonProbMap`, `radonProbFunctor`,
  `radonDirac`, `radonDiracNatTrans`: Kantorovich probability functor and Dirac unit on
  `BoundedCompleteMetricCat`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Topology

universe u v w

namespace MeasureTheory

namespace RadonProbMeasure

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-! ### Kantorovich Extended Distance and Wasserstein Identification -/

/-- The extended Kantorovich--Wasserstein-$1$ distance between two Radon probability measures. -/
noncomputable def kantorovichEDist (μ ν : RadonProbMeasure X) : ℝ≥0∞ :=
  ⨅ ω : RadonCoupling μ ν,
    @lintegral (X × X) (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ edist p.1 p.2)

theorem kantorovichEDist_def (μ ν : RadonProbMeasure X) :
    kantorovichEDist μ ν =
      ⨅ ω : RadonCoupling μ ν,
        @lintegral (X × X) (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ edist p.1 p.2) := by rfl

theorem kantorovichEDist_le_lintegral {μ ν : RadonProbMeasure X} (ω : RadonCoupling μ ν) :
    kantorovichEDist μ ν ≤
      @lintegral (X × X) (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ edist p.1 p.2) :=
  iInf_le _ ω

theorem le_kantorovichEDist {μ ν : RadonProbMeasure X} {a : ℝ≥0∞}
    (h : ∀ ω : RadonCoupling μ ν,
      a ≤ @lintegral (X × X) (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ edist p.1 p.2)) :
    a ≤ kantorovichEDist μ ν :=
  le_iInf h

private theorem lintegral_cast_prod {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (f : S × S → ℝ≥0∞) :
    @lintegral (S × S) m (hprod ▸ π) f =
      @lintegral (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)) π f := by
  cases hprod
  rfl

private theorem null_cast_prod {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (A : Set (S × S)) (hA : π A = 0) :
    (hprod ▸ π) A = 0 := by
  cases hprod
  exact hA

private theorem measure_cast_prod {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (A : Set (S × S)) :
    (hprod ▸ π) A = π A := by
  cases hprod
  rfl

private theorem lintegral_map_cast_prod {S : Type*} {β : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S)) (mb : MeasurableSpace β)
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (f : S × S → β) (hf : @Measurable (S × S) β m mb f) (g : β → ℝ≥0∞)
    (hg : @Measurable β ℝ≥0∞ mb _ g) :
    @lintegral β mb
      (@Measure.map (S × S) β (@Prod.instMeasurableSpace S S (borel S) (borel S)) mb f π) g =
    @lintegral (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)) π (g ∘ f) := by
  cases hprod
  exact @lintegral_map (S × S) β (@Prod.instMeasurableSpace S S (borel S) (borel S)) mb π g f hg hf

private theorem measure_inter_eq_of_null_compl_borel {α : Type*} (m : MeasurableSpace α)
    (μ : @Measure α m) (A Z : Set α) (hZ : μ Zᶜ = 0) :
    μ (A ∩ Z) = μ A := by
  let _ := m
  rw [Set.inter_comm]
  exact Measure.measure_inter_eq_of_ae (by rw [ae_iff]; exact hZ)

private theorem lintegral_edist_ofSigmaCompactCoupling {μ ν : RadonProbMeasure X} {S : Set X}
    (hS : IsSigmaCompact S) (hμ : μ.toMeasure Sᶜ = 0) (hν : ν.toMeasure Sᶜ = 0)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @TauCeti.IsCoupling S S (borel S) (borel S) π (μ.comapMeasure S) (ν.comapMeasure S)) :
    @lintegral (X × X) (borel (X × X))
      (RadonCoupling.ofSigmaCompactCoupling hS hμ hν π hπ).toRadon.toMeasure
      (fun p ↦ edist p.1 p.2) =
    @lintegral (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)) π
      (fun p ↦ edist p.1 p.2) := by
  have hsep : TopologicalSpace.IsSeparable S := isSeparable_of_isSigmaCompact hS
  have : SecondCountableTopology S := hsep.secondCountableTopology
  let _ : MeasurableSpace S := borel S
  let _ : MeasurableSpace (S × S) := borel (S × S)
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace S := ⟨rfl⟩
  have : BorelSpace (S × S) := ⟨rfl⟩
  have : BorelSpace (X × X) := ⟨rfl⟩
  have hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = borel (S × S) :=
    (Prod.borelSpace (α := S) (β := S)).measurable_eq
  let ι : S × S → X × X := Prod.map Subtype.val Subtype.val
  have hι : Continuous ι := continuous_subtype_val.prodMap continuous_subtype_val
  rw [RadonCoupling.toMeasure_toRadon_ofSigmaCompactCoupling hS hμ hν π hπ]
  exact lintegral_map_cast_prod (borel (S × S)) (borel (X × X)) hprod π ι hι.measurable
    (fun p : X × X ↦ edist p.1 p.2) continuous_edist.measurable

/-- On any Borel measurable separable subset `Z ⊆ X` supporting both `μ` and `ν`, the Kantorovich
extended distance equals `TauCeti.wassersteinEDist 1` of their pullbacks to `Z`. -/
theorem kantorovichEDist_eq_wassersteinEDist_comap_of_measurable (μ ν : RadonProbMeasure X)
    {Z : Set X} (hZ : @MeasurableSet X (borel X) Z)
    (hsep : TopologicalSpace.IsSeparable Z) (hμ : μ.toMeasure Zᶜ = 0)
    (hν : ν.toMeasure Zᶜ = 0) :
    kantorovichEDist μ ν =
      @TauCeti.wassersteinEDist Z (borel Z) _ 1 (μ.comapMeasure Z) (ν.comapMeasure Z) := by
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have : SecondCountableTopology Z := hsep.secondCountableTopology
  have hprod : (@Prod.instMeasurableSpace Z Z (borel Z) (borel Z)) = borel (Z × Z) :=
    (Prod.borelSpace (α := Z) (β := Z)).measurable_eq
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, TauCeti.transportCost_def]
  apply le_antisymm
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hμZ_prob : IsProbabilityMeasure (μ.comapMeasure Z) :=
      μ.isProbabilityMeasure_comapMeasure hZ hμ
    have hνZ_prob : IsProbabilityMeasure (ν.comapMeasure Z) :=
      ν.isProbabilityMeasure_comapMeasure hZ hν
    have hμZ_reg : Measure.InnerRegularCompactLTTop (μ.comapMeasure Z) :=
      μ.innerRegular_comapMeasure hZ
    have hνZ_reg : Measure.InnerRegularCompactLTTop (ν.comapMeasure Z) :=
      ν.innerRegular_comapMeasure hZ
    let μZ : RadonProbMeasure Z := ⟨μ.comapMeasure Z, hμZ_prob, hμZ_reg⟩
    let νZ : RadonProbMeasure Z := ⟨ν.comapMeasure Z, hνZ_prob, hνZ_reg⟩
    let ρs : ℕ → RadonProbMeasure Z := fun n ↦ if n = 0 then μZ else νZ
    obtain ⟨S', hS'c, hS'sep, -, hS'null⟩ := exists_isSigmaCompact_support_countable ρs
    have hS'meas : MeasurableSet S' := measurableSet_of_isSigmaCompact hS'c
    have hS'μ : (μ.comapMeasure Z) S'ᶜ = 0 := hS'null 0
    have hS'ν : (ν.comapMeasure Z) S'ᶜ = 0 := hS'null 1
    let S : Set X := Subtype.val '' S'
    have hSc : IsSigmaCompact S := hS'c.image continuous_subtype_val
    have hSmeas : @MeasurableSet X (borel X) S := measurableSet_of_isSigmaCompact hSc
    have hμS : μ.toMeasure Sᶜ = 0 := by
      rw [← μ.map_val_comapMeasure hZ hμ]
      let _ : MeasurableSpace X := borel X
      have : BorelSpace X := ⟨rfl⟩
      rw [Measure.map_apply continuous_subtype_val.measurable hSmeas.compl]
      have : (Subtype.val : Z → X) ⁻¹' Sᶜ = S'ᶜ := by
        ext z; simp [S]
      rw [this, hS'μ]
    have hνS : ν.toMeasure Sᶜ = 0 := by
      rw [← ν.map_val_comapMeasure hZ hν]
      let _ : MeasurableSpace X := borel X
      have : BorelSpace X := ⟨rfl⟩
      rw [Measure.map_apply continuous_subtype_val.measurable hSmeas.compl]
      have : (Subtype.val : Z → X) ⁻¹' Sᶜ = S'ᶜ := by
        ext z; simp [S]
      rw [this, hS'ν]
    have hπ_compl : π (S' ×ˢ S')ᶜ = 0 := by
      have hsub : (S' ×ˢ S')ᶜ ⊆ (Prod.fst ⁻¹' S'ᶜ) ∪ (Prod.snd ⁻¹' S'ᶜ) := by
        intro p hp
        simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
        simpa [Set.mem_union, Set.mem_preimage] using hp
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [← Measure.map_apply measurable_fst hS'meas.compl, ← Measure.fst, hπ.fst_eq, hS'μ]
      · rw [← Measure.map_apply measurable_snd hS'meas.compl, ← Measure.snd, hπ.snd_eq, hS'ν]
    have hembS' : @MeasurableEmbedding (S' × S') (Z × Z)
        (@Prod.instMeasurableSpace S' S' (borel S') (borel S')) (borel (Z × Z))
        (Prod.map Subtype.val Subtype.val) :=
      measurableEmbedding_prodMap_subtypeVal hS'meas hS'sep
    let e : S' ≃ₜ S :=
      { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
        invFun := fun y ↦
          let z := ((Set.mem_image Subtype.val S' y.1).mp y.2).choose
          have hz := ((Set.mem_image Subtype.val S' y.1).mp y.2).choose_spec
          ⟨⟨y.1, by rw [← hz.2]; exact z.2⟩, by
            have hmem : (⟨y.1, by rw [← hz.2]; exact z.2⟩ : Z) = z := Subtype.ext hz.2.symm
            rw [hmem]
            exact hz.1⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        continuous_toFun :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun :=
          Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
    let _ : MeasurableSpace S' := borel S'
    let _ : MeasurableSpace S := borel S
    have : BorelSpace S' := ⟨rfl⟩
    have : BorelSpace S := ⟨rfl⟩
    have : SecondCountableTopology S' := hS'sep.secondCountableTopology
    have : SecondCountableTopology S := (isSeparable_of_isSigmaCompact hSc).secondCountableTopology
    let π' : Measure (S' × S') :=
      @Measure.comap (S' × S') (Z × Z)
        (@Prod.instMeasurableSpace S' S' (borel S') (borel S')) (borel (Z × Z))
        (Prod.map Subtype.val Subtype.val) (hprod ▸ π)
    have hnull : (hprod ▸ π) (S' ×ˢ S')ᶜ = 0 :=
      null_cast_prod (borel (Z × Z)) hprod π (S' ×ˢ S')ᶜ hπ_compl
    have hmapπ' : @Measure.map (S' × S') (Z × Z)
        (@Prod.instMeasurableSpace S' S' (borel S') (borel S')) (borel (Z × Z))
        (Prod.map Subtype.val Subtype.val) π' = (hprod ▸ π) := by
      let _ : MeasurableSpace (S' × S') := @Prod.instMeasurableSpace S' S' (borel S') (borel S')
      let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
      ext A hA
      rw [Measure.map_apply hembS'.measurable hA,
        Measure.comap_apply _ hembS'.injective hembS'.measurableSet_image' _ (hembS'.measurable hA),
        Set.image_preimage_eq_inter_range, Set.range_prodMap, Subtype.range_coe]
      exact measure_inter_eq_of_null_compl_borel (borel (Z × Z)) (hprod ▸ π) A (S' ×ˢ S') hnull
    let πS : Measure (S × S) := π'.map (Prod.map e e)
    have he_meas : Measurable (e : S' → S) := e.continuous.measurable
    have hπS_coup : TauCeti.IsCoupling πS (μ.comapMeasure S) (ν.comapMeasure S) := by
      let _ : MeasurableSpace X := borel X
      have : BorelSpace X := ⟨rfl⟩
      have hιZ_emb := measurableEmbedding_subtypeVal hZ
      have hιS_emb := measurableEmbedding_subtypeVal hSmeas
      constructor
      · ext U hU
        rw [Measure.fst, Measure.map_apply measurable_fst hU,
          Measure.map_apply (he_meas.prodMap he_meas) (measurable_fst hU)]
        have hpre : (Prod.map e e) ⁻¹' (Prod.fst ⁻¹' U) = Prod.fst ⁻¹' (e ⁻¹' U) := rfl
        rw [hpre]
        have hV : MeasurableSet (Subtype.val '' (e ⁻¹' U) : Set Z) :=
          (measurableEmbedding_subtypeVal hS'meas).measurableSet_image' (he_meas hU)
        have hπ_eq : π' (Prod.fst ⁻¹' (e ⁻¹' U)) =
            (hprod ▸ π) ((Subtype.val '' (e ⁻¹' U)) ×ˢ Set.univ) := by
          let _ : MeasurableSpace (S' × S') := @Prod.instMeasurableSpace S' S' (borel S') (borel S')
          let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
          rw [Measure.comap_apply (Prod.map Subtype.val Subtype.val) hembS'.injective
            hembS'.measurableSet_image' (hprod ▸ π) (measurable_fst (he_meas hU))]
          have himg : Prod.map (Subtype.val : S' → Z) (Subtype.val : S' → Z) ''
              (Prod.fst ⁻¹' (e ⁻¹' U)) =
              ((Subtype.val '' (e ⁻¹' U)) ×ˢ Set.univ) ∩ (S' ×ˢ S') := by
            ext ⟨a, b⟩
            simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
              Set.mem_univ, and_true, Prod.exists, Prod.map_apply, Prod.mk.injEq]
            constructor
            · rintro ⟨x, y, hx, rfl, rfl⟩
              exact ⟨⟨x, hx, rfl⟩, x.2, y.2⟩
            · rintro ⟨⟨x, hx, rfl⟩, _, hb⟩
              exact ⟨x, ⟨b, hb⟩, hx, rfl, rfl⟩
          rw [himg]
          exact measure_inter_eq_of_null_compl_borel (borel (Z × Z)) (hprod ▸ π) _ _ hnull
        rw [hπ_eq, measure_cast_prod (borel (Z × Z)) hprod π, hπ.measure_prod_univ hV,
          comapMeasure_def, comapMeasure_def,
          Measure.comap_apply Subtype.val Subtype.val_injective hιZ_emb.measurableSet_image'
            μ.toMeasure hV,
          Measure.comap_apply Subtype.val Subtype.val_injective hιS_emb.measurableSet_image'
            μ.toMeasure hU]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨e w, hw, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(e.symm y).1, ⟨e.symm y, by simpa using hy, rfl⟩, by
            change (e (e.symm y) : X) = y.1; simp⟩
      · ext U hU
        rw [Measure.snd, Measure.map_apply measurable_snd hU,
          Measure.map_apply (he_meas.prodMap he_meas) (measurable_snd hU)]
        have hpre : (Prod.map e e) ⁻¹' (Prod.snd ⁻¹' U) = Prod.snd ⁻¹' (e ⁻¹' U) := rfl
        rw [hpre]
        have hV : MeasurableSet (Subtype.val '' (e ⁻¹' U) : Set Z) :=
          (measurableEmbedding_subtypeVal hS'meas).measurableSet_image' (he_meas hU)
        have hπ_eq : π' (Prod.snd ⁻¹' (e ⁻¹' U)) =
            (hprod ▸ π) (Set.univ ×ˢ (Subtype.val '' (e ⁻¹' U))) := by
          let _ : MeasurableSpace (S' × S') := @Prod.instMeasurableSpace S' S' (borel S') (borel S')
          let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
          rw [Measure.comap_apply (Prod.map Subtype.val Subtype.val) hembS'.injective
            hembS'.measurableSet_image' (hprod ▸ π) (measurable_snd (he_meas hU))]
          have himg : Prod.map (Subtype.val : S' → Z) (Subtype.val : S' → Z) ''
              (Prod.snd ⁻¹' (e ⁻¹' U)) =
              (Set.univ ×ˢ (Subtype.val '' (e ⁻¹' U))) ∩ (S' ×ˢ S') := by
            ext ⟨a, b⟩
            simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
              Set.mem_univ, true_and, Prod.exists, Prod.map_apply, Prod.mk.injEq]
            constructor
            · rintro ⟨x, y, hy, rfl, rfl⟩
              exact ⟨⟨y, hy, rfl⟩, x.2, y.2⟩
            · rintro ⟨⟨y, hy, rfl⟩, ha, _⟩
              exact ⟨⟨a, ha⟩, y, hy, rfl, rfl⟩
          rw [himg]
          exact measure_inter_eq_of_null_compl_borel (borel (Z × Z)) (hprod ▸ π) _ _ hnull
        rw [hπ_eq, measure_cast_prod (borel (Z × Z)) hprod π, hπ.measure_univ_prod hV,
          comapMeasure_def, comapMeasure_def,
          Measure.comap_apply Subtype.val Subtype.val_injective hιZ_emb.measurableSet_image'
            ν.toMeasure hV,
          Measure.comap_apply Subtype.val Subtype.val_injective hιS_emb.measurableSet_image'
            ν.toMeasure hU]
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨e w, hw, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(e.symm y).1, ⟨e.symm y, by simpa using hy, rfl⟩, by
            change (e (e.symm y) : X) = y.1; simp⟩
    refine (kantorovichEDist_le_lintegral
      (RadonCoupling.ofSigmaCompactCoupling hSc hμS hνS πS hπS_coup)).trans ?_
    rw [lintegral_edist_ofSigmaCompactCoupling hSc hμS hνS πS hπS_coup]
    have hlint1 : ∫⁻ p : S × S, edist p.1 p.2 ∂πS =
        ∫⁻ p : S' × S', edist p.1 p.2 ∂π' := by
      rw [lintegral_map measurable_edist (he_meas.prodMap he_meas)]
      rfl
    rw [hlint1]
    let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
    have : BorelSpace (Z × Z) := ⟨rfl⟩
    have hprodS' : (@Prod.instMeasurableSpace S' S' (borel S') (borel S')) = borel (S' × S') :=
      (Prod.borelSpace (α := S') (β := S')).measurable_eq
    have hlint2 : ∫⁻ p : S' × S', edist p.1 p.2 ∂π' =
        @lintegral (Z × Z) (borel (Z × Z)) (hprod ▸ π) (fun p : Z × Z ↦ edist p.1 p.2) := by
      let _ : MeasurableSpace (S' × S') := borel (S' × S')
      have : BorelSpace (S' × S') := ⟨rfl⟩
      rw [← hmapπ']
      exact (lintegral_map_cast_prod (borel (S' × S')) (borel (Z × Z)) hprodS' π'
        (Prod.map Subtype.val Subtype.val)
        (continuous_subtype_val.prodMap continuous_subtype_val).measurable
        (fun p : Z × Z ↦ edist p.1 p.2) continuous_edist.measurable).symm
    exact (hlint2.trans
      (lintegral_cast_prod (borel (Z × Z)) hprod π (fun p : Z × Z ↦ edist p.1 p.2))).le
  · refine le_iInf fun ω ↦ ?_
    let _ : MeasurableSpace X := borel X
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace X := ⟨rfl⟩
    have : BorelSpace (X × X) := ⟨rfl⟩
    have hembZ := measurableEmbedding_prodMap_subtypeVal hZ hsep
    have hιZ := measurableEmbedding_subtypeVal hZ
    let π : Measure (Z × Z) :=
      @Measure.comap (Z × Z) (X × X)
        (@Prod.instMeasurableSpace Z Z (borel Z) (borel Z)) (borel (X × X))
        (Prod.map Subtype.val Subtype.val) ω.toRadon.toMeasure
    have hnull : ω.toRadon.toMeasure (Z ×ˢ Z)ᶜ = 0 :=
      ω.toRadon_compl_prod_eq_zero hZ hμ hν
    have hmapπ : @Measure.map (Z × Z) (X × X)
        (@Prod.instMeasurableSpace Z Z (borel Z) (borel Z)) (borel (X × X))
        (Prod.map Subtype.val Subtype.val) π = ω.toRadon.toMeasure := by
      let _ : MeasurableSpace (Z × Z) := @Prod.instMeasurableSpace Z Z (borel Z) (borel Z)
      ext A hA
      rw [Measure.map_apply hembZ.measurable hA,
        Measure.comap_apply _ hembZ.injective hembZ.measurableSet_image' _ (hembZ.measurable hA),
        Set.image_preimage_eq_inter_range, Set.range_prodMap, Subtype.range_coe]
      exact measure_inter_eq_of_null_compl_borel (borel (X × X)) ω.toRadon.toMeasure A
        (Z ×ˢ Z) hnull
    have hπ : TauCeti.IsCoupling π (μ.comapMeasure Z) (ν.comapMeasure Z) := by
      constructor
      · ext U hU
        rw [Measure.fst, Measure.map_apply measurable_fst hU]
        have h1 : @Measure.comap (Z × Z) (X × X)
            (@Prod.instMeasurableSpace Z Z (borel Z) (borel Z)) (borel (X × X))
            (Prod.map Subtype.val Subtype.val) ω.toRadon.toMeasure (Prod.fst ⁻¹' U) =
            ω.toRadon.toMeasure
              (Prod.map (Subtype.val : Z → X) (Subtype.val : Z → X) '' (Prod.fst ⁻¹' U)) := by
          let _ : MeasurableSpace (Z × Z) := @Prod.instMeasurableSpace Z Z (borel Z) (borel Z)
          exact Measure.comap_apply _ hembZ.injective hembZ.measurableSet_image' _
            (measurable_fst hU)
        rw [show π (Prod.fst ⁻¹' U) = _ from h1, comapMeasure_def,
          Measure.comap_apply Subtype.val Subtype.val_injective hιZ.measurableSet_image' _ hU]
        have himg : Prod.map (Subtype.val : Z → X) (Subtype.val : Z → X) '' (Prod.fst ⁻¹' U) =
            (Prod.fst ⁻¹' (Subtype.val '' U)) ∩ (Z ×ˢ Z) := by
          ext ⟨a, b⟩
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
            Prod.exists, Prod.map_apply, Prod.mk.injEq]
          constructor
          · rintro ⟨x, y, hx, rfl, rfl⟩
            exact ⟨⟨x, hx, rfl⟩, x.2, y.2⟩
          · rintro ⟨⟨x, hx, rfl⟩, _, hb⟩
            exact ⟨x, ⟨b, hb⟩, hx, rfl, rfl⟩
        rw [himg,
          measure_inter_eq_of_null_compl_borel (borel (X × X)) ω.toRadon.toMeasure _ _ hnull,
          ← Measure.map_apply continuous_fst.measurable (hιZ.measurableSet_image' hU), ω.fst_eq]
      · ext U hU
        rw [Measure.snd, Measure.map_apply measurable_snd hU]
        have h1 : @Measure.comap (Z × Z) (X × X)
            (@Prod.instMeasurableSpace Z Z (borel Z) (borel Z)) (borel (X × X))
            (Prod.map Subtype.val Subtype.val) ω.toRadon.toMeasure (Prod.snd ⁻¹' U) =
            ω.toRadon.toMeasure
              (Prod.map (Subtype.val : Z → X) (Subtype.val : Z → X) '' (Prod.snd ⁻¹' U)) := by
          let _ : MeasurableSpace (Z × Z) := @Prod.instMeasurableSpace Z Z (borel Z) (borel Z)
          exact Measure.comap_apply _ hembZ.injective hembZ.measurableSet_image' _
            (measurable_snd hU)
        rw [show π (Prod.snd ⁻¹' U) = _ from h1, comapMeasure_def,
          Measure.comap_apply Subtype.val Subtype.val_injective hιZ.measurableSet_image' _ hU]
        have himg : Prod.map (Subtype.val : Z → X) (Subtype.val : Z → X) '' (Prod.snd ⁻¹' U) =
            (Prod.snd ⁻¹' (Subtype.val '' U)) ∩ (Z ×ˢ Z) := by
          ext ⟨a, b⟩
          simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
            Prod.exists, Prod.map_apply, Prod.mk.injEq]
          constructor
          · rintro ⟨x, y, hy, rfl, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, x.2, y.2⟩
          · rintro ⟨⟨y, hy, rfl⟩, ha, _⟩
            exact ⟨⟨a, ha⟩, y, hy, rfl, rfl⟩
        rw [himg,
          measure_inter_eq_of_null_compl_borel (borel (X × X)) ω.toRadon.toMeasure _ _ hnull,
          ← Measure.map_apply continuous_snd.measurable (hιZ.measurableSet_image' hU), ω.snd_eq]
    refine iInf₂_le_of_le π hπ ?_
    let _ : MeasurableSpace (Z × Z) := @Prod.instMeasurableSpace Z Z (borel Z) (borel Z)
    rw [← hmapπ, MeasureTheory.lintegral_map continuous_edist.measurable hembZ.measurable]
    rfl

/-- On any closed separable subset `Z ⊆ X` supporting both `μ` and `ν`, the Kantorovich extended
distance equals `TauCeti.wassersteinEDist 1` of their pullbacks to `Z`. -/
theorem kantorovichEDist_eq_wassersteinEDist_comap (μ ν : RadonProbMeasure X)
    {Z : Set X} (hZ : IsClosed Z) (hsep : TopologicalSpace.IsSeparable Z)
    (hμ : μ.toMeasure Zᶜ = 0) (hν : ν.toMeasure Zᶜ = 0) :
    kantorovichEDist μ ν =
      @TauCeti.wassersteinEDist Z (borel Z) _ 1 (μ.comapMeasure Z) (ν.comapMeasure Z) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact kantorovichEDist_eq_wassersteinEDist_comap_of_measurable μ ν hZ.measurableSet hsep hμ hν

@[simp]
theorem kantorovichEDist_self (μ : RadonProbMeasure X) : kantorovichEDist μ μ = 0 := by
  refine le_antisymm ?_ zero_le
  refine (kantorovichEDist_le_lintegral (RadonCoupling.diag μ)).trans ?_
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace (X × X) := ⟨rfl⟩
  have hdiag : Measurable (fun x : X ↦ (x, x)) := (continuous_id.prodMk continuous_id).measurable
  rw [RadonCoupling.toRadon_diag, RadonProbMeasure.toMeasure_map]
  change ∫⁻ p : X × X, edist p.1 p.2 ∂(Measure.map (fun x ↦ (x, x)) μ.toMeasure) ≤ 0
  rw [MeasureTheory.lintegral_map continuous_edist.measurable hdiag]
  simp

theorem kantorovichEDist_comm (μ ν : RadonProbMeasure X) :
    kantorovichEDist μ ν = kantorovichEDist ν μ := by
  have hle : ∀ α β : RadonProbMeasure X, kantorovichEDist α β ≤ kantorovichEDist β α := by
    intro α β
    refine le_kantorovichEDist fun ω ↦ ?_
    refine (kantorovichEDist_le_lintegral ω.swap).trans ?_
    let _ : MeasurableSpace (X × X) := borel (X × X)
    have : BorelSpace (X × X) := ⟨rfl⟩
    rw [RadonCoupling.toRadon_swap, RadonProbMeasure.toMeasure_map]
    change ∫⁻ p : X × X, edist p.1 p.2 ∂(Measure.map Prod.swap ω.toRadon.toMeasure) ≤ _
    rw [MeasureTheory.lintegral_map continuous_edist.measurable continuous_swap.measurable]
    change ∫⁻ p : X × X, edist p.2 p.1 ∂ω.toRadon.toMeasure ≤ _
    simp_rw [edist_comm]
    exact le_rfl
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- Triangle inequality for the extended Kantorovich distance on arbitrary metric spaces. -/
theorem kantorovichEDist_triangle (μ ν ρ : RadonProbMeasure X) :
    kantorovichEDist μ ρ ≤ kantorovichEDist μ ν + kantorovichEDist ν ρ := by
  let μs : ℕ → RadonProbMeasure X := fun n ↦ match n with | 0 => μ | 1 => ν | _ => ρ
  obtain ⟨S, hSc, hSsep, -, hSnull⟩ := exists_isSigmaCompact_support_countable μs
  have hSmeas : @MeasurableSet X (borel X) S := measurableSet_of_isSigmaCompact hSc
  have hμ : μ.toMeasure Sᶜ = 0 := hSnull 0
  have hν : ν.toMeasure Sᶜ = 0 := hSnull 1
  have hρ : ρ.toMeasure Sᶜ = 0 := hSnull 2
  rw [kantorovichEDist_eq_wassersteinEDist_comap_of_measurable μ ρ hSmeas hSsep hμ hρ,
    kantorovichEDist_eq_wassersteinEDist_comap_of_measurable μ ν hSmeas hSsep hμ hν,
    kantorovichEDist_eq_wassersteinEDist_comap_of_measurable ν ρ hSmeas hSsep hν hρ]
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have : SecondCountableTopology S := hSsep.secondCountableTopology
  have : StandardBorelSpace S := standardBorelSpace_of_isSigmaCompact hSc
  have : IsProbabilityMeasure (ν.comapMeasure S) := ν.isProbabilityMeasure_comapMeasure hSmeas hν
  exact TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
    (μ.comapMeasure S) (ν.comapMeasure S) (ρ.comapMeasure S)

/-- Separation of Radon probability measures: zero Kantorovich distance implies equality (even
without completeness or boundedness of `X`). -/
theorem eq_of_kantorovichEDist_eq_zero {μ ν : RadonProbMeasure X}
    (h : kantorovichEDist μ ν = 0) : μ = ν := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace (X × X) := ⟨rfl⟩
  have hclosed : ∀ α β : RadonProbMeasure X, kantorovichEDist α β = 0 →
      ∀ F : Set X, IsClosed F → α.toMeasure F ≤ β.toMeasure F := by
    intro α β hαβ F hFc
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    have hthick : ∀ δ : ℝ, 0 < δ → α.toMeasure F ≤ β.toMeasure (Metric.thickening δ F) := by
      intro δ hδ
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hprod_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ * (ε : ℝ≥0∞) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' (ENNReal.coe_ne_zero.mpr hε.ne')
      have hlt : kantorovichEDist α β < ENNReal.ofReal δ * (ε : ℝ≥0∞) := by
        rw [hαβ]; exact hprod_pos
      rw [kantorovichEDist_def, iInf_lt_iff] at hlt
      obtain ⟨ω, hω⟩ := hlt
      have hsub : (Prod.fst ⁻¹' F : Set (X × X)) ⊆
          (Prod.snd ⁻¹' Metric.thickening δ F) ∪
            {p : X × X | ENNReal.ofReal δ ≤ edist p.1 p.2} := by
        intro p hp
        by_cases h2 : p.2 ∈ Metric.thickening δ F
        · exact Or.inl h2
        · refine Or.inr ?_
          rw [Set.mem_ofPred_eq, edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          by_contra hlt'
          push Not at hlt'
          exact h2 (Metric.mem_thickening_iff.mpr ⟨p.1, hp, by rwa [dist_comm]⟩)
      have hmarkov : ω.toRadon.toMeasure {p : X × X | ENNReal.ofReal δ ≤ edist p.1 p.2} ≤
          (ε : ℝ≥0∞) := by
        have hm := mul_meas_ge_le_lintegral₀ (μ := ω.toRadon.toMeasure)
          continuous_edist.measurable.aemeasurable (ENNReal.ofReal δ)
        have hlt2 : ENNReal.ofReal δ *
            ω.toRadon.toMeasure {p : X × X | ENNReal.ofReal δ ≤ edist p.1 p.2} ≤
            ENNReal.ofReal δ * (ε : ℝ≥0∞) := hm.trans hω.le
        exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hδ).ne'
          ENNReal.ofReal_ne_top).mp hlt2
      calc α.toMeasure F
          = ω.toRadon.toMeasure (Prod.fst ⁻¹' F) := by
            rw [← ω.fst_eq, Measure.map_apply continuous_fst.measurable hFc.measurableSet]
        _ ≤ ω.toRadon.toMeasure (Prod.snd ⁻¹' Metric.thickening δ F) +
            ω.toRadon.toMeasure {p : X × X | ENNReal.ofReal δ ≤ edist p.1 p.2} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = β.toMeasure (Metric.thickening δ F) +
            ω.toRadon.toMeasure {p : X × X | ENNReal.ofReal δ ≤ edist p.1 p.2} := by
            rw [← ω.snd_eq, Measure.map_apply continuous_snd.measurable
              Metric.isOpen_thickening.measurableSet]
        _ ≤ β.toMeasure (Metric.thickening δ F) + (ε : ℝ≥0∞) :=
            add_le_add_right hmarkov _
    let T : ℕ → Set X := fun n ↦ Metric.thickening (1 / (n + 1 : ℝ)) F
    have hT_anti : Antitone T := fun m n hmn ↦
      Metric.thickening_mono
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)) F
    have hT_inter : (⋂ n, T n) = F := by
      ext x
      simp only [Set.mem_iInter, T, Metric.mem_thickening_iff_infDist_lt hFne]
      constructor
      · intro hx
        rw [hFc.mem_iff_infDist_zero hFne]
        refine le_antisymm ?_ Metric.infDist_nonneg
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact (hx n).le.trans hn.le
      · intro hx n
        rw [Metric.infDist_zero_of_mem hx]
        positivity
    have hβ := β.isProbabilityMeasure
    have htend : Tendsto (fun n ↦ β.toMeasure (T n)) atTop (𝓝 (β.toMeasure F)) := by
      rw [← hT_inter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (Metric.isOpen_thickening.measurableSet).nullMeasurableSet) hT_anti
        ⟨0, β.measure_ne_top _⟩
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hthick (1 / (n +
      1 : ℝ)) (by positivity))
  have hK_eq : ∀ K : Set X, IsCompact K → μ.toMeasure K = ν.toMeasure K := fun K hKc ↦
    le_antisymm (hclosed μ ν h K hKc.isClosed)
      (hclosed ν μ ((kantorovichEDist_comm ν μ).trans h) K hKc.isClosed)
  ext s hs
  have := μ.innerRegular
  have := ν.innerRegular
  rw [MeasurableSet.measure_eq_iSup_isCompact_of_ne_top hs (μ.measure_ne_top s),
    MeasurableSet.measure_eq_iSup_isCompact_of_ne_top hs (ν.measure_ne_top s)]
  refine iSup_congr fun K ↦ iSup_congr fun _ ↦ iSup_congr fun hKc ↦ hK_eq K hKc

/-- On a 1-bounded metric space, the extended Kantorovich distance is at most `1`. -/
theorem kantorovichEDist_le_one [Metric.IsOneBoundedMetric X] (μ ν : RadonProbMeasure X) :
    kantorovichEDist μ ν ≤ 1 := by
  let _ : MeasurableSpace (X × X) := borel (X × X)
  let ω := RadonCoupling.prod μ ν
  refine (kantorovichEDist_le_lintegral ω).trans ?_
  calc ∫⁻ p : X × X, edist p.1 p.2 ∂ω.toRadon.toMeasure
      ≤ ∫⁻ _ : X × X, (1 : ℝ≥0∞) ∂ω.toRadon.toMeasure :=
        lintegral_mono fun p ↦ Metric.IsOneBoundedMetric.edist_le_one p.1 p.2
    _ = 1 := by
        rw [lintegral_const, ω.toRadon.measure_univ, mul_one]

/-- On a 1-bounded metric space, the extended Kantorovich distance is always finite. -/
theorem kantorovichEDist_ne_top [Metric.IsOneBoundedMetric X] (μ ν : RadonProbMeasure X) :
    kantorovichEDist μ ν ≠ ⊤ :=
  ((kantorovichEDist_le_one μ ν).trans_lt ENNReal.one_lt_top).ne

private theorem isProbabilityMeasure_cast_prod_rk {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @IsProbabilityMeasure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)) π) :
    @IsProbabilityMeasure (S × S) m (hprod ▸ π) := by
  cases hprod
  exact hπ

private theorem innerRegular_cast_prod_rk {S : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S))
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S)))
    (hπ : @Measure.InnerRegularCompactLTTop (S × S)
      (@Prod.instMeasurableSpace S S (borel S) (borel S)) _ π) :
    @Measure.InnerRegularCompactLTTop (S × S) m _ (hprod ▸ π) := by
  cases hprod
  exact hπ

private theorem map_cast_prod_rk {S : Type*} {β : Type*} [TopologicalSpace S]
    (m : MeasurableSpace (S × S)) (mb : MeasurableSpace β)
    (hprod : (@Prod.instMeasurableSpace S S (borel S) (borel S)) = m)
    (f : S × S → β)
    (π : @Measure (S × S) (@Prod.instMeasurableSpace S S (borel S) (borel S))) :
    @Measure.map (S × S) β m mb f (hprod ▸ π) =
      @Measure.map (S × S) β (@Prod.instMeasurableSpace S S (borel S) (borel S)) mb f π := by
  cases hprod
  rfl

/-- Attainment of an optimal Radon coupling on any complete metric space. -/
theorem exists_optimal_radonCoupling [CompleteSpace X] (μ ν : RadonProbMeasure X) :
    ∃ ω : RadonCoupling μ ν,
      @lintegral (X × X) (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ edist p.1 p.2) =
        kantorovichEDist μ ν := by
  let _ : MeasurableSpace X := borel X
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace X := ⟨rfl⟩
  have : BorelSpace (X × X) := ⟨rfl⟩
  let μs : ℕ → RadonProbMeasure X := fun n ↦ if n = 0 then μ else ν
  obtain ⟨S, -, hSsep, -, hSnull⟩ := exists_isSigmaCompact_support_countable μs
  let Z : Set X := closure S
  have hZc : IsClosed Z := isClosed_closure
  have hZsep : TopologicalSpace.IsSeparable Z := hSsep.closure
  have hZmeas : MeasurableSet Z := hZc.measurableSet
  have hμZ : μ.toMeasure Zᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr subset_closure) (hSnull 0)
  have hνZ : ν.toMeasure Zᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr subset_closure) (hSnull 1)
  have : CompleteSpace Z := hZc.completeSpace_coe
  have : SecondCountableTopology Z := hZsep.secondCountableTopology
  have : PolishSpace Z := inferInstance
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  have hprod : (@Prod.instMeasurableSpace Z Z (borel Z) (borel Z)) = borel (Z × Z) :=
    (Prod.borelSpace (α := Z) (β := Z)).measurable_eq
  have : IsProbabilityMeasure (μ.comapMeasure Z) := μ.isProbabilityMeasure_comapMeasure hZmeas hμZ
  have : IsProbabilityMeasure (ν.comapMeasure Z) := ν.isProbabilityMeasure_comapMeasure hZmeas hνZ
  obtain ⟨π, hπ⟩ :=
    TauCeti.exists_isOptimalCoupling_edist (μ.comapMeasure Z) (ν.comapMeasure Z)
  have hπ_prob : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hπ_reg : Measure.InnerRegularCompactLTTop π := inferInstance
  let πRadon : RadonProbMeasure (Z × Z) :=
    ⟨hprod ▸ π,
      isProbabilityMeasure_cast_prod_rk (borel (Z × Z)) hprod π hπ_prob,
      innerRegular_cast_prod_rk (borel (Z × Z)) hprod π hπ_reg⟩
  let ι : Z × Z → X × X := Prod.map Subtype.val Subtype.val
  have hι : Continuous ι := continuous_subtype_val.prodMap continuous_subtype_val
  let ω : RadonCoupling μ ν :=
    { toRadon := πRadon.map ι hι
      fst_eq := by
        let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
        have : BorelSpace (Z × Z) := ⟨rfl⟩
        rw [RadonProbMeasure.toMeasure_map]
        change Measure.map Prod.fst (Measure.map ι πRadon.toMeasure) = μ.toMeasure
        rw [Measure.map_map continuous_fst.measurable hι.measurable,
          show (Prod.fst ∘ ι : Z × Z → X) = Subtype.val ∘ Prod.fst from rfl,
          ← Measure.map_map continuous_subtype_val.measurable continuous_fst.measurable]
        have hfst : @Measure.map (Z × Z) Z (borel (Z × Z)) (borel Z) Prod.fst πRadon.toMeasure =
            μ.comapMeasure Z := by
          change @Measure.map (Z × Z) Z (borel (Z × Z)) (borel Z) Prod.fst (hprod ▸ π) =
            μ.comapMeasure Z
          rw [map_cast_prod_rk (borel (Z × Z)) (borel Z) hprod Prod.fst π]
          exact hπ.toIsCoupling.fst_eq
        rw [hfst]
        exact μ.map_val_comapMeasure hZmeas hμZ
      snd_eq := by
        let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
        have : BorelSpace (Z × Z) := ⟨rfl⟩
        rw [RadonProbMeasure.toMeasure_map]
        change Measure.map Prod.snd (Measure.map ι πRadon.toMeasure) = ν.toMeasure
        rw [Measure.map_map continuous_snd.measurable hι.measurable,
          show (Prod.snd ∘ ι : Z × Z → X) = Subtype.val ∘ Prod.snd from rfl,
          ← Measure.map_map continuous_subtype_val.measurable continuous_snd.measurable]
        have hsnd : @Measure.map (Z × Z) Z (borel (Z × Z)) (borel Z) Prod.snd πRadon.toMeasure =
            ν.comapMeasure Z := by
          change @Measure.map (Z × Z) Z (borel (Z × Z)) (borel Z) Prod.snd (hprod ▸ π) =
            ν.comapMeasure Z
          rw [map_cast_prod_rk (borel (Z × Z)) (borel Z) hprod Prod.snd π]
          exact hπ.toIsCoupling.snd_eq
        rw [hsnd]
        exact ν.map_val_comapMeasure hZmeas hνZ }
  refine ⟨ω, ?_⟩
  rw [kantorovichEDist_eq_wassersteinEDist_comap μ ν hZc hZsep hμZ hνZ,
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, ← hπ.lintegral_eq]
  have hωm : ω.toRadon.toMeasure =
      @Measure.map (Z × Z) (X × X) (borel (Z × Z)) (borel (X × X)) ι (hprod ▸ π) := by
    change (πRadon.map ι hι).toMeasure = _
    rw [RadonProbMeasure.toMeasure_map]
  rw [hωm]
  change @lintegral (X × X) (borel (X × X))
    (@Measure.map (Z × Z) (X × X) (borel (Z × Z)) (borel (X × X)) ι (hprod ▸ π))
    (fun p ↦ edist p.1 p.2) = _
  rw [map_cast_prod_rk (borel (Z × Z)) (borel (X × X)) hprod ι π]
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have : BorelSpace (Z × Z) := ⟨rfl⟩
  exact lintegral_map_cast_prod (borel (Z × Z)) (borel (X × X)) hprod π ι hι.measurable
    (fun p : X × X ↦ edist p.1 p.2) continuous_edist.measurable

/-- The real-valued Kantorovich distance between two Radon probability measures. -/
noncomputable def kantorovichDist (μ ν : RadonProbMeasure X) : ℝ :=
  (kantorovichEDist μ ν).toReal

theorem kantorovichDist_def (μ ν : RadonProbMeasure X) :
    kantorovichDist μ ν = (kantorovichEDist μ ν).toReal := by rfl

private theorem integral_dist_eq_toReal_lintegral
    (ρ : RadonProbMeasure (X × X)) :
    @integral (X × X) ℝ _ _ (borel (X × X)) ρ.toMeasure (fun p ↦ dist p.1 p.2) =
      (@lintegral (X × X) (borel (X × X)) ρ.toMeasure (fun p ↦ edist p.1 p.2)).toReal := by
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have : BorelSpace (X × X) := ⟨rfl⟩
  have := ρ.isProbabilityMeasure
  have hmeas : Measurable (fun p : X × X ↦ dist p.1 p.2) := continuous_dist.measurable
  have hEq : (fun p : X × X ↦ edist p.1 p.2) = fun p ↦ ENNReal.ofReal (dist p.1 p.2) := by
    ext p; exact edist_dist p.1 p.2
  rw [hEq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦ dist_nonneg)
    hmeas.aestronglyMeasurable]

/-- For any Radon coupling on a 1-bounded metric space, `kantorovichDist` is bounded above by
the Bochner integral of `dist`. -/
theorem kantorovichDist_le_integral [Metric.IsOneBoundedMetric X] {μ ν : RadonProbMeasure X}
    (ω : RadonCoupling μ ν) :
    kantorovichDist μ ν ≤
      @integral (X × X) ℝ _ _ (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ dist p.1 p.2) := by
  let _ : MeasurableSpace (X × X) := borel (X × X)
  rw [kantorovichDist_def, integral_dist_eq_toReal_lintegral ω.toRadon]
  have hfin : ∫⁻ p : X × X, edist p.1 p.2 ∂ω.toRadon.toMeasure ≠ ⊤ := by
    have hle : ∫⁻ p : X × X, edist p.1 p.2 ∂ω.toRadon.toMeasure ≤ 1 := by
      calc ∫⁻ p : X × X, edist p.1 p.2 ∂ω.toRadon.toMeasure
          ≤ ∫⁻ _ : X × X, (1 : ℝ≥0∞) ∂ω.toRadon.toMeasure :=
            lintegral_mono fun p ↦ Metric.IsOneBoundedMetric.edist_le_one p.1 p.2
        _ = 1 := by
            rw [lintegral_const, ω.toRadon.measure_univ, mul_one]
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  exact ENNReal.toReal_mono hfin (kantorovichEDist_le_lintegral ω)

/-! ### Complete 1-Bounded Metric Space Structure -/

noncomputable instance instMetricSpace [Metric.IsOneBoundedMetric X] :
    MetricSpace (RadonProbMeasure X) where
  dist := kantorovichDist
  dist_self μ := by simp [kantorovichDist_def]
  dist_comm μ ν := by simp [kantorovichDist_def, kantorovichEDist_comm]
  dist_triangle μ ν ρ := by
    simp only [kantorovichDist_def]
    calc (kantorovichEDist μ ρ).toReal
        ≤ (kantorovichEDist μ ν + kantorovichEDist ν ρ).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
            ⟨kantorovichEDist_ne_top μ ν, kantorovichEDist_ne_top ν ρ⟩)
            (kantorovichEDist_triangle μ ν ρ)
      _ = (kantorovichEDist μ ν).toReal + (kantorovichEDist ν ρ).toReal :=
          ENNReal.toReal_add (kantorovichEDist_ne_top μ ν) (kantorovichEDist_ne_top ν ρ)
  edist := kantorovichEDist
  edist_dist μ ν := by
    simp [kantorovichDist_def, ENNReal.ofReal_toReal (kantorovichEDist_ne_top μ ν)]
  eq_of_dist_eq_zero {μ ν} h := by
    rw [kantorovichDist_def, ENNReal.toReal_eq_zero_iff] at h
    rcases h with h0 | htop
    · exact eq_of_kantorovichEDist_eq_zero h0
    · exact absurd htop (kantorovichEDist_ne_top μ ν)

theorem dist_def [Metric.IsOneBoundedMetric X] (μ ν : RadonProbMeasure X) :
    dist μ ν = kantorovichDist μ ν := by rfl

theorem edist_def [Metric.IsOneBoundedMetric X] (μ ν : RadonProbMeasure X) :
    edist μ ν = kantorovichEDist μ ν := by rfl

theorem dist_le_integral [Metric.IsOneBoundedMetric X] {μ ν : RadonProbMeasure X}
    (ω : RadonCoupling μ ν) :
    dist μ ν ≤
      @integral (X × X) ℝ _ _ (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ dist p.1 p.2) :=
  kantorovichDist_le_integral ω

/-- Bochner-integral attainment of the Kantorovich distance on complete 1-bounded metric spaces. -/
theorem exists_optimal_radonCoupling_dist [Metric.IsOneBoundedMetric X] [CompleteSpace X]
    (μ ν : RadonProbMeasure X) :
    ∃ ω : RadonCoupling μ ν,
      @integral (X × X) ℝ _ _ (borel (X × X)) ω.toRadon.toMeasure (fun p ↦ dist p.1 p.2) =
        dist μ ν := by
  obtain ⟨ω, hω⟩ := exists_optimal_radonCoupling μ ν
  refine ⟨ω, ?_⟩
  rw [integral_dist_eq_toReal_lintegral ω.toRadon, hω, dist_def, kantorovichDist_def]

instance instIsOneBoundedMetric [Metric.IsOneBoundedMetric X] :
    Metric.IsOneBoundedMetric (RadonProbMeasure X) where
  dist_le_one μ ν := by
    rw [dist_def, kantorovichDist_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (kantorovichEDist_le_one μ ν)).trans_eq
      ENNReal.toReal_one

instance instCompleteSpace [Metric.IsOneBoundedMetric X] [CompleteSpace X] :
    CompleteSpace (RadonProbMeasure X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨Z, hZc, hZsep, -, hZnull⟩ := exists_isClosed_isSeparable_support_countable u
  have hZmeas : MeasurableSet Z := hZc.measurableSet
  have : CompleteSpace Z := hZc.completeSpace_coe
  have : SecondCountableTopology Z := hZsep.secondCountableTopology
  have : PolishSpace Z := inferInstance
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let v : ℕ → TauCeti.WassersteinSpace 1 Z := fun n ↦ (u n).comapWasserstein hZc (hZnull n)
  have hdist_uv : ∀ m n, dist (v m) (v n) = dist (u m) (u n) := fun m n ↦ by
    rw [TauCeti.WassersteinSpace.dist_def, coe_comapWasserstein, coe_comapWasserstein,
      dist_def, kantorovichDist_def,
      kantorovichEDist_eq_wassersteinEDist_comap (u m) (u n) hZc hZsep (hZnull m) (hZnull n)]
  have hv_cauchy : CauchySeq v :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [hdist_uv]; exact hN m hm n hn⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  let wMeas : Measure Z := (w : ProbabilityMeasure Z).toMeasure
  have hw_prob : IsProbabilityMeasure wMeas := (w : ProbabilityMeasure Z).prop
  have hw_reg : Measure.InnerRegularCompactLTTop wMeas := inferInstance
  let μ : RadonProbMeasure X := ofSubtypeMeasure wMeas
  have hμZ : μ.toMeasure Zᶜ = 0 := ofSubtypeMeasure_compl_eq_zero hZmeas wMeas
  have hμ_comap : μ.comapMeasure Z = wMeas := comapMeasure_ofSubtypeMeasure hZmeas wMeas
  refine ⟨μ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdn : dist (u n) μ = dist (v n) w := by
    rw [dist_def, kantorovichDist_def,
      kantorovichEDist_eq_wassersteinEDist_comap (u n) μ hZc hZsep (hZnull n) hμZ,
      hμ_comap, TauCeti.WassersteinSpace.dist_def, coe_comapWasserstein]
  rw [hdn]
  exact hN n hn

/-! ### Functorial Pushforward and Dirac Isometry -/

/-- Pushing forward along a non-expansive map does not increase the extended Kantorovich
distance. -/
theorem kantorovichEDist_map_le (f : Metric.NonExpansiveMap X Y) (μ ν : RadonProbMeasure X) :
    kantorovichEDist (μ.map f f.continuous) (ν.map f f.continuous) ≤ kantorovichEDist μ ν := by
  refine le_kantorovichEDist fun ω ↦ ?_
  refine (kantorovichEDist_le_lintegral (ω.map f f.continuous)).trans ?_
  let _ : MeasurableSpace (X × X) := borel (X × X)
  let _ : MeasurableSpace (Y × Y) := borel (Y × Y)
  have : BorelSpace (X × X) := ⟨rfl⟩
  have : BorelSpace (Y × Y) := ⟨rfl⟩
  have hfprod : Measurable (Prod.map (f : X → Y) f) :=
    (f.continuous.prodMap f.continuous).measurable
  rw [RadonCoupling.toRadon_map, RadonProbMeasure.toMeasure_map]
  change ∫⁻ p : Y × Y, edist p.1 p.2
      ∂(Measure.map (Prod.map f f) ω.toRadon.toMeasure) ≤ _
  rw [MeasureTheory.lintegral_map continuous_edist.measurable hfprod]
  exact lintegral_mono fun p ↦ f.edist_le p.1 p.2

/-- Pushing forward along a non-expansive map is non-expansive for the Kantorovich distance. -/
theorem dist_map_le [Metric.IsOneBoundedMetric X] [Metric.IsOneBoundedMetric Y]
    (f : Metric.NonExpansiveMap X Y) (μ ν : RadonProbMeasure X) :
    dist (μ.map f f.continuous) (ν.map f f.continuous) ≤ dist μ ν := by
  rw [dist_def, dist_def, kantorovichDist_def, kantorovichDist_def]
  exact ENNReal.toReal_mono (kantorovichEDist_ne_top μ ν) (kantorovichEDist_map_le f μ ν)

/-- Functorial pushforward on Radon probability spaces as a `Metric.NonExpansiveMap`. -/
noncomputable def mapNonExpansive [Metric.IsOneBoundedMetric X] [Metric.IsOneBoundedMetric Y]
    (f : Metric.NonExpansiveMap X Y) :
    Metric.NonExpansiveMap (RadonProbMeasure X) (RadonProbMeasure Y) :=
  Metric.NonExpansiveMap.ofDistLe (fun μ ↦ μ.map f f.continuous) (dist_map_le f)

theorem mapNonExpansive_def [Metric.IsOneBoundedMetric X] [Metric.IsOneBoundedMetric Y]
    (f : Metric.NonExpansiveMap X Y) :
    mapNonExpansive f =
      Metric.NonExpansiveMap.ofDistLe (fun μ ↦ μ.map f f.continuous) (dist_map_le f) := by
  rfl

@[simp, grind =]
theorem mapNonExpansive_apply [Metric.IsOneBoundedMetric X] [Metric.IsOneBoundedMetric Y]
    (f : Metric.NonExpansiveMap X Y) (μ : RadonProbMeasure X) :
    mapNonExpansive f μ = μ.map f f.continuous := by rfl

/-- The extended Kantorovich distance between Dirac measures equals the ground extended distance. -/
theorem kantorovichEDist_dirac_dirac (x y : X) :
    kantorovichEDist (dirac x) (dirac y) = edist x y := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let Z : Set X := {x, y}
  have hZfin : Z.Finite := ({x, y} : Set X).toFinite
  have hZc : IsClosed Z := hZfin.isClosed
  have hZsep : TopologicalSpace.IsSeparable Z := hZfin.countable.isSeparable
  have hμZ : (dirac x).toMeasure Zᶜ = 0 := by
    rw [toMeasure_dirac, Measure.dirac_apply' _ hZc.measurableSet.compl]
    simp [Z]
  have hνZ : (dirac y).toMeasure Zᶜ = 0 := by
    rw [toMeasure_dirac, Measure.dirac_apply' _ hZc.measurableSet.compl]
    simp [Z]
  rw [kantorovichEDist_eq_wassersteinEDist_comap (dirac x) (dirac y) hZc hZsep hμZ hνZ]
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let x' : Z := ⟨x, by simp [Z]⟩
  let y' : Z := ⟨y, by simp [Z]⟩
  have hZmeas : @MeasurableSet X (borel X) Z := hZc.measurableSet
  have hcx : (dirac x).comapMeasure Z = Measure.dirac x' := by
    have hemb := measurableEmbedding_subtypeVal hZmeas
    ext U hU
    rw [comapMeasure_def,
      Measure.comap_apply Subtype.val Subtype.val_injective
        hemb.measurableSet_image' _ hU,
      toMeasure_dirac,
      Measure.dirac_apply' x (hemb.measurableSet_image' hU),
      Measure.dirac_apply' x' hU]
    by_cases hx' : x' ∈ U
    · have hx : x ∈ Subtype.val '' U := ⟨x', hx', rfl⟩
      simp [hx, hx']
    · have hx : x ∉ Subtype.val '' U := by
        rintro ⟨z, hz, hzx⟩
        have hzx' : z = x' := Subtype.ext hzx
        exact hx' (hzx' ▸ hz)
      simp [hx, hx']
  have hcy : (dirac y).comapMeasure Z = Measure.dirac y' := by
    have hemb := measurableEmbedding_subtypeVal hZmeas
    ext U hU
    rw [comapMeasure_def,
      Measure.comap_apply Subtype.val Subtype.val_injective
        hemb.measurableSet_image' _ hU,
      toMeasure_dirac,
      Measure.dirac_apply' y (hemb.measurableSet_image' hU),
      Measure.dirac_apply' y' hU]
    by_cases hy' : y' ∈ U
    · have hy : y ∈ Subtype.val '' U := ⟨y', hy', rfl⟩
      simp [hy, hy']
    · have hy : y ∉ Subtype.val '' U := by
        rintro ⟨z, hz, hzy⟩
        have hzy' : z = y' := Subtype.ext hzy
        exact hy' (hzy' ▸ hz)
      simp [hy, hy']
  rw [hcx, hcy, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x' y']
  rfl

/-- The Kantorovich distance between Dirac measures equals the ground distance. -/
theorem dist_dirac_dirac [Metric.IsOneBoundedMetric X] (x y : X) :
    dist (dirac x) (dirac y) = dist x y := by
  rw [dist_def, kantorovichDist_def, kantorovichEDist_dirac_dirac, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- The Dirac embedding `x ↦ dirac x` is an isometric embedding into `RadonProbMeasure X`. -/
theorem isometry_dirac [Metric.IsOneBoundedMetric X] :
    Isometry (dirac : X → RadonProbMeasure X) :=
  Isometry.of_dist_eq dist_dirac_dirac

/-- The Dirac embedding as a `Metric.NonExpansiveMap`. -/
noncomputable def diracNonExpansive [Metric.IsOneBoundedMetric X] :
    Metric.NonExpansiveMap X (RadonProbMeasure X) :=
  Metric.NonExpansiveMap.ofDistLe dirac fun x y ↦ (dist_dirac_dirac x y).le

theorem diracNonExpansive_def [Metric.IsOneBoundedMetric X] :
    diracNonExpansive =
      Metric.NonExpansiveMap.ofDistLe (dirac : X → RadonProbMeasure X)
        fun x y ↦ (dist_dirac_dirac x y).le := by
  rfl

@[simp, grind =]
theorem diracNonExpansive_apply [Metric.IsOneBoundedMetric X] (x : X) :
    diracNonExpansive x = dirac x := by rfl

/-- Non-degenerate witness: distinct Dirac masses on `Metric.BoundedDiscrete Bool` are at
Kantorovich distance `1`. -/
theorem dist_dirac_bool :
    dist (dirac (⟨true⟩ : Metric.BoundedDiscrete Bool))
      (dirac (⟨false⟩ : Metric.BoundedDiscrete Bool)) = 1 := by
  rw [dist_dirac_dirac, Metric.BoundedDiscrete.dist_of_ne]
  intro h
  cases h

end RadonProbMeasure

end MeasureTheory

/-! ### Kantorovich Probability Functor on `BoundedCompleteMetricCat` -/

namespace CategoryTheory.BoundedCompleteMetricCat

open MeasureTheory

/-- Object action of the Radon Kantorovich probability functor on `BoundedCompleteMetricCat`. -/
@[reducible, expose]
noncomputable def radonProbObj (X : BoundedCompleteMetricCat.{u}) :
    BoundedCompleteMetricCat.{u} :=
  of (RadonProbMeasure X)

theorem radonProbObj_def (X : BoundedCompleteMetricCat.{u}) :
    radonProbObj X = of (RadonProbMeasure X) := by rfl

/-- Morphism action of the Radon Kantorovich probability functor on `BoundedCompleteMetricCat`. -/
noncomputable def radonProbMap {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    radonProbObj X ⟶ radonProbObj Y :=
  ⟨RadonProbMeasure.mapNonExpansive f.hom'⟩

theorem radonProbMap_def {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    radonProbMap f = ⟨RadonProbMeasure.mapNonExpansive f.hom'⟩ := by rfl

@[simp, grind =]
theorem radonProbMap_apply {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y)
    (μ : RadonProbMeasure X) :
    radonProbMap f μ = μ.map f.hom' f.hom'.continuous := by rfl

/-- The Radon Kantorovich probability endofunctor on `BoundedCompleteMetricCat`. -/
@[reducible, expose]
noncomputable def radonProbFunctor :
    BoundedCompleteMetricCat.{u} ⥤ BoundedCompleteMetricCat.{u} where
  obj := radonProbObj
  map f := radonProbMap f
  map_id X := by
    refine hom_ext fun μ ↦ ?_
    change μ.map id continuous_id = μ
    exact RadonProbMeasure.map_id μ
  map_comp f g := by
    refine hom_ext fun μ ↦ ?_
    change μ.map (g.hom' ∘ f.hom') (g.hom'.continuous.comp f.hom'.continuous) =
      (μ.map f.hom' f.hom'.continuous).map g.hom' g.hom'.continuous
    exact (RadonProbMeasure.map_comp g.hom' g.hom'.continuous f.hom' f.hom'.continuous μ).symm

theorem radonProbFunctor_def :
    radonProbFunctor.{u} =
      { obj := radonProbObj
        map := fun f ↦ radonProbMap f
        map_id := fun X ↦ by
          refine hom_ext fun μ ↦ ?_
          change μ.map id continuous_id = μ
          exact RadonProbMeasure.map_id μ
        map_comp := fun f g ↦ by
          refine hom_ext fun μ ↦ ?_
          change μ.map (g.hom' ∘ f.hom') (g.hom'.continuous.comp f.hom'.continuous) =
            (μ.map f.hom' f.hom'.continuous).map g.hom' g.hom'.continuous
          exact (RadonProbMeasure.map_comp g.hom' g.hom'.continuous f.hom'
            f.hom'.continuous μ).symm } := by
  rfl

theorem radonProbFunctor_obj (X : BoundedCompleteMetricCat.{u}) :
    radonProbFunctor.obj X = radonProbObj X := by rfl

@[simp, grind =]
theorem radonProbFunctor_map {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    radonProbFunctor.map f = radonProbMap f := by rfl

/-- The Dirac unit morphism `X ⟶ radonProbObj X` in `BoundedCompleteMetricCat`. -/
noncomputable def radonDirac (X : BoundedCompleteMetricCat.{u}) : X ⟶ radonProbObj X :=
  ⟨RadonProbMeasure.diracNonExpansive⟩

theorem radonDirac_def (X : BoundedCompleteMetricCat.{u}) :
    radonDirac X = ⟨RadonProbMeasure.diracNonExpansive⟩ := by rfl

@[simp, grind =]
theorem radonDirac_apply (X : BoundedCompleteMetricCat.{u}) (x : X) :
    radonDirac X x = RadonProbMeasure.dirac x := by rfl

/-- Naturality of the Dirac unit morphism with respect to non-expansive maps. -/
theorem radonDirac_naturality {X Y : BoundedCompleteMetricCat.{u}} (f : X ⟶ Y) :
    f ≫ radonDirac Y = radonDirac X ≫ radonProbMap f := by
  refine hom_ext fun x ↦ ?_
  change RadonProbMeasure.dirac (f x) = (RadonProbMeasure.dirac x).map f.hom' f.hom'.continuous
  exact (RadonProbMeasure.map_dirac f.hom' f.hom'.continuous x).symm

/-- The Dirac unit as a natural transformation `𝟭 _ ⟶ radonProbFunctor`. -/
noncomputable def radonDiracNatTrans :
    𝟭 BoundedCompleteMetricCat.{u} ⟶ radonProbFunctor.{u} where
  app := radonDirac
  naturality _ _ f := radonDirac_naturality f

theorem radonDiracNatTrans_def :
    radonDiracNatTrans.{u} =
      { app := radonDirac
        naturality := fun _ _ f ↦ radonDirac_naturality f } := by
  rfl

@[simp, grind =]
theorem radonDiracNatTrans_app (X : BoundedCompleteMetricCat.{u}) :
    radonDiracNatTrans.app X = radonDirac X := by rfl

end CategoryTheory.BoundedCompleteMetricCat
