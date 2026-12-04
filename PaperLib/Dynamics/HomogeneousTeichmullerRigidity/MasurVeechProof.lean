module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AffineStratum
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ParabolicDisintegration

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.GeodesicLeafDecay
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.GeodesicMixingBridge
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodFormStokes
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TranslationAreaMeasure

/-!
# Proof of the Masur–Veech Geodesic Strong Mixing Theorem

Complete proof under standard Lean axioms of the Masur–Veech geodesic strong mixing theorem on any
canonical Abelian
differential stratum `Dynamics.IsAbelianStratum g κ A`:

1. `Dynamics.ergodicSMul_sl2_masurVeech`: combines Poincaré geodesic recurrence
   (`Dynamics.ae_forward_geodesicRecurrent`), full-support local Lebesgue equivalence
   (`Dynamics.map_chart_homogeneousConeMeasure_eq_smul_volume`), `ℚ`-linear independence of a.e.
   real periods (`Dynamics.ae_linearIndependent_real`), simultaneous local `SL(2, ℝ) × ℝ>0`
   chart linearity (`Dynamics.local_sl2_posReal_chart_eq`), two-sided observable decay along
   equal-area stable leaves (`Dynamics.one_sided_observable_decay`), and the Hopf–Cone–Fubini
   reduction (`Dynamics.ergodicSMul_sl2_of_stableLeaf_birkhoff_eq`) to prove
   `ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν`.
2. `Dynamics.masurVeech_geodesicFlow_strongMixing_proof`: deduces
   `Dynamics.IsStrongMixingFlow` for the Teichmüller geodesic flow via the weak-limit Mautner
   bridge (`Dynamics.isStrongMixingFlow_sl2Geodesic_of_ergodicSMul`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold MatrixGroups NNReal

namespace Dynamics

section MasurVeechHelpers

private lemma ae_volume_of_ae_chart {d : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {e : OpenPartialHomeomorph X (PeriodSpace d)}
    {U : Set X} {C : ℝ≥0∞} (hU_open : IsOpen U) (hU_sub : U ⊆ e.source) (hC0 : C ≠ 0)
    (hmap : Measure.map e (μ.restrict U) =
      C • (volume : Measure (PeriodSpace d)).restrict (e '' U))
    {P : X → Prop} (h : ∀ᵐ x ∂μ.restrict U, P x) :
    ∀ᵐ z ∂(volume : Measure (PeriodSpace d)).restrict (e '' U), P (e.symm z) := by
  have he_aem : AEMeasurable e (μ.restrict U) :=
    (e.continuousOn.mono hU_sub).aemeasurable hU_open.measurableSet
  have himg_open : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU_open hU_sub
  have himg_sub : e '' U ⊆ e.target := (Set.image_mono hU_sub).trans e.mapsTo.image_subset
  obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let f : (e '' U) → X := fun z ↦ e.symm z.1
  have hf_meas : Measurable f := (e.continuousOn_symm.mono himg_sub).domRestrict.measurable
  let N : Set (PeriodSpace d) := Subtype.val '' (f ⁻¹' (M ∩ U))
  have hN_meas : MeasurableSet N :=
    himg_open.measurableSet.subtype_image (hf_meas (hM_meas.inter hU_open.measurableSet))
  have hN_sub : N ⊆ e '' U := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hpre_N : e ⁻¹' N ∩ U ⊆ M ∩ U := by
    rintro y ⟨⟨z, hzM, hzy⟩, hyU⟩
    have hsymm : e.symm (e y) ∈ M ∩ U := hzy ▸ hzM
    rwa [e.left_inv (hU_sub hyU)] at hsymm
  have hvol_N : (volume : Measure (PeriodSpace d)).restrict (e '' U) N = 0 := by
    have hmul0 : C * (volume : Measure (PeriodSpace d)).restrict (e '' U) N = 0 := by
      rw [← smul_eq_mul, ← smul_apply, ← hmap,
        Measure.map_apply_of_aemeasurable he_aem hN_meas,
        Measure.restrict_apply' hU_open.measurableSet]
      exact measure_mono_null hpre_N
        (by rwa [Measure.restrict_apply' hU_open.measurableSet] at hM_zero)
    exact (mul_eq_zero.mp hmul0).resolve_left hC0
  refine ae_iff.mpr ?_
  rw [Measure.restrict_apply' himg_open.measurableSet]
  refine measure_mono_null (fun z ⟨hz, hzU⟩ ↦ ?_)
    (by rwa [Measure.restrict_apply hN_meas, Set.inter_eq_left.mpr hN_sub] at hvol_N)
  obtain ⟨y, hyU, rfl⟩ := hzU
  have hy_notP : ¬ P y := by
    have hz' : ¬ P (e.symm (e y)) := hz
    rwa [e.left_inv (hU_sub hyU)] at hz'
  refine ⟨⟨e y, y, hyU, rfl⟩, ?_, rfl⟩
  change e.symm (e y) ∈ M ∩ U
  rw [e.left_inv (hU_sub hyU)]
  exact ⟨hM_sub hy_notP, hyU⟩

private lemma flatArea_eq_of_isMarkedDiffeoEquiv {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    {α₁ α₂ : TranslationStructure S₀ p₀ κ} (h : α₁.IsMarkedDiffeoEquiv α₂) :
    flatArea α₁ = flatArea α₂ := by
  obtain ⟨f, _, hfω⟩ := (TranslationStructure.isMarkedDiffeoEquiv_iff).mp h
  exact (flatArea_eq_of_diffeo f hfω).symm

private lemma flatArea_smul_sl2_posReal {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
    [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
    {X : Type*} [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {α : X → TranslationStructure S₀ p₀ κ}
    (hsl2 : ∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy B.1 β ∧ (α (B • x)).IsMarkedDiffeoEquiv β)
    (hpos : ∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
      (α (r • x)).IsMarkedDiffeoEquiv β)
    (B : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) (x : X) :
    flatArea (α (B • (r • x))) = (r : ℝ) ^ 2 * flatArea (α x) := by
  obtain ⟨β₁, hdef₁, heq₁⟩ := hpos r x
  obtain ⟨β₂, hdef₂, heq₂⟩ := hsl2 B (r • x)
  have hdet_r : (((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) = (r : ℝ) ^ 2 := by
    simp [sq]
  have hdet_r_pos : 0 < (((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) := by
    rw [hdet_r]; exact sq_pos_of_pos r.2
  have hdet_B_pos : 0 < B.1.det := by rw [B.prop]; exact one_pos
  calc flatArea (α (B • (r • x)))
      = flatArea β₂ := flatArea_eq_of_isMarkedDiffeoEquiv heq₂
    _ = B.1.det * flatArea (α (r • x)) := flatArea_of_linearDeform hdet_B_pos hdef₂
    _ = flatArea (α (r • x)) := by rw [B.prop, one_mul]
    _ = flatArea β₁ := flatArea_eq_of_isMarkedDiffeoEquiv heq₁
    _ = (((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) * flatArea (α x) :=
        flatArea_of_linearDeform hdet_r_pos hdef₁
    _ = (r : ℝ) ^ 2 * flatArea (α x) := by rw [hdet_r]

end MasurVeechHelpers

section MasurVeechMain

/-- **Masur–Veech $\mathrm{SL}_2(\mathbb{R})$-ergodicity**: on any canonical Abelian differential
stratum `IsAbelianStratum g κ A`, every full-support affine invariant probability measure `ν` on
`unitAreaLocus A` is $\mathrm{SL}_2(\mathbb{R})$-ergodic. -/
theorem ergodicSMul_sl2_masurVeech (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (ν : Measure (unitAreaLocus A)) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    IsAffineInvariantMeasure (abelianPeriodDim g m) A ν →
    ν.support = Set.univ →
    ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν := by
  let d : ℕ := abelianPeriodDim g m
  have hadm : IsAdmissibleAbelianStratum g κ := hS.admissible
  have hd : 1 ≤ d := by
    dsimp only [d]; rw [abelianPeriodDim_def]; have := hadm.1; have := hadm.2.1; omega
  let _ : IsIntegralPeriodManifold d X A := hS.periodManifold
  let _ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  let _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  let _ : ContinuousSMul {r : ℝ // 0 < r} X :=
    hS.periodManifold.isQuadraticConeScaling.continuousSMul
  let _ : ConnectedSpace (unitAreaLocus A) := hS.connected_unitArea
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  dsimp only
  intro hν hsupp
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have _ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.smulInvariantMeasure_sl2
  obtain ⟨S₀, _, _, _, _, _, _, p₀, α, hp₀, _, hsl2, hpos, hcharts_raw, _⟩ := hS.surfaceModel
  have hcharts : ∀ e ∈ atlas (PeriodSpace d) X, ∀ x₀ ∈ e.source,
      ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
        (γ : Fin d → (ℝ → S₀)),
        IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
        (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
        (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧
          γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
        ∀ (y : U) (j : Fin d),
          periodSpaceToComplex d (e y) j = (β y).pathPeriod (γ j) := by
    intro e he x₀ hx₀
    obtain ⟨U, β, γ, _, hUo, hx₀U, hUs, hβc, hβe, hγ, hper⟩ := hcharts_raw e he x₀ hx₀
    exact ⟨U, β, γ, hUo, hx₀U, hUs, hβc, hβe, hγ, fun y j ↦ (hper y).1 j⟩
  -- Forward geodesic recurrence holds a.e. on the radial cone
  let Rec : Set X := {x | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
    Tendsto (fun k ↦ sl2Geodesic (t k) • x) atTop (𝓝 x)}
  have hRec_smul_pos : ∀ (r : {r : ℝ // 0 < r}) (x : X), x ∈ Rec → r • x ∈ Rec := by
    rintro r x ⟨t, ht_top, ht_ret⟩
    refine ⟨t, ht_top, ?_⟩
    have hcont := (continuous_const_smul r).tendsto x
    simpa only [Function.comp_def, ← hS.periodManifold.smul_comm_posReal] using hcont.comp ht_ret
  have hRec_posReal : ∀ (r : {r : ℝ // 0 < r}) (x : X), r • x ∈ Rec ↔ x ∈ Rec := fun r x ↦
    ⟨fun h ↦ by simpa using hRec_smul_pos r⁻¹ (r • x) h, hRec_smul_pos r x⟩
  have hRec_unit : ∀ᵐ y : unitAreaLocus A ∂ν, (y : X) ∈ Rec := by
    filter_upwards [ae_forward_geodesicRecurrent (Y := unitAreaLocus A) (ν := ν)] with y hy
    obtain ⟨t, ht_top, ht_ret⟩ := hy
    exact ⟨t, ht_top, (continuous_subtype_val.tendsto y).comp ht_ret⟩
  have hRec_cone : ∀ᵐ x ∂homogeneousConeMeasure A d ν, x ∈ Rec :=
    (ae_homogeneousConeMeasure_iff_ae_unitArea hd hRec_posReal).mpr hRec_unit
  -- Radial projection helper
  let π : X → unitAreaLocus A := fun y ↦ ((radialConeHomeomorph A).symm y).2
  have hπ_posReal : ∀ (r : {r : ℝ // 0 < r}) (x : X), π (r • x) = π x := fun r x ↦ by
    have h1 : r • x = radialConeHomeomorph A (r * ((radialConeHomeomorph A).symm x).1, π x) := by
      change r • x = (r * ((radialConeHomeomorph A).symm x).1) • (π x : X)
      rw [mul_smul]
      exact congrArg (r • ·) ((radialConeHomeomorph A).apply_symm_apply x).symm
    change ((radialConeHomeomorph A).symm (r • x)).2 = π x
    rw [h1, (radialConeHomeomorph A).symm_apply_apply]
  have hπ_sl2 : ∀ (B : SL(2, ℝ)) (x : X), π (B • x) = B • π x := fun B x ↦ by
    apply Subtype.ext
    change (⟨(√(A (B • x)))⁻¹, _⟩ : {r : ℝ // 0 < r}) • (B • x) =
      B • ((⟨(√(A x))⁻¹, _⟩ : {r : ℝ // 0 < r}) • x)
    rw [← hS.periodManifold.smul_comm_posReal]
    refine congrArg (fun r : {r : ℝ // 0 < r} ↦ B • (r • x)) (Subtype.ext ?_)
    simp [hS.periodManifold.area_sl2_invariant]
  -- Apply the Hopf–Cone–Fubini reduction
  refine ergodicSMul_sl2_of_stableLeaf_birkhoff_eq hd hν hsupp ?_
  dsimp only
  intro f hf_cont hf_supp x₀
  obtain ⟨C_f, hC_f⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  let M_f : ℝ := max C_f 0
  have hf_bd : ∀ y : unitAreaLocus A, |f y| ≤ M_f := fun y ↦ by
    by_cases hy : y ∈ tsupport f
    · exact (Real.norm_eq_abs (f y) ▸ hC_f y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact le_max_right _ _
  -- Build a period-chart box around `x₀` inside `U₀ ∩ U_m ∩ V_x`
  let e := chartAt (PeriodSpace d) x₀
  have he : e ∈ atlas (PeriodSpace d) X := chart_mem_atlas (PeriodSpace d) x₀
  have hx₀_src : x₀ ∈ e.source := mem_chart_source (PeriodSpace d) x₀
  obtain ⟨U₀, β₀, γ₀, hU₀_open, hx₀U₀, hU₀_sub, hβ₀, hβ₀_eq, hγ₀, hper₀⟩ :=
    hcharts e he x₀ hx₀_src
  obtain ⟨U_m, C, hUm_open, hx₀Um, hUm_sub, hC0, _, hmap_m⟩ :=
    map_chart_homogeneousConeMeasure_eq_smul_volume hν hsupp he hx₀_src
  obtain ⟨δ_r, δ_s, V_x, hδr_pos, _, hδs_pos, hVx_open, hx₀Vx, _, hact_eq⟩ :=
    local_sl2_posReal_chart_eq (A := A) he hU₀_open hU₀_sub hx₀U₀
  let U₁ : Set X := U₀ ∩ U_m ∩ V_x
  have hU₁_open : IsOpen U₁ := (hU₀_open.inter hUm_open).inter hVx_open
  have hx₀U₁ : x₀ ∈ U₁ := ⟨⟨hx₀U₀, hx₀Um⟩, hx₀Vx⟩
  have hU₁_sub : U₁ ⊆ e.source := fun y hy ↦ hU₀_sub hy.1.1
  obtain ⟨r_box, hr_box_pos, hr_box_sub⟩ :=
    Metric.isOpen_iff.mp (e.isOpen_image_of_subset_source hU₁_open hU₁_sub) (e x₀)
      ⟨x₀, hx₀U₁, rfl⟩
  let u₀ : Fin d → ℝ := (e x₀).1
  let v₀ : Fin d → ℝ := (e x₀).2
  let B₁ : Set (Fin d → ℝ) := Metric.ball u₀ r_box
  let B₂' : Set (Fin d → ℝ) := Metric.ball v₀ r_box
  have hB_sub_U₁ : B₁ ×ˢ B₂' ⊆ e '' U₁ := fun p hp ↦
    hr_box_sub (by simpa [Metric.mem_ball, Prod.dist_eq, B₁, B₂', u₀, v₀] using hp)
  have hB_sub_U₀ : B₁ ×ˢ B₂' ⊆ e '' U₀ :=
    hB_sub_U₁.trans (Set.image_mono fun y hy ↦ hy.1.1)
  have hsymm_U₁ : ∀ p ∈ B₁ ×ˢ B₂', e.symm p ∈ U₁ := fun p hp ↦ by
    obtain ⟨y, hyU₁, rfl⟩ := hB_sub_U₁ hp
    rwa [e.left_inv (hU₁_sub hyU₁)]
  -- Shrink to a smaller box `B₁_s ×ˢ B₂_s` where area-matching stays inside `B₁ ×ˢ B₂'`
  let ρ_v : ℝ := r_box / (2 * (‖v₀‖ + r_box + 1))
  have hρ_v_pos : 0 < ρ_v := div_pos hr_box_pos (by positivity)
  have hSq_nhds : ((fun q : ℝ ↦ √q) ⁻¹' Ioo (1 - δ_r) (1 + δ_r) ∩
      (fun q : ℝ ↦ -Real.log (√q)) ⁻¹' Ioo (-δ_s) δ_s) ∩ Metric.ball (1 : ℝ) ρ_v ∈ 𝓝 (1 : ℝ) := by
    have h1 : (fun q : ℝ ↦ √q) ⁻¹' Ioo (1 - δ_r) (1 + δ_r) ∈ 𝓝 (1 : ℝ) :=
      Real.continuous_sqrt.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simp [hδr_pos]))
    have h2 : (fun q : ℝ ↦ -Real.log (√q)) ⁻¹' Ioo (-δ_s) δ_s ∈ 𝓝 (1 : ℝ) := by
      have hcont : ContinuousAt (fun q : ℝ ↦ -Real.log (√q)) 1 :=
        ((Real.continuousAt_log (by norm_num : (√(1 : ℝ)) ≠ 0)).comp
          Real.continuous_sqrt.continuousAt).neg
      exact hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simp [hδs_pos]))
    exact Filter.inter_mem (Filter.inter_mem h1 h2) (Metric.ball_mem_nhds 1 hρ_v_pos)
  obtain ⟨δ_q, hδ_q_pos, hδ_q_sub⟩ := Metric.mem_nhds_iff.mp hSq_nhds
  let a₀ : ℝ := flatArea (β₀ ⟨x₀, hx₀U₀⟩)
  have ha₀_pos : 0 < a₀ := flatArea_pos _
  have hdiv_nhds : (fun p : ℝ × ℝ ↦ p.1 / p.2) ⁻¹' Metric.ball 1 δ_q ∈ 𝓝 (a₀, a₀) :=
    (continuousAt_fst.div continuousAt_snd ha₀_pos.ne').preimage_mem_nhds
      (by simpa [div_self ha₀_pos.ne'] using Metric.ball_mem_nhds (1 : ℝ) hδ_q_pos)
  obtain ⟨ε_a, hε_a_pos, hε_a_sub⟩ := Metric.mem_nhds_iff.mp hdiv_nhds
  let U_a : Set X := Subtype.val '' {y : U₀ | dist (flatArea (β₀ y)) a₀ < ε_a}
  have hUa_open : IsOpen U_a :=
    hU₀_open.isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpen_lt ((continuous_flatArea_of_continuousFamily hβ₀).dist continuous_const)
        continuous_const)
  have hx₀Ua : x₀ ∈ U_a := ⟨⟨x₀, hx₀U₀⟩, by simp [a₀, hε_a_pos], rfl⟩
  let U₂ : Set X := U₁ ∩ U_a
  have hU₂_open : IsOpen U₂ := hU₁_open.inter hUa_open
  have hx₀U₂ : x₀ ∈ U₂ := ⟨hx₀U₁, hx₀Ua⟩
  have hU₂_sub : U₂ ⊆ e.source := Set.inter_subset_left.trans hU₁_sub
  obtain ⟨r_small', hr_small'_pos, hr_small'_sub⟩ :=
    Metric.isOpen_iff.mp (e.isOpen_image_of_subset_source hU₂_open hU₂_sub) (e x₀)
      ⟨x₀, hx₀U₂, rfl⟩
  let r_small : ℝ := min r_small' (r_box / 2)
  have hr_small_pos : 0 < r_small := lt_min hr_small'_pos (half_pos hr_box_pos)
  let B₁_s : Set (Fin d → ℝ) := Metric.ball u₀ r_small
  let B₂_s : Set (Fin d → ℝ) := Metric.ball v₀ r_small
  have hB₁s_sub : B₁_s ⊆ B₁ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr_box_pos.le))
  have hB₂s_sub : B₂_s ⊆ B₂' :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr_box_pos.le))
  have hBs_sub_U₂ : B₁_s ×ˢ B₂_s ⊆ e '' U₂ := fun p hp ↦
    hr_small'_sub (by
      have hp' : p ∈ Metric.ball (e x₀) r_small := by
        simpa [Metric.mem_ball, Prod.dist_eq, B₁_s, B₂_s, u₀, v₀] using hp
      exact Metric.ball_subset_ball (min_le_left _ _) hp')
  have hBs_sub_Um : B₁_s ×ˢ B₂_s ⊆ e '' U_m :=
    hBs_sub_U₂.trans (Set.image_mono fun y hy ↦ hy.1.1.2)
  have hBs_tgt : B₁_s ×ˢ B₂_s ⊆ e.target :=
    hBs_sub_U₂.trans (Set.image_subset_iff.mpr fun y hy ↦ e.map_source (hU₂_sub hy))
  -- Push a.e. geodesic recurrence onto `B₁_s ×ˢ B₂_s`
  have hae_rec_prod : ∀ᵐ p : PeriodSpace d
      ∂(volume.restrict B₁_s).prod (volume.restrict B₂_s), e.symm p ∈ Rec := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae_restrict_of_subset hBs_sub_Um
      (ae_volume_of_ae_chart hUm_open hUm_sub hC0 hmap_m (ae_restrict_of_ae hRec_cone))
  have hae_rec : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)).restrict B₁_s,
      ∀ᵐ v ∂(volume : Measure (Fin d → ℝ)).restrict B₂_s, e.symm (u, v) ∈ Rec :=
    Measure.ae_ae_of_ae_prod hae_rec_prod
  refine ⟨e, B₁_s, B₂_s, he, hx₀_src, Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self hr_small_pos, Metric.mem_ball_self hr_small_pos, hBs_tgt, ?_⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    ae_restrict_of_ae (ae_linearIndependent_real d), hae_rec] with u huB hu_ind hu_rec
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hu_rec] with v₁ hv₁B hv₁_rec
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hu_rec] with v₂ hv₂B hv₂_rec
  -- Define `x₁`, `x₂`, and the area-matched partner `x₂*` on the same horizontal leaf
  let x₁ : X := e.symm (u, v₁)
  let x₂ : X := e.symm (u, v₂)
  have hx₁U₂ : x₁ ∈ U₂ := by
    obtain ⟨y, hyU₂, hy_eq⟩ := hBs_sub_U₂ (show (u, v₁) ∈ B₁_s ×ˢ B₂_s from ⟨huB, hv₁B⟩)
    have : x₁ = y := by dsimp only [x₁]; rw [← hy_eq, e.left_inv (hU₂_sub hyU₂)]
    exact this ▸ hyU₂
  have hx₂U₂ : x₂ ∈ U₂ := by
    obtain ⟨y, hyU₂, hy_eq⟩ := hBs_sub_U₂ (show (u, v₂) ∈ B₁_s ×ˢ B₂_s from ⟨huB, hv₂B⟩)
    have : x₂ = y := by dsimp only [x₂]; rw [← hy_eq, e.left_inv (hU₂_sub hyU₂)]
    exact this ▸ hyU₂
  have hx₁U₀ : x₁ ∈ U₀ := hx₁U₂.1.1.1
  have hx₂U₀ : x₂ ∈ U₀ := hx₂U₂.1.1.1
  have hx₂Vx : x₂ ∈ V_x := hx₂U₂.1.2
  have ha₁_near : dist (flatArea (β₀ ⟨x₁, hx₁U₀⟩)) a₀ < ε_a := by
    obtain ⟨y, hy, hy_eq⟩ := hx₁U₂.2
    have hyeq : y = ⟨x₁, hx₁U₀⟩ := Subtype.ext hy_eq
    exact hyeq ▸ hy
  have ha₂_near : dist (flatArea (β₀ ⟨x₂, hx₂U₀⟩)) a₀ < ε_a := by
    obtain ⟨y, hy, hy_eq⟩ := hx₂U₂.2
    have hyeq : y = ⟨x₂, hx₂U₀⟩ := Subtype.ext hy_eq
    exact hyeq ▸ hy
  let q : ℝ := flatArea (β₀ ⟨x₁, hx₁U₀⟩) / flatArea (β₀ ⟨x₂, hx₂U₀⟩)
  have hq_pos : 0 < q := div_pos (flatArea_pos _) (flatArea_pos _)
  have hq_ball : q ∈ Metric.ball (1 : ℝ) δ_q :=
    hε_a_sub (show (flatArea (β₀ ⟨x₁, hx₁U₀⟩), flatArea (β₀ ⟨x₂, hx₂U₀⟩)) ∈
      Metric.ball (a₀, a₀) ε_a by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨ha₁_near, ha₂_near⟩)
  have hq_props := hδ_q_sub hq_ball
  let lam : ℝ := √q
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hq_pos
  let r_lam : {r : ℝ // 0 < r} := ⟨lam, hlam_pos⟩
  let s₀ : ℝ := -Real.log lam
  have hact := hact_eq s₀ hq_props.1.2 r_lam hq_props.1.1 x₂ hx₂Vx
  let x₂s : X := sl2Geodesic s₀ • (r_lam • x₂)
  have hx₂sU₀ : x₂s ∈ U₀ := hact.2.1
  have hex₂ : e x₂ = (u, v₂) := e.right_inv (hBs_tgt ⟨huB, hv₂B⟩)
  have hex₂s : e x₂s = (u, q • v₂) := by
    change e (sl2Geodesic s₀ • (r_lam • x₂)) = (u, q • v₂)
    rw [hact.2.2, hex₂]
    have h1 : Real.exp s₀ * lam = 1 := by
      dsimp only [s₀]
      rw [Real.exp_neg, Real.exp_log hlam_pos, inv_mul_cancel₀ hlam_pos.ne']
    have h2 : Real.exp (-s₀) * lam = q := by
      dsimp only [s₀]
      rw [neg_neg, Real.exp_log hlam_pos, ← sq, Real.sq_sqrt hq_pos.le]
    change ((Real.exp s₀ * lam) • u, (Real.exp (-s₀) * lam) • v₂) = (u, q • v₂)
    rw [h1, h2, one_smul]
  have hx₂s_symm : e.symm (u, q • v₂) = x₂s := by
    rw [← hex₂s, e.left_inv (hU₀_sub hx₂sU₀)]
  have hqv₂B : q • v₂ ∈ B₂' := by
    rw [Metric.mem_ball]
    have hv₂_lt : dist v₂ v₀ < r_box / 2 :=
      lt_of_lt_of_le (Metric.mem_ball.mp hv₂B) (min_le_right _ _)
    have hv₂_norm : ‖v₂‖ < ‖v₀‖ + r_box + 1 := by
      have htri : ‖v₂‖ ≤ ‖v₂ - v₀‖ + ‖v₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (v₂ - v₀) v₀
      rw [← dist_eq_norm] at htri
      linarith [hr_box_pos]
    have hq_diff : |q - 1| < ρ_v := by
      simpa [Metric.mem_ball, Real.dist_eq] using hq_props.2
    have hstep : dist (q • v₂) v₂ < r_box / 2 := by
      rw [dist_eq_norm, show q • v₂ - v₂ = (q - 1) • v₂ by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      have hmul : |q - 1| * ‖v₂‖ < ρ_v * (‖v₀‖ + r_box + 1) := by
        by_cases hv0 : ‖v₂‖ = 0
        · rw [hv0, mul_zero]; exact mul_pos hρ_v_pos (by positivity)
        · exact mul_lt_mul'' hq_diff hv₂_norm (abs_nonneg _) (norm_nonneg _)
      have hρ_eq : ρ_v * (‖v₀‖ + r_box + 1) = r_box / 2 := by
        dsimp only [ρ_v]
        have hpos_den : ‖v₀‖ + r_box + 1 ≠ 0 := by positivity
        field_simp [hpos_den]
      linarith
    calc dist (q • v₂) v₀
        ≤ dist (q • v₂) v₂ + dist v₂ v₀ := dist_triangle _ _ _
      _ < r_box / 2 + r_box / 2 := add_lt_add hstep hv₂_lt
      _ = r_box := add_halves r_box
  have harea_eq : flatArea (β₀ ⟨e.symm (u, q • v₂), hx₂s_symm.symm ▸ hx₂sU₀⟩) =
      flatArea (β₀ ⟨x₁, hx₁U₀⟩) := by
    have hsub_eq : (⟨e.symm (u, q • v₂), hx₂s_symm.symm ▸ hx₂sU₀⟩ : U₀) = ⟨x₂s, hx₂sU₀⟩ :=
      Subtype.ext hx₂s_symm
    rw [hsub_eq, flatArea_eq_of_isMarkedDiffeoEquiv (hβ₀_eq ⟨x₂s, hx₂sU₀⟩),
      flatArea_smul_sl2_posReal hsl2 hpos (sl2Geodesic s₀) r_lam x₂,
      ← flatArea_eq_of_isMarkedDiffeoEquiv (hβ₀_eq ⟨x₂, hx₂U₀⟩)]
    change lam ^ 2 * flatArea (β₀ ⟨x₂, hx₂U₀⟩) = flatArea (β₀ ⟨x₁, hx₁U₀⟩)
    rw [Real.sq_sqrt hq_pos.le]
    exact div_mul_cancel₀ _ (flatArea_pos _).ne'
  have hx₂s_rec : e.symm (u, q • v₂) ∈ Rec := by
    rw [hx₂s_symm]
    obtain ⟨t, ht_top, ht_ret⟩ := hv₂_rec
    refine ⟨t, ht_top, ?_⟩
    have hcont : Continuous (fun z : X ↦ sl2Geodesic s₀ • (r_lam • z)) :=
      (continuous_const_smul (sl2Geodesic s₀)).comp (continuous_const_smul r_lam)
    have hcomm : ∀ k : ℕ, sl2Geodesic (t k) • x₂s =
        sl2Geodesic s₀ • (r_lam • (sl2Geodesic (t k) • x₂)) := fun k ↦ by
      dsimp only [x₂s]
      rw [← mul_smul, ← sl2Geodesic_add, add_comm, sl2Geodesic_add, mul_smul,
        hS.periodManifold.smul_comm_posReal]
    exact ((hcont.tendsto x₂).comp ht_ret).congr fun k ↦ (hcomm k).symm
  -- Two-sided observable decay between `x₁` and `x₂s`
  have hobs_tendsto : Tendsto (fun t : ℝ ↦
      f (sl2Geodesic t • π x₁) - f (sl2Geodesic t • π x₂s)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := one_sided_observable_decay hadm hp₀ α hsl2 hcharts he hU₀_open hU₀_sub
      β₀ hβ₀ hβ₀_eq γ₀ hγ₀ hper₀ (convex_ball u₀ r_box) (convex_ball v₀ r_box) hB_sub_U₀
      (hB₁s_sub huB) (hB₂s_sub hv₁B) hqv₂B hu_ind hx₁U₀ (hx₂s_symm.symm ▸ hx₂sU₀) harea_eq
      hv₁_rec hf_cont hf_supp hε
    obtain ⟨T₂, hT₂⟩ := one_sided_observable_decay hadm hp₀ α hsl2 hcharts he hU₀_open hU₀_sub
      β₀ hβ₀ hβ₀_eq γ₀ hγ₀ hper₀ (convex_ball u₀ r_box) (convex_ball v₀ r_box) hB_sub_U₀
      (hB₁s_sub huB) hqv₂B (hB₂s_sub hv₁B) hu_ind (hx₂s_symm.symm ▸ hx₂sU₀) hx₁U₀ harea_eq.symm
      hx₂s_rec hf_cont hf_supp hε
    refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases h1 : sl2Geodesic t • π x₁ ∈ tsupport f
    · simpa only [hx₂s_symm] using hT₁ t ((le_max_left _ _).trans ht) h1
    · by_cases h2 : sl2Geodesic t • π x₂s ∈ tsupport f
      · rw [abs_sub_comm]
        simpa only [hx₂s_symm] using
          hT₂ t ((le_max_right _ _).trans ht) (by simpa only [hx₂s_symm] using h2)
      · rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
          sub_self, abs_zero]
        exact hε
  -- Combine asymptotic equality `(x₁, x₂s)` with time-shift invariance `(x₂s, x₂)`
  let φ : ℝ → unitAreaLocus A → unitAreaLocus A := fun t y ↦ sl2Geodesic t • y
  have hφ_add : ∀ s t y, φ t (φ s y) = φ (t + s) y := fun s t y ↦ by
    simp only [φ, ← mul_smul, ← sl2Geodesic_add]
  have hφf : ∀ y, Continuous (fun t ↦ f (φ t y)) := fun y ↦
    hf_cont.comp ((continuous_sl2Geodesic.smul continuous_const))
  have hπx₂s : π x₂s = φ s₀ (π x₂) := by
    dsimp only [x₂s, φ]
    rw [hπ_sl2, hπ_posReal]
  have hlim1 := tendsto_flowBirkhoffAverage_sub_zero_of_tendsto_sub_zero hφf hobs_tendsto
  have hlim2 := tendsto_flowBirkhoffAverage_sub_shift_zero hφ_add hφf hf_bd s₀ (π x₂)
  rw [← hπx₂s] at hlim2
  have hsum := hlim1.add hlim2
  simp only [add_zero] at hsum
  refine hsum.congr fun T ↦ ?_
  change (flowBirkhoffAverage φ f T (π x₁) - flowBirkhoffAverage φ f T (π x₂s)) +
      (flowBirkhoffAverage φ f T (π x₂s) - flowBirkhoffAverage φ f T (π x₂)) =
    flowBirkhoffAverage φ f T (π x₁) - flowBirkhoffAverage φ f T (π x₂)
  ring

/-- **Masur–Veech Geodesic Strong Mixing Theorem** (Masur 1982, *Ann. of Math.* 115; Veech 1982,
*Ann. of Math.* 115; Veech 1986, *Amer. J. Math.* 108): pure-proof under standard Lean axioms for
any full-support
affine invariant probability measure `ν` on a canonical Abelian differential stratum
`IsAbelianStratum g κ A`. -/
theorem masurVeech_geodesicFlow_strongMixing_proof (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (ν : Measure (unitAreaLocus A)) :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    IsAffineInvariantMeasure (abelianPeriodDim g m) A ν →
    ν.support = Set.univ →
    IsStrongMixingFlow (fun t (y : unitAreaLocus A) ↦ sl2Geodesic t • y) ν := by
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  let _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have _ : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  dsimp only
  intro hν hsupp
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have _ : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) ν :=
    ergodicSMul_sl2_masurVeech g κ A ν hν hsupp
  exact isStrongMixingFlow_sl2Geodesic_of_ergodicSMul

end MasurVeechMain

end Dynamics
