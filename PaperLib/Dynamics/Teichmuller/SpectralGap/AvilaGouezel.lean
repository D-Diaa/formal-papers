module

public import PaperLib.Dynamics.Teichmuller.SpectralGap.Defs
public import Mathlib.Algebra.Group.Action.Sum

/-!
# Base Cases and Hypothesis Sharpness for $\mathrm{SL}_2(\mathbb{R})$ Spherical Spectral Gap

Standard-axiom non-vacuity and hypothesis-sharpness witnesses for
$\mathrm{SL}_2(\mathbb{R})$-invariant Borel probability measures, the Teichmüller geodesic flow,
and `Dynamics.HasSL2SphericalSpectralGap`:

- `Dynamics.dirac_zero_fin2_sl2SpectralGap_and_exponential_mixing`: unconditional witness on the
  uncountable plane `Fin 2 → ℝ` with standard linear $\mathrm{SL}_2(\mathbb{R})$ action and
  `Measure.dirac (0 : Fin 2 → ℝ)` (`IsProbabilityMeasure`, `SMulInvariantMeasure SL(2, ℝ)`,
  `ErgodicSMul SL(2, ℝ)`, `HasSL2SphericalSpectralGap`, and exponential mixing).
- `Dynamics.torusMasurVeechProb_sl2Invariant_measurePreserving_and_correlation_bounds`:
  unconditional genus-$1$ torus stratum witness on `Dynamics.UnitAreaTorusStratum` with
  `Dynamics.torusMasurVeechProb` (`IsProbabilityMeasure`, `SMulInvariantMeasure SL(2, ℝ)`,
  measure preservation of `Dynamics.sl2GeodesicFlow`, centered $L^2$ Cauchy–Schwarz correlation
  bound, and vanishing correlation for constant observables).
- `Dynamics.sum_unitAreaTorusStratum_sl2Invariant_not_ergodic_and_no_spectralGap`: unconditional
  hypothesis-sharpness counterexample on the disjoint union
  `UnitAreaTorusStratum ⊕ UnitAreaTorusStratum` showing that dropping
  `Dynamics.ErgodicSMul SL(2, ℝ)` breaks `Dynamics.HasSL2SphericalSpectralGap` even for an
  $\mathrm{SL}_2(\mathbb{R})$-invariant Borel probability measure on a disjoint union of Abelian
  strata.

## Main declarations

- `Dynamics.dirac_zero_fin2_sl2SpectralGap_and_exponential_mixing`
- `Dynamics.torusMasurVeechProb_sl2Invariant_measurePreserving_and_correlation_bounds`
- `Dynamics.sum_unitAreaTorusStratum_sl2Invariant_not_ergodic_and_no_spectralGap`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Dynamics ENNReal MatrixGroups

namespace Dynamics

/-! ### 1. Positive base cases and sharpness counterexample (standard Lean axioms) -/

section UnmarkedBaseCasesAndSharpness

/-- **Positive base witness 1 (uncountable $\mathrm{SL}_2(\mathbb{R})$-space with fixed point)**:
on the uncountable plane `Fin 2 → ℝ` with the standard linear $\mathrm{SL}_2(\mathbb{R})$ action,
the Dirac probability measure `Measure.dirac (0 : Fin 2 → ℝ)` is an
$\mathrm{SL}_2(\mathbb{R})$-invariant, $\mathrm{SL}_2(\mathbb{R})$-ergodic Borel probability
measure satisfying `Dynamics.HasSL2SphericalSpectralGap` and exponential decay of geodesic-flow
correlations for all $\mathrm{SO}(2)$-invariant $L^2$ observables under standard Lean axioms. -/
theorem dirac_zero_fin2_sl2SpectralGap_and_exponential_mixing :
    Uncountable (Fin 2 → ℝ) ∧
      IsProbabilityMeasure (Measure.dirac (0 : Fin 2 → ℝ)) ∧
      SMulInvariantMeasure SL(2, ℝ) (Fin 2 → ℝ) (Measure.dirac (0 : Fin 2 → ℝ)) ∧
      ErgodicSMul SL(2, ℝ) (Fin 2 → ℝ) (Measure.dirac (0 : Fin 2 → ℝ)) ∧
      HasSL2SphericalSpectralGap (Measure.dirac (0 : Fin 2 → ℝ)) ∧
      ∃ (δ C : ℝ), 0 < δ ∧ 0 ≤ C ∧
        ∀ (f g : (Fin 2 → ℝ) → ℝ),
          MemLp f 2 (Measure.dirac (0 : Fin 2 → ℝ)) →
          MemLp g 2 (Measure.dirac (0 : Fin 2 → ℝ)) →
          IsSO2Invariant f → IsSO2Invariant g →
          ∀ t : ℝ, 0 ≤ t →
            |flowCorrelation sl2GeodesicFlow (Measure.dirac (0 : Fin 2 → ℝ)) f g t| ≤
              C * Real.exp (-δ * t) *
                (eLpNorm (fun y ↦ f y - ∫ z, f z ∂Measure.dirac (0 : Fin 2 → ℝ))
                  2 (Measure.dirac (0 : Fin 2 → ℝ))).toReal *
                (eLpNorm (fun y ↦ g y - ∫ z, g z ∂Measure.dirac (0 : Fin 2 → ℝ))
                  2 (Measure.dirac (0 : Fin 2 → ℝ))).toReal := by
  have hunc : Uncountable (Fin 2 → ℝ) :=
    Function.Injective.uncountable (f := fun r : ℝ ↦ fun _ : Fin 2 ↦ r) fun _ _ h ↦ congr_fun h 0
  have hprob : IsProbabilityMeasure (Measure.dirac (0 : Fin 2 → ℝ)) := inferInstance
  have hmc : MeasurableConstSMul SL(2, ℝ) (Fin 2 → ℝ) :=
    ⟨fun c ↦ (continuous_const_smul c).measurable⟩
  have hsl2 : SMulInvariantMeasure SL(2, ℝ) (Fin 2 → ℝ) (Measure.dirac (0 : Fin 2 → ℝ)) := ⟨by
    intro g s hs
    rw [Measure.dirac_apply' _ (hs.preimage (measurable_const_smul g)),
      Measure.dirac_apply' _ hs]
    change (s.indicator 1 (g • (0 : Fin 2 → ℝ))) = s.indicator 1 (0 : Fin 2 → ℝ)
    rw [smul_zero]⟩
  have herg : ErgodicSMul SL(2, ℝ) (Fin 2 → ℝ) (Measure.dirac (0 : Fin 2 → ℝ)) :=
    { toSMulInvariantMeasure := hsl2
      aeconst_of_forall_preimage_smul_ae_eq := by
        intro s hs _
        rw [eventuallyEmptyOrUniv_iff']
        by_cases h0 : (0 : Fin 2 → ℝ) ∈ s
        · right
          rw [ae_eq_univ, Measure.dirac_apply' _ hs.compl]
          simp [h0]
        · left
          rw [ae_eq_empty, Measure.dirac_apply' _ hs]
          simp [h0] }
  have hgap : HasSL2SphericalSpectralGap (Measure.dirac (0 : Fin 2 → ℝ)) := by
    rw [hasSL2SphericalSpectralGap_iff]
    refine ⟨1, 1, zero_lt_one, zero_le_one, fun f g _ _ hf0 _ _ _ t _ ↦ ?_⟩
    have hf_at_zero : f (0 : Fin 2 → ℝ) = 0 := by simpa using hf0
    have hfg0 : f (sl2GeodesicFlow t (0 : Fin 2 → ℝ)) * g (0 : Fin 2 → ℝ) = 0 := by
      rw [sl2GeodesicFlow_apply, smul_zero, hf_at_zero, zero_mul]
    rw [integral_dirac, hfg0, abs_zero]
    positivity
  exact ⟨hunc, hprob, hsl2, herg, hgap, hgap.exponential_mixing_general⟩

/-- **Positive base witness 2 (genus-$1$ torus stratum $\mathcal{H}_1(0)$)**: unconditionally
under standard Lean axioms, `Dynamics.torusMasurVeechProb` is an
$\mathrm{SL}_2(\mathbb{R})$-invariant Borel probability measure on
`Dynamics.UnitAreaTorusStratum`, the Teichmüller geodesic flow `Dynamics.sl2GeodesicFlow t`
preserves `Dynamics.torusMasurVeechProb` for all $t \in \mathbb{R}$, every pair of $L^2$
observables obeys the centered Cauchy–Schwarz correlation bound, and constant observables have
zero correlation with any observable. -/
theorem torusMasurVeechProb_sl2Invariant_measurePreserving_and_correlation_bounds :
    IsProbabilityMeasure torusMasurVeechProb ∧
      SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb ∧
      (∀ t : ℝ, MeasurePreserving (sl2GeodesicFlow t) torusMasurVeechProb torusMasurVeechProb) ∧
      (∀ (f g : UnitAreaTorusStratum → ℝ),
        MemLp f 2 torusMasurVeechProb → MemLp g 2 torusMasurVeechProb → ∀ t : ℝ,
          |flowCorrelation sl2GeodesicFlow torusMasurVeechProb f g t| ≤
            (eLpNorm (fun y ↦ f y - ∫ z, f z ∂torusMasurVeechProb) 2
              torusMasurVeechProb).toReal *
            (eLpNorm (fun y ↦ g y - ∫ z, g z ∂torusMasurVeechProb) 2
              torusMasurVeechProb).toReal) ∧
      (∀ (c : ℝ) (g : UnitAreaTorusStratum → ℝ) (t : ℝ),
        flowCorrelation sl2GeodesicFlow torusMasurVeechProb (fun _ ↦ c) g t = 0) := by
  obtain ⟨hprob, hsl2, _⟩ := isProbabilityMeasure_and_sl2Invariant_torusMasurVeechProb
  have _ : IsProbabilityMeasure torusMasurVeechProb := hprob
  have _ : SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb := hsl2
  have _ : MeasurableConstSMul SL(2, ℝ) UnitAreaTorusStratum :=
    ⟨fun c ↦ (continuous_const_smul c).measurable⟩
  have hmp : ∀ t : ℝ,
      MeasurePreserving (sl2GeodesicFlow t) torusMasurVeechProb torusMasurVeechProb :=
    measurePreserving_sl2GeodesicFlow torusMasurVeechProb
  refine ⟨hprob, hsl2, hmp, fun f g hf hg t ↦ ?_, fun c g t ↦ ?_⟩
  · exact abs_flowCorrelation_le_eLpNorm_sub_mean_mul (hmp t) hf hg
  · exact flowCorrelation_const_left sl2GeodesicFlow torusMasurVeechProb c g t

private lemma sum_sl2Invariant_not_ergodic_aux
    {P : Type*} [MeasurableSpace P] [MulAction SL(2, ℝ) P]
    [MeasurableConstSMul SL(2, ℝ) P]
    (ν₀ : Measure P) [IsProbabilityMeasure ν₀] [SMulInvariantMeasure SL(2, ℝ) P ν₀] :
    let ν : Measure (P ⊕ P) :=
      (2⁻¹ : ℝ≥0∞) • (Measure.map Sum.inl ν₀ + Measure.map Sum.inr ν₀)
    IsProbabilityMeasure ν ∧
      SMulInvariantMeasure SL(2, ℝ) (P ⊕ P) ν ∧
      ¬ ErgodicSMul SL(2, ℝ) (P ⊕ P) ν := by
  let Y := P ⊕ P
  let μ : Measure Y := Measure.map Sum.inl ν₀ + Measure.map Sum.inr ν₀
  let ν : Measure Y := (2⁻¹ : ℝ≥0∞) • μ
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_half_mul : (2⁻¹ : ℝ≥0∞) * (1 + 1) = 1 := by
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel h2_ne_zero h2_ne_top]
  have hprob : IsProbabilityMeasure ν := ⟨by
    change ((2⁻¹ : ℝ≥0∞) • μ) Set.univ = 1
    rw [smul_apply, add_apply, Measure.map_apply measurable_inl MeasurableSet.univ,
      Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, smul_eq_mul, h_half_mul]⟩
  have hsl2 : SMulInvariantMeasure SL(2, ℝ) Y ν := ⟨fun g s hs ↦ by
    have hg_meas : Measurable (fun y : Y ↦ g • y) :=
      (measurable_inl.comp (measurable_const_smul g)).sumElim
        (measurable_inr.comp (measurable_const_smul g))
    have hpre_inl : Sum.inl ⁻¹' ((fun y : Y ↦ g • y) ⁻¹' s) =
        (fun p : P ↦ g • p) ⁻¹' (Sum.inl ⁻¹' s) := rfl
    have hpre_inr : Sum.inr ⁻¹' ((fun y : Y ↦ g • y) ⁻¹' s) =
        (fun p : P ↦ g • p) ⁻¹' (Sum.inr ⁻¹' s) := rfl
    change ((2⁻¹ : ℝ≥0∞) • μ) ((fun y : Y ↦ g • y) ⁻¹' s) = ((2⁻¹ : ℝ≥0∞) • μ) s
    rw [smul_apply, add_apply, smul_apply, add_apply,
      Measure.map_apply measurable_inl (hs.preimage hg_meas),
      Measure.map_apply measurable_inr (hs.preimage hg_meas),
      Measure.map_apply measurable_inl hs,
      Measure.map_apply measurable_inr hs, hpre_inl, hpre_inr,
      SMulInvariantMeasure.measure_preimage_smul g (hs.preimage measurable_inl),
      SMulInvariantMeasure.measure_preimage_smul g (hs.preimage measurable_inr)]⟩
  have hnot_erg : ¬ ErgodicSMul SL(2, ℝ) Y ν := by
    intro herg
    let s : Set Y := Set.range Sum.inl
    have hs_meas : MeasurableSet s := by
      have hm : Measurable (Sum.elim (fun _ : P ↦ true) (fun _ : P ↦ false)) :=
        measurable_const.sumElim measurable_const
      convert hm (measurableSet_singleton true)
      ext y; cases y <;> simp [s]
    have hs_inv : ∀ g : SL(2, ℝ), (g • ·) ⁻¹' s =ᵐ[ν] s := fun g ↦ by
      have hset : (g • · : Y → Y) ⁻¹' s = s := by
        ext y
        rcases y with p | p
        · change (∃ x : P, Sum.inl x = g • Sum.inl p) ↔ (∃ x : P, Sum.inl x = Sum.inl p)
          rw [Sum.smul_inl]
          simp
        · change (∃ x : P, Sum.inl x = g • Sum.inr p) ↔ (∃ x : P, Sum.inl x = Sum.inr p)
          rw [Sum.smul_inr]
          simp
      rw [hset]
    have h_ae := herg.aeconst_of_forall_preimage_smul_ae_eq hs_meas hs_inv
    have hν_s : ν s = (2⁻¹ : ℝ≥0∞) := by
      have hpre1 : Sum.inl ⁻¹' s = Set.univ := by ext p; simp [s]
      have hpre2 : Sum.inr ⁻¹' s = ∅ := by ext p; simp [s]
      change ((2⁻¹ : ℝ≥0∞) • μ) s = (2⁻¹ : ℝ≥0∞)
      rw [smul_apply, add_apply, Measure.map_apply measurable_inl hs_meas,
        Measure.map_apply measurable_inr hs_meas, hpre1, hpre2, measure_univ, measure_empty,
        add_zero, smul_eq_mul, mul_one]
    have hν_sc : ν sᶜ = (2⁻¹ : ℝ≥0∞) := by
      have hpre1 : Sum.inl ⁻¹' sᶜ = ∅ := by ext p; simp [s]
      have hpre2 : Sum.inr ⁻¹' sᶜ = Set.univ := by ext p; simp [s]
      change ((2⁻¹ : ℝ≥0∞) • μ) sᶜ = (2⁻¹ : ℝ≥0∞)
      rw [smul_apply, add_apply, Measure.map_apply measurable_inl hs_meas.compl,
        Measure.map_apply measurable_inr hs_meas.compl, hpre1, hpre2, measure_empty, measure_univ,
        zero_add, smul_eq_mul, mul_one]
    rcases eventuallyEmptyOrUniv_iff'.mp h_ae with h0 | h1
    · have h0' : ν s = 0 := ae_eq_empty.mp h0
      rw [hν_s] at h0'
      norm_num at h0'
    · have h1' : ν sᶜ = 0 := ae_eq_univ.mp h1
      rw [hν_sc] at h1'
      norm_num at h1'
  exact ⟨hprob, hsl2, hnot_erg⟩

private lemma not_hasSL2SphericalSpectralGap_sum_aux
    {P : Type*} [MeasurableSpace P] [MulAction SL(2, ℝ) P]
    (ν₀ : Measure P) [IsProbabilityMeasure ν₀] :
    ¬ HasSL2SphericalSpectralGap
      ((2⁻¹ : ℝ≥0∞) • (Measure.map Sum.inl ν₀ + Measure.map Sum.inr ν₀)) := by
  let Y := P ⊕ P
  let μ : Measure Y := Measure.map Sum.inl ν₀ + Measure.map Sum.inr ν₀
  let ν : Measure Y := (2⁻¹ : ℝ≥0∞) • μ
  let f : Y → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  intro hgap
  rw [hasSL2SphericalSpectralGap_iff] at hgap
  obtain ⟨δ, C, hδ, _, hbound⟩ := hgap
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h_half_mul : (2⁻¹ : ℝ≥0∞) * (1 + 1) = 1 := by
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel h2_ne_zero h2_ne_top]
  have hprob : IsProbabilityMeasure ν := ⟨by
    change ((2⁻¹ : ℝ≥0∞) • μ) Set.univ = 1
    rw [smul_apply, add_apply, Measure.map_apply measurable_inl MeasurableSet.univ,
      Measure.map_apply measurable_inr MeasurableSet.univ, preimage_univ, preimage_univ,
      measure_univ, smul_eq_mul, h_half_mul]⟩
  have hf_meas : Measurable f := measurable_const.sumElim measurable_const
  have hf_bound : ∀ y : Y, ‖f y‖ ≤ 1 := fun y ↦ by cases y <;> simp [f]
  have hf_mem : MemLp f 2 ν :=
    MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf_bound)
  have hf_mean : ∫ y, f y ∂ν = 0 := by
    have hsm : ∫ y, f y ∂((2⁻¹ : ℝ≥0∞) • μ) = (2⁻¹ : ℝ≥0∞).toReal • ∫ y, f y ∂μ := by
      rw [integral_smul_measure]
    have hi1 : Integrable f (Measure.map Sum.inl ν₀) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf_bound)
    have hi2 : Integrable f (Measure.map Sum.inr ν₀) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf_bound)
    have hadd : ∫ y, f y ∂μ =
        ∫ y, f y ∂Measure.map Sum.inl ν₀ + ∫ y, f y ∂Measure.map Sum.inr ν₀ :=
      integral_add_measure hi1 hi2
    have hmap1 : ∫ y, f y ∂Measure.map Sum.inl ν₀ = 1 := by
      rw [integral_map measurable_inl.aemeasurable hf_meas.aestronglyMeasurable]
      simp [f]
    have hmap2 : ∫ y, f y ∂Measure.map Sum.inr ν₀ = -1 := by
      rw [integral_map measurable_inr.aemeasurable hf_meas.aestronglyMeasurable]
      simp [f]
    change ∫ y, f y ∂((2⁻¹ : ℝ≥0∞) • μ) = 0
    rw [hsm, hadd, hmap1, hmap2, add_neg_cancel, smul_zero]
  have hf_so2 : IsSO2Invariant f := by
    rw [isSO2Invariant_iff]
    intro θ y
    rcases y with p | p
    · change Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ))
          (so2RotMat θ • Sum.inl p) =
        Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ)) (Sum.inl p)
      rw [Sum.smul_inl]
      rfl
    · change Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ))
          (so2RotMat θ • Sum.inr p) =
        Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ)) (Sum.inr p)
      rw [Sum.smul_inr]
      rfl
  have hf_cor : ∀ t : ℝ, ∫ y, f (sl2GeodesicFlow t y) * f y ∂ν = 1 := fun t ↦ by
    have hprod_one : ∀ y : Y, f (sl2GeodesicFlow t y) * f y = 1 := fun y ↦ by
      rw [sl2GeodesicFlow_apply]
      rcases y with p | p
      · change Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ))
            (teichGeodesicMat t • Sum.inl p) *
          Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ)) (Sum.inl p) = 1
        rw [Sum.smul_inl]
        norm_num
      · change Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ))
            (teichGeodesicMat t • Sum.inr p) *
          Sum.elim (fun _ : P ↦ (1 : ℝ)) (fun _ : P ↦ (-1 : ℝ)) (Sum.inr p) = 1
        rw [Sum.smul_inr]
        norm_num
    simp_rw [hprod_one]
    simp
  have hf_norm_eq : (eLpNorm f 2 ν).toReal = 1 := by
    have hsq_one : ∀ y : Y, (‖f y‖ₑ) ^ (2 : ℝ) = 1 := fun y ↦ by
      rcases y with p | p
      · simp [f]
      · simp [f]
    have he2 : eLpNorm f 2 ν = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf_meas.aestronglyMeasurable]
      have hint1 : ∫⁻ y : Y, (‖f y‖ₑ) ^ (2 : ℝ) ∂ν = 1 := by
        simp_rw [hsq_one]
        rw [lintegral_const, one_mul, measure_univ]
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2r, hint1, ENNReal.one_rpow]
    rw [he2, ENNReal.toReal_one]
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-δ * t) * 1 * 1) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -δ * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-δ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa only [Function.comp_apply, mul_one, mul_zero] using hexp.const_mul C
  have hge : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ C * Real.exp (-δ * t) * 1 * 1 := fun t ht ↦ by
    have hb := hbound f f hf_mem hf_mem hf_mean hf_mean hf_so2 hf_so2 t ht
    rw [hf_cor t, abs_one, hf_norm_eq] at hb
    exact hb
  have h1le0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      ((eventually_ge_atTop (0 : ℝ)).mono hge)
  exact not_le_of_gt zero_lt_one h1le0

/-- **Negative hypothesis-sharpness counterexample (failure of `HasSL2SphericalSpectralGap`
without $\mathrm{SL}_2(\mathbb{R})$-ergodicity)**: on the disjoint union of two copies of the
unit-area torus stratum `UnitAreaTorusStratum ⊕ UnitAreaTorusStratum` with the componentwise
$\mathrm{SL}_2(\mathbb{R})$-action and the balanced Masur–Veech probability measure
`ν = (2⁻¹ : ℝ≥0∞) • (Measure.map Sum.inl torusMasurVeechProb + Measure.map Sum.inr`
`torusMasurVeechProb)`, unconditionally under standard Lean axioms: `ν` is an
$\mathrm{SL}_2(\mathbb{R})$-invariant Borel probability measure that is not
$\mathrm{SL}_2(\mathbb{R})$-ergodic and fails `Dynamics.HasSL2SphericalSpectralGap`
(witnessed by `Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)`). -/
theorem sum_unitAreaTorusStratum_sl2Invariant_not_ergodic_and_no_spectralGap :
    let ν : Measure (UnitAreaTorusStratum ⊕ UnitAreaTorusStratum) :=
      (2⁻¹ : ℝ≥0∞) •
        (Measure.map Sum.inl torusMasurVeechProb + Measure.map Sum.inr torusMasurVeechProb)
    IsProbabilityMeasure ν ∧
      SMulInvariantMeasure SL(2, ℝ) (UnitAreaTorusStratum ⊕ UnitAreaTorusStratum) ν ∧
      ¬ ErgodicSMul SL(2, ℝ) (UnitAreaTorusStratum ⊕ UnitAreaTorusStratum) ν ∧
      ¬ HasSL2SphericalSpectralGap ν := by
  obtain ⟨hprob₀, hsl2₀, _⟩ := isProbabilityMeasure_and_sl2Invariant_torusMasurVeechProb
  have _ : IsProbabilityMeasure torusMasurVeechProb := hprob₀
  have _ : SMulInvariantMeasure SL(2, ℝ) UnitAreaTorusStratum torusMasurVeechProb := hsl2₀
  have _ : MeasurableConstSMul SL(2, ℝ) UnitAreaTorusStratum :=
    ⟨fun c ↦ (continuous_const_smul c).measurable⟩
  obtain ⟨hprob, hsl2, hnot_erg⟩ := sum_sl2Invariant_not_ergodic_aux torusMasurVeechProb
  exact ⟨hprob, hsl2, hnot_erg, not_hasSL2SphericalSpectralGap_sum_aux torusMasurVeechProb⟩

end UnmarkedBaseCasesAndSharpness

end Dynamics
end
