module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.BiLipAction
public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Metric

import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# WFR Continuity Bound, Gauge Upper Bound, and Simple-Step Cone Approximation

Establishes the analytic and approximation infrastructure connecting the cone-$L^2$ metric
`MeasureTheory.coneL2Dist` with the Wasserstein–Fisher–Rao distance `MeasureTheory.wfrDist` on
pushforward measures:

1. **Cone-to-WFR continuity bound (`wfrDist_conePushforwardMeasure_le_coneL2Dist`)**:
   for any measure space $(M, m)$, second-countable Borel pseudometric space $N$, and $\delta > 0$,
   $\mathrm{WFR}_\delta(\mu_{q_1}, \mu_{q_2}) \le d_{L^2, \delta}(q_1, q_2)$, proved rigorously by
   splitting $M$ along the sign of `wfrKernel δ`, routing the negative-kernel mass onto the
   diagonal of $N \times N$, and applying `MeasureTheory.lintegral_sqrt_rnDeriv_mul_le_map` on the
   nonnegative-kernel region.
2. **Gauge-invariant upper bound (`wfrDist_conePushforwardMeasure_le_coneL2Dist_coneAct`)**:
   $\mathrm{WFR}_\delta(\mu_{q_1}, \mu_{q_2}) \le d_{L^2, \delta}(q_1, q_2 \cdot \gamma)$ for
   every $\gamma \in \mathrm{OrientedBiLipDiffeo}\ o$.
3. **Finite-step `ConeL2` maps and $L^2$ density (`coneStep`,
   `exists_coneStep_coneL2Dist_lt`, `exists_coneStep_interior_coneL2Dist_lt`,
   `exists_coneStep_compact_interior_coneL2Dist_lt`,
   `exists_coneStep_isOpen_interior_coneL2Dist_lt`)**:
   finite-step ray maps supported on pairwise disjoint measurable, interior, compact, or open
   subsets approximate any $q \in L^2(M, \mathcal{C}(N))$ arbitrarily closely in `coneL2Dist δ`.

## Main declarations

- `MeasureTheory.wfrDist_conePushforwardMeasure_le_coneL2Dist`
- `Manifold.wfrDist_conePushforwardMeasure_le_coneL2Dist_coneAct`
- `MeasureTheory.coneStep`, `MeasureTheory.conePushforwardMeasure_coneStep`,
  `MeasureTheory.exists_coneStep_coneL2Dist_lt`
- `Manifold.exists_coneStep_interior_coneL2Dist_lt`,
  `Manifold.exists_coneStep_compact_interior_coneL2Dist_lt`,
  `Manifold.exists_coneStep_isOpen_interior_coneL2Dist_lt`
-/

public section

open Bundle Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Manifold NNReal

noncomputable section

/-! ### 1. Continuity Bound `wfrDist ≤ coneL2Dist` -/

namespace MeasureTheory

section ContinuityBound

private lemma coneSourceMeasure_restrict_rnDeriv_eq {M N : Type*} [MeasurableSpace M]
    {m : Measure M} [PseudoMetricSpace N] {S : Set M} (hS : MeasurableSet S)
    (q₁ q₂ : ConeL2 (N := N) m) :
    let ν₁ := (coneSourceMeasure q₁).restrict S
    let ν₂ := (coneSourceMeasure q₂).restrict S
    let τ := ν₁ + ν₂
    let s : M → ℝ := fun x ↦ (q₁ x).rad ^ 2 + (q₂ x).rad ^ 2
    τ = (m.restrict S).withDensity (fun x ↦ ENNReal.ofReal (s x)) ∧
      ν₁.rnDeriv τ =ᵐ[τ] (fun x ↦ ENNReal.ofReal ((q₁ x).rad ^ 2 / s x)) ∧
      ν₂.rnDeriv τ =ᵐ[τ] (fun x ↦ ENNReal.ofReal ((q₂ x).rad ^ 2 / s x)) := by
  intro ν₁ ν₂ τ s
  have h1m : Measurable fun x ↦ ENNReal.ofReal ((q₁ x).rad ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_rad_comp q₁).pow_const 2)
  have h2m : Measurable fun x ↦ ENNReal.ofReal ((q₂ x).rad ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_rad_comp q₂).pow_const 2)
  have hsm : Measurable fun x ↦ ENNReal.ofReal (s x) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_rad_comp q₁).pow_const 2).add ((measurable_rad_comp q₂).pow_const 2))
  have hν₁_eq : ν₁ = (m.restrict S).withDensity (fun x ↦ ENNReal.ofReal ((q₁ x).rad ^ 2)) := by
    dsimp only [ν₁]; rw [coneSourceMeasure_def, restrict_withDensity hS]
  have hν₂_eq : ν₂ = (m.restrict S).withDensity (fun x ↦ ENNReal.ofReal ((q₂ x).rad ^ 2)) := by
    dsimp only [ν₂]; rw [coneSourceMeasure_def, restrict_withDensity hS]
  have hτ_eq : τ = (m.restrict S).withDensity (fun x ↦ ENNReal.ofReal (s x)) := by
    dsimp only [τ]
    rw [hν₁_eq, hν₂_eq, ← withDensity_add_left h1m]
    congr 1; funext x
    exact (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  have hg₁m : Measurable fun x ↦ ENNReal.ofReal ((q₁ x).rad ^ 2 / s x) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_rad_comp q₁).pow_const 2).div
        (((measurable_rad_comp q₁).pow_const 2).add ((measurable_rad_comp q₂).pow_const 2)))
  have hg₂m : Measurable fun x ↦ ENNReal.ofReal ((q₂ x).rad ^ 2 / s x) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_rad_comp q₂).pow_const 2).div
        (((measurable_rad_comp q₁).pow_const 2).add ((measurable_rad_comp q₂).pow_const 2)))
  have hwd₁ : ν₁ = τ.withDensity (fun x ↦ ENNReal.ofReal ((q₁ x).rad ^ 2 / s x)) := by
    rw [hτ_eq, hν₁_eq]
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hsm _ hA
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    by_cases hs0 : s x = 0
    · have h10 : (q₁ x).rad ^ 2 = 0 := by
        have := sq_nonneg (q₁ x).rad; have := sq_nonneg (q₂ x).rad; dsimp only [s] at hs0; linarith
      simp [hs0, h10]
    · dsimp only [s]; exact (mul_div_cancel₀ _ hs0).symm
  have hwd₂ : ν₂ = τ.withDensity (fun x ↦ ENNReal.ofReal ((q₂ x).rad ^ 2 / s x)) := by
    rw [hτ_eq, hν₂_eq]
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hsm _ hA
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    by_cases hs0 : s x = 0
    · have h20 : (q₂ x).rad ^ 2 = 0 := by
        have := sq_nonneg (q₁ x).rad; have := sq_nonneg (q₂ x).rad; dsimp only [s] at hs0; linarith
      simp [hs0, h20]
    · dsimp only [s]; exact (mul_div_cancel₀ _ hs0).symm
  have : IsFiniteMeasure τ := inferInstance
  refine ⟨hτ_eq, ?_, ?_⟩
  · rw [hwd₁]; exact Measure.rnDeriv_withDensity τ hg₁m
  · rw [hwd₂]; exact Measure.rnDeriv_withDensity τ hg₂m

/-- **Cone-to-WFR continuity bound**: for every measure space `(M, m)`, second-countable Borel
pseudometric space `N`, `δ > 0`, `q₁, q₂ : ConeL2 m`, and basepoint `u₀ : N`,
`wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) ≤ coneL2Dist δ q₁ q₂`. -/
theorem wfrDist_conePushforwardMeasure_le_coneL2Dist
    {M N : Type*} [MeasurableSpace M] {m : Measure M} [PseudoMetricSpace N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ) (q₁ q₂ : ConeL2 (N := N) m) (u₀ : N) :
    wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) ≤
      coneL2Dist δ q₁ q₂ := by
  have : OpensMeasurableSpace (N × N) := inferInstance
  set u₁ : M → N := dirPart q₁ u₀
  set u₂ : M → N := dirPart q₂ u₀
  have hu₁ : Measurable u₁ := measurable_dirPart q₁ u₀
  have hu₂ : Measurable u₂ := measurable_dirPart q₂ u₀
  set Mpos : Set M := {x | 0 ≤ wfrKernel δ (u₁ x) (u₂ x)}
  have hMpos : MeasurableSet Mpos :=
    ((continuous_wfrKernel δ).measurable2 hu₁ hu₂) measurableSet_Ici
  set ρ : M → N × N := fun x ↦ (u₁ x, u₂ x)
  have hρ : Measurable ρ := hu₁.prodMk hu₂
  set diag : N → N × N := fun y ↦ (y, y)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  set ν₁ : Measure M := coneSourceMeasure q₁
  set ν₂ : Measure M := coneSourceMeasure q₂
  set ν₁pos : Measure M := ν₁.restrict Mpos
  set ν₂pos : Measure M := ν₂.restrict Mpos
  set γ₀pos : Measure (N × N) := ν₁pos.map ρ
  set γ₁pos : Measure (N × N) := ν₂pos.map ρ
  set γ₀neg : Measure (N × N) := ((ν₁.restrict Mposᶜ).map u₁).map diag
  set γ₁neg : Measure (N × N) := ((ν₂.restrict Mposᶜ).map u₂).map diag
  set γ₀ : Measure (N × N) := γ₀pos + γ₀neg
  set γ₁ : Measure (N × N) := γ₁pos + γ₁neg
  have hsc : IsSemiCoupling γ₀ γ₁
      (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) := ⟨by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hρ,
      Measure.map_map measurable_fst hdiag, Measure.map_map (measurable_fst.comp hdiag) hu₁]
    simp only [ρ, diag, Function.comp_def, conePushforwardMeasure_def]
    rw [← Measure.map_add _ _ hu₁, Measure.restrict_add_restrict_compl hMpos], by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hρ,
      Measure.map_map measurable_snd hdiag, Measure.map_map (measurable_snd.comp hdiag) hu₂]
    simp only [ρ, diag, Function.comp_def, conePushforwardMeasure_def]
    rw [← Measure.map_add _ _ hu₂, Measure.restrict_add_restrict_compl hMpos]⟩
  have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
  have : IsFiniteMeasure γ₀pos := isFiniteMeasure_of_le γ₀ (Measure.le_add_right le_rfl)
  have : IsFiniteMeasure γ₁pos := isFiniteMeasure_of_le γ₁ (Measure.le_add_right le_rfl)
  set τ : Measure M := ν₁pos + ν₂pos
  have : IsFiniteMeasure τ := inferInstance
  set ω : Measure (N × N) := τ.map ρ
  have : IsFiniteMeasure ω := Measure.isFiniteMeasure_map τ ρ
  set s : M → ℝ := fun x ↦ (q₁ x).rad ^ 2 + (q₂ x).rad ^ 2
  obtain ⟨hτ_eq, hrn₁, hrn₂⟩ := coneSourceMeasure_restrict_rnDeriv_eq hMpos q₁ q₂
  change τ = (m.restrict Mpos).withDensity (fun x ↦ ENNReal.ofReal (s x)) at hτ_eq
  set P : Set (N × N) := {z | 0 ≤ wfrKernel δ z.1 z.2}
  have hP : MeasurableSet P := (measurable_wfrKernel δ) measurableSet_Ici
  set K : N × N → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (max (wfrKernel δ z.1 z.2) 0)
  have hK : Measurable K := ((measurable_wfrKernel δ).max measurable_const).ennreal_ofReal
  have hpush := lintegral_sqrt_rnDeriv_mul_le_map
    (Measure.le_add_right le_rfl : ν₁pos ≤ τ).absolutelyContinuous
    (Measure.le_add_left le_rfl : ν₂pos ≤ τ).absolutelyContinuous hρ hK
  have hint_pos : Integrable (fun x ↦
      (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x)) (m.restrict Mpos) :=
    (integrable_rad_mul_wfrKernel δ u₀ q₁ q₂).restrict
  have hlhs_lin : ∫⁻ x, ENNReal.ofReal (Real.sqrt (ν₁pos.rnDeriv τ x).toReal *
      Real.sqrt (ν₂pos.rnDeriv τ x).toReal) * K (ρ x) ∂τ =
      ENNReal.ofReal (∫ x in Mpos,
        (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) ∂m) := by
    have h1 : ∫⁻ x, ENNReal.ofReal (Real.sqrt (ν₁pos.rnDeriv τ x).toReal *
        Real.sqrt (ν₂pos.rnDeriv τ x).toReal) * K (ρ x) ∂τ =
        ∫⁻ x, ENNReal.ofReal (Real.sqrt ((q₁ x).rad ^ 2 / s x) *
          Real.sqrt ((q₂ x).rad ^ 2 / s x)) * K (ρ x) ∂τ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn₁, hrn₂] with x hx1 hx2
      rw [hx1, hx2, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _)
        (sq_nonneg _))), ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _)
        (sq_nonneg _)))]
    have hsm : Measurable fun x ↦ ENNReal.ofReal (s x) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_rad_comp q₁).pow_const 2).add ((measurable_rad_comp q₂).pow_const 2))
    rw [h1, hτ_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hsm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ofReal_integral_eq_lintegral_ofReal hint_pos
        ((ae_restrict_iff' hMpos).2 (Eventually.of_forall fun x hx ↦
          mul_nonneg (mul_nonneg (MetricCone.rad_nonneg _) (MetricCone.rad_nonneg _)) hx))]
    refine lintegral_congr_ae ((ae_restrict_iff' hMpos).2 (Eventually.of_forall fun x hx ↦ ?_))
    dsimp only [Pi.mul_apply, K, ρ]
    rw [max_eq_left hx, ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    by_cases hs0 : s x = 0
    · have h10 : (q₁ x).rad = 0 := by
        have hsq1 : (q₁ x).rad ^ 2 = 0 := by
          have := sq_nonneg (q₁ x).rad; have := sq_nonneg (q₂ x).rad
          dsimp only [s] at hs0; linarith
        exact sq_eq_zero_iff.1 hsq1
      simp [hs0, h10]
    · have hs_pos : 0 < s x :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hs0)
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (MetricCone.rad_nonneg _), Real.sqrt_sq (MetricCone.rad_nonneg _)]
      have hsq : Real.sqrt (s x) * Real.sqrt (s x) = s x := Real.mul_self_sqrt hs_pos.le
      calc s x * ((q₁ x).rad / Real.sqrt (s x) * ((q₂ x).rad / Real.sqrt (s x)) *
            wfrKernel δ (u₁ x) (u₂ x))
          = (s x / (Real.sqrt (s x) * Real.sqrt (s x))) *
              ((q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x)) := by ring
        _ = (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) := by
            rw [hsq, div_self hs0, one_mul]
  have hω_pos : ∀ᵐ z ∂ω, 0 ≤ wfrKernel δ z.1 z.2 := by
    rw [ae_iff]; change ω Pᶜ = 0
    rw [Measure.map_apply hρ hP.compl,
      show ρ ⁻¹' Pᶜ = Mposᶜ by ext x; simp [P, Mpos, ρ]]
    simp [τ, ν₁pos, ν₂pos, Measure.restrict_apply' hMpos]
  have hrhs_lin : ∫⁻ z, ENNReal.ofReal (Real.sqrt ((ν₁pos.map ρ).rnDeriv ω z).toReal *
      Real.sqrt ((ν₂pos.map ρ).rnDeriv ω z).toReal) * K z ∂ω =
      ENNReal.ofReal (∫ z, Real.sqrt (γ₀pos.rnDeriv ω z).toReal *
        Real.sqrt (γ₁pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_wfrCross δ γ₀pos γ₁pos ω)
      (hω_pos.mono fun z hz ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz)]
    refine lintegral_congr_ae (hω_pos.mono fun z hz ↦ ?_)
    simp only [K, max_eq_left hz]
    exact (ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
  have hω_nn : 0 ≤ ∫ z, Real.sqrt (γ₀pos.rnDeriv ω z).toReal *
      Real.sqrt (γ₁pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω := by
    refine integral_nonneg_of_ae (hω_pos.mono fun z hz ↦ ?_)
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz
  have hcross_pos : ∫ x in Mpos,
      (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) ∂m ≤
      ∫ z, Real.sqrt (γ₀pos.rnDeriv ω z).toReal *
        Real.sqrt (γ₁pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω := by
    refine (ENNReal.ofReal_le_ofReal_iff hω_nn).1 ?_
    rw [← hlhs_lin, ← hrhs_lin]
    exact hpush
  set γ : Measure (N × N) := γ₀ + γ₁
  have hswitch : ∫ z, Real.sqrt (γ₀pos.rnDeriv ω z).toReal *
      Real.sqrt (γ₁pos.rnDeriv ω z).toReal * wfrKernel δ z.1 z.2 ∂ω =
      ∫ z, Real.sqrt (γ₀pos.rnDeriv γ z).toReal *
        Real.sqrt (γ₁pos.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2 ∂γ := by
    have hω₀ : γ₀pos ≪ ω :=
      (Measure.le_add_right le_rfl : ν₁pos ≤ τ).absolutelyContinuous.map hρ
    have hω₁ : γ₁pos ≪ ω :=
      (Measure.le_add_left le_rfl : ν₂pos ≤ τ).absolutelyContinuous.map hρ
    have hγ₀' : γ₀pos ≪ γ :=
      ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous
    have hγ₁' : γ₁pos ≪ γ :=
      ((Measure.le_add_right le_rfl).trans (Measure.le_add_left le_rfl)).absolutelyContinuous
    have h := (wfrFunctionalWith_eq_wfrFunctional δ (γ := ω) hω₀ hω₁).trans
      (wfrFunctionalWith_eq_wfrFunctional δ (γ := γ) hγ₀' hγ₁').symm
    rw [wfrFunctionalWith_def, wfrFunctionalWith_def] at h
    linarith [mul_left_cancel₀ (by positivity : (4 : ℝ) * δ ^ 2 ≠ 0) h]
  have hγ_pos : ∀ᵐ z ∂γ, 0 ≤ wfrKernel δ z.1 z.2 := by
    rw [ae_iff]; change γ Pᶜ = 0
    have hpc (ν : Measure M) : ((ν.restrict Mpos).map ρ) Pᶜ = 0 := by
      rw [Measure.map_apply hρ hP.compl, Measure.restrict_apply (hP.compl.preimage hρ)]
      have hemp : ρ ⁻¹' Pᶜ ∩ Mpos = ∅ := by ext x; simp [P, Mpos, ρ]
      rw [hemp, measure_empty]
    have hdp (ν : Measure N) : (ν.map diag) Pᶜ = 0 := by
      rw [Measure.map_apply hdiag hP.compl,
        show diag ⁻¹' Pᶜ = ∅ by ext y; simp [diag, P, wfrKernel_self], measure_empty]
    simp only [γ, γ₀, γ₁, γ₀pos, γ₁pos, γ₀neg, γ₁neg, ν₁pos, ν₂pos, add_apply, hpc, hdp, add_zero]
  have hmono : ∫ z, Real.sqrt (γ₀pos.rnDeriv γ z).toReal *
      Real.sqrt (γ₁pos.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2 ∂γ ≤
      ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal *
        Real.sqrt (γ₁.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2 ∂γ := by
    refine integral_mono_ae (integrable_wfrCross δ γ₀pos γ₁pos γ)
      (integrable_wfrCross δ γ₀ γ₁ γ) ?_
    filter_upwards [hγ_pos, Measure.rnDeriv_add γ₀pos γ₀neg γ, Measure.rnDeriv_add γ₁pos γ₁neg γ,
      Measure.rnDeriv_lt_top γ₀ γ, Measure.rnDeriv_lt_top γ₁ γ] with z hz h0z h1z hlt0 hlt1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul
        (Real.sqrt_le_sqrt (ENNReal.toReal_mono hlt0.ne (le_self_add.trans_eq h0z.symm)))
        (Real.sqrt_le_sqrt (ENNReal.toReal_mono hlt1.ne (le_self_add.trans_eq h1z.symm)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz
  have hdrop : ∫ x, (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) ∂m ≤
      ∫ x in Mpos, (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) ∂m := by
    rw [← integral_add_compl hMpos (integrable_rad_mul_wfrKernel δ u₀ q₁ q₂)]
    have hneg : ∫ x in Mposᶜ, (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) ∂m ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem hMpos.compl] with x hx
      have hlt : wfrKernel δ (u₁ x) (u₂ x) < 0 := not_le.1 hx
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (MetricCone.rad_nonneg _) (MetricCone.rad_nonneg _)) hlt.le
    linarith
  have hmass₀ : γ₀.real univ = ∫ x, (q₁ x).rad ^ 2 ∂m := by
    have h1 : γ₀.real univ = (conePushforwardMeasure q₁ u₀).real univ := by
      rw [← hsc.1, Measure.real, Measure.real, Measure.map_apply measurable_fst .univ,
        preimage_univ]
    rw [h1, conePushforwardMeasure_real_apply q₁ u₀ .univ, preimage_univ, Measure.restrict_univ]
  have hmass₁ : γ₁.real univ = ∫ x, (q₂ x).rad ^ 2 ∂m := by
    have h1 : γ₁.real univ = (conePushforwardMeasure q₂ u₀).real univ := by
      rw [← hsc.2, Measure.real, Measure.real, Measure.map_apply measurable_snd .univ,
        preimage_univ]
    rw [h1, conePushforwardMeasure_real_apply q₂ u₀ .univ, preimage_univ, Measure.restrict_univ]
  have hfunc_le : wfrFunctional δ γ₀ γ₁ ≤ coneL2Dist δ q₁ q₂ ^ 2 := by
    rw [wfrFunctional_def, wfrFunctionalWith_def, coneL2Dist_sq_eq_add_sub hδ u₀ q₁ q₂,
      hmass₀, hmass₁]
    have hcross : ∫ x, (q₁ x).rad * (q₂ x).rad * wfrKernel δ (u₁ x) (u₂ x) ∂m ≤
        ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal *
          Real.sqrt (γ₁.rnDeriv γ z).toReal * wfrKernel δ z.1 z.2 ∂γ :=
      hdrop.trans (hcross_pos.trans (hswitch.symm ▸ hmono))
    have h4 : (0 : ℝ) ≤ 4 * δ ^ 2 := by positivity
    nlinarith
  calc wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀)
      ≤ Real.sqrt (wfrFunctional δ γ₀ γ₁) := wfrDist_le_sqrt_wfrFunctional δ hsc
    _ ≤ Real.sqrt (coneL2Dist δ q₁ q₂ ^ 2) := Real.sqrt_le_sqrt hfunc_le
    _ = coneL2Dist δ q₁ q₂ := Real.sqrt_sq (coneL2Dist_nonneg δ q₁ q₂)

end ContinuityBound

end MeasureTheory

/-! ### 2. Gauge-Invariant Upper Bound `wfrDist ≤ coneL2Dist q₁ (coneAct q₂ γ)` -/

namespace Manifold

section GaugeUpperBound

/-- **Gauge-invariant continuity upper bound**: for any oriented bi-Lipschitz homeomorphism
`γ : OrientedBiLipDiffeo o`,
`wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) ≤`
`coneL2Dist δ q₁ (coneAct q₂ γ)`. -/
theorem wfrDist_conePushforwardMeasure_le_coneL2Dist_coneAct
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {o : TauCeti.Manifold.Orientation I M ι}
    [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {δ : ℝ} (hδ : 0 < δ)
    (q₁ q₂ : ConeL2 (N := N) (TauCeti.riemannianVolume I M))
    (γ : OrientedBiLipDiffeo o) (u₀ : N) :
    wfrDist δ (conePushforwardMeasure q₁ u₀) (conePushforwardMeasure q₂ u₀) ≤
      coneL2Dist δ q₁ (coneAct q₂ γ) := by
  rw [← conePushforwardMeasure_coneAct q₂ γ u₀]
  exact wfrDist_conePushforwardMeasure_le_coneL2Dist hδ q₁ (coneAct q₂ γ) u₀

end GaugeUpperBound

end Manifold

/-! ### 3. Finite-Step Cone Maps and $L^2$ Density -/

namespace MeasureTheory

section ConeStep

/-- A finite-step `ConeL2` map taking constant ray value `.ray (u i) (r i) (hr i)` on each of
finitely many pairwise disjoint measurable sets `S i` of finite `m`-measure, and `.vertex`
outside `⋃ i, S i`. -/
@[expose] def coneStep {M N : Type*} [MeasurableSpace M] (m : Measure M)
    [PseudoMetricSpace N] {n : ℕ} (S : Fin n → Set M) (hSm : ∀ i, MeasurableSet (S i))
    (hSd : Pairwise (Disjoint on S)) (hSfin : ∀ i, m (S i) < ∞)
    (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ConeL2 (N := N) m where
  toFun x := by
    classical
    exact if h : ∃ i, x ∈ S i then .ray (u h.choose) (r h.choose) (hr h.choose) else .vertex
  measurable_toFun := by
    classical
    let : MeasurableSpace (MetricCone N) := MetricCone.instMeasurableSpace
    intro s hs
    let f : M → MetricCone N := fun x ↦
      if h : ∃ i, x ∈ S i then .ray (u h.choose) (r h.choose) (hr h.choose) else .vertex
    have huniq : ∀ x i, x ∈ S i → f x = .ray (u i) (r i) (hr i) := fun x i hxi ↦ by
      have hex : ∃ j, x ∈ S j := ⟨i, hxi⟩
      simp only [f, hex, ↓reduceDIte]
      have hEq : hex.choose = i := by
        by_contra hne
        exact (hSd hne).notMem_of_mem_left hex.choose_spec hxi
      simp [hEq]
    have hpre : f ⁻¹' s =
        (⋃ (i : Fin n) (_ : MetricCone.ray (u i) (r i) (hr i) ∈ s), S i) ∪
          (if (.vertex : MetricCone N) ∈ s then (⋃ i : Fin n, S i)ᶜ else ∅) := by
      ext x; constructor
      · intro hxs
        change f x ∈ s at hxs
        by_cases hex : ∃ i, x ∈ S i
        · obtain ⟨i, hxi⟩ := hex
          rw [huniq x i hxi] at hxs
          exact Or.inl (mem_iUnion₂.2 ⟨i, hxs, hxi⟩)
        · push Not at hex
          have hfx : f x = .vertex := by simp [f, hex]
          rw [hfx] at hxs
          exact Or.inr (by simp [hxs, hex])
      · rintro (hx | hx)
        · obtain ⟨i, his, hxi⟩ := mem_iUnion₂.1 hx
          change f x ∈ s
          rwa [huniq x i hxi]
        · split_ifs at hx with hv
          · have hnot : ¬ ∃ i, x ∈ S i := by simpa using hx
            have hfx : f x = .vertex := by simp [f, hnot]
            change f x ∈ s; rwa [hfx]
          · exact False.elim hx
    change MeasurableSet (f ⁻¹' s)
    rw [hpre]
    refine (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hSm i).union ?_
    split_ifs
    · exact (MeasurableSet.iUnion hSm).compl
    · exact MeasurableSet.empty
  integrable_rad_sq := by
    classical
    have heq : (fun x ↦ (if h : ∃ i, x ∈ S i
        then (MetricCone.ray (u h.choose) (r h.choose) (hr h.choose)) else .vertex).rad ^ 2) =
        fun x ↦ ∑ i : Fin n, (S i).indicator (fun _ ↦ r i ^ 2) x := by
      funext x
      by_cases hex : ∃ i, x ∈ S i
      · obtain ⟨i, hxi⟩ := hex
        have hex' : ∃ j, x ∈ S j := ⟨i, hxi⟩
        have hEq : hex'.choose = i := by
          by_contra hne
          exact (hSd hne).notMem_of_mem_left hex'.choose_spec hxi
        simp only [hex', ↓reduceDIte, MetricCone.rad_ray, hEq]
        rw [Finset.sum_eq_single i]
        · simp [indicator_of_mem hxi]
        · intro j _ hji
          exact indicator_of_notMem ((hSd hji).notMem_of_mem_right hxi) _
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · push Not at hex
        simp [hex, Finset.sum_eq_zero]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    rw [integrable_indicator_iff (hSm i)]
    exact integrableOn_const (hs := (hSfin i).ne)

lemma coneStep_apply_of_mem {M N : Type*} [MeasurableSpace M] {m : Measure M}
    [PseudoMetricSpace N] {n : ℕ} {S : Fin n → Set M} {hSm : ∀ i, MeasurableSet (S i)}
    {hSd : Pairwise (Disjoint on S)} {hSfin : ∀ i, m (S i) < ∞}
    {u : Fin n → N} {r : Fin n → ℝ} {hr : ∀ i, 0 < r i} {i : Fin n} {x : M} (hx : x ∈ S i) :
    coneStep m S hSm hSd hSfin u r hr x = .ray (u i) (r i) (hr i) := by
  classical
  have hex : ∃ j, x ∈ S j := ⟨i, hx⟩
  change (if h : ∃ j, x ∈ S j
    then MetricCone.ray (u h.choose) (r h.choose) (hr h.choose) else MetricCone.vertex) = _
  simp only [hex, ↓reduceDIte]
  have hEq : hex.choose = i := by
    by_contra hne
    exact (hSd hne).notMem_of_mem_left hex.choose_spec hx
  simp [hEq]

lemma coneStep_apply_of_notMem {M N : Type*} [MeasurableSpace M] {m : Measure M}
    [PseudoMetricSpace N] {n : ℕ} {S : Fin n → Set M} {hSm : ∀ i, MeasurableSet (S i)}
    {hSd : Pairwise (Disjoint on S)} {hSfin : ∀ i, m (S i) < ∞}
    {u : Fin n → N} {r : Fin n → ℝ} {hr : ∀ i, 0 < r i} {x : M} (hx : ∀ i, x ∉ S i) :
    coneStep m S hSm hSd hSfin u r hr x = .vertex := by
  classical
  have hnot : ¬ ∃ i, x ∈ S i := by push Not; exact hx
  change (if h : ∃ j, x ∈ S j
    then MetricCone.ray (u h.choose) (r h.choose) (hr h.choose) else MetricCone.vertex) = _
  simp only [hnot, ↓reduceDIte]

/-- Explicit formula for `conePushforwardMeasure` of a `coneStep` map as a finite sum of weighted
Dirac measures. -/
theorem conePushforwardMeasure_coneStep {M N : Type*} [MeasurableSpace M] {m : Measure M}
    [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    {n : ℕ} (S : Fin n → Set M) (hSm : ∀ i, MeasurableSet (S i))
    (hSd : Pairwise (Disjoint on S)) (hSfin : ∀ i, m (S i) < ∞)
    (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (u₀ : N) :
    conePushforwardMeasure (coneStep m S hSm hSd hSfin u r hr) u₀ =
      ∑ i : Fin n, ENNReal.ofReal (r i ^ 2 * m.real (S i)) • Measure.dirac (u i) := by
  set q := coneStep m S hSm hSd hSfin u r hr
  refine Measure.ext fun A hA ↦ ?_
  rw [conePushforwardMeasure_apply q u₀ hA,
    coneSourceMeasure_apply q (hA.preimage (measurable_dirPart q u₀))]
  have hdisj : Pairwise (Disjoint on fun i : Fin n ↦ dirPart q u₀ ⁻¹' A ∩ S i) := fun i j hij ↦
    (hSd hij).mono inter_subset_right inter_subset_right
  have hsplit : (dirPart q u₀ ⁻¹' A) ∩ (⋃ i : Fin n, S i) =
      ⋃ i : Fin n, (dirPart q u₀ ⁻¹' A ∩ S i) := inter_iUnion _ _
  have hzero_out : ∫⁻ x in (dirPart q u₀ ⁻¹' A) ∩ (⋃ i : Fin n, S i)ᶜ,
      ENNReal.ofReal ((q x).rad ^ 2) ∂m = 0 := by
    refine setLIntegral_eq_zero ((hA.preimage (measurable_dirPart q u₀)).inter
      (MeasurableSet.iUnion hSm).compl) fun x hx ↦ ?_
    have hnot : ∀ i, x ∉ S i := by simpa using hx.2
    simp [q, coneStep_apply_of_notMem hnot]
  have hcompl : ∫⁻ x in dirPart q u₀ ⁻¹' A, ENNReal.ofReal ((q x).rad ^ 2) ∂m =
      ∫⁻ x in (dirPart q u₀ ⁻¹' A) ∩ (⋃ i : Fin n, S i),
        ENNReal.ofReal ((q x).rad ^ 2) ∂m := by
    have h := lintegral_inter_add_sdiff (f := fun x ↦ ENNReal.ofReal ((q x).rad ^ 2)) (μ := m)
      (dirPart q u₀ ⁻¹' A) (MeasurableSet.iUnion hSm)
    rw [sdiff_eq, hzero_out, add_zero] at h
    exact h.symm
  rw [hcompl, hsplit, lintegral_iUnion (fun i ↦ (hA.preimage (measurable_dirPart q u₀)).inter
      (hSm i)) hdisj, tsum_fintype]
  have hrhs : (∑ i : Fin n, ENNReal.ofReal (r i ^ 2 * m.real (S i)) • Measure.dirac (u i)) A =
      ∑ i : Fin n, (ENNReal.ofReal (r i ^ 2 * m.real (S i)) • Measure.dirac (u i)) A := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hui : u i ∈ A
  · have hinter : dirPart q u₀ ⁻¹' A ∩ S i = S i := inter_eq_right.2 fun x hx ↦ by
      simp [dirPart_def, q, coneStep_apply_of_mem hx, hui]
    rw [hinter]
    have hcon : ∫⁻ x in S i, ENNReal.ofReal ((q x).rad ^ 2) ∂m =
        ∫⁻ _ in S i, ENNReal.ofReal (r i ^ 2) ∂m :=
      setLIntegral_congr_fun (hSm i) fun x hx ↦ by
        simp [q, coneStep_apply_of_mem hx]
    rw [hcon, setLIntegral_const, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hA, indicator_of_mem hui, Pi.one_apply, mul_one,
      ENNReal.ofReal_mul (sq_nonneg _), Measure.real, ENNReal.ofReal_toReal (hSfin i).ne,
      mul_comm]
  · have hinter : dirPart q u₀ ⁻¹' A ∩ S i = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hxA hxS
      simp only [dirPart_def, q, coneStep_apply_of_mem hxS, MetricCone.dirOr_ray] at hxA
      exact hui hxA
    rw [hinter]
    simp [smul_apply, Measure.dirac_apply' _ hA, indicator_of_notMem hui]

private lemma coneL2Dist_coneStep_replace_le {M N : Type*} [MeasurableSpace M] {m : Measure M}
    [PseudoMetricSpace N] [SecondCountableTopology N] {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ}
    {S S' : Fin n → Set M} (hSm : ∀ i, MeasurableSet (S i)) (hSd : Pairwise (Disjoint on S))
    (hSfin : ∀ i, m (S i) < ∞) (hS'm : ∀ i, MeasurableSet (S' i))
    (hS'd : Pairwise (Disjoint on S')) (hS'fin : ∀ i, m (S' i) < ∞)
    (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    coneL2Dist δ (coneStep m S hSm hSd hSfin u r hr)
        (coneStep m S' hS'm hS'd hS'fin u r hr) ^ 2 ≤
      ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (S i) (S' i)) := by
  set q := coneStep m S hSm hSd hSfin u r hr
  set q' := coneStep m S' hS'm hS'd hS'fin u r hr
  rw [coneL2Dist_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hdom : ∀ x, coneScaledDist δ (q x) (q' x) ^ 2 ≤
      ∑ i : Fin n, (symmDiff (S i) (S' i)).indicator (fun _ ↦ 8 * δ ^ 2 * r i ^ 2) x := by
    intro x
    by_cases h1 : ∃ i, x ∈ S i <;> by_cases h2 : ∃ j, x ∈ S' j
    · obtain ⟨i, hxi⟩ := h1; obtain ⟨j, hxj⟩ := h2
      by_cases hij : i = j
      · subst hij
        rw [coneStep_apply_of_mem hxi, coneStep_apply_of_mem hxj, coneScaledDist_self,
          zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
      · have hxSi : x ∈ symmDiff (S i) (S' i) :=
          Or.inl ⟨hxi, fun hx' ↦ hij (hS'd.eq (Set.not_disjoint_iff.2 ⟨x, hx', hxj⟩))⟩
        have hxSj : x ∈ symmDiff (S j) (S' j) :=
          Or.inr ⟨hxj, fun hx ↦ hij (hSd.eq (Set.not_disjoint_iff.2 ⟨x, hxi, hx⟩))⟩
        have hle_sum : 8 * δ ^ 2 * r i ^ 2 + 8 * δ ^ 2 * r j ^ 2 ≤
            ∑ k : Fin n, (symmDiff (S k) (S' k)).indicator (fun _ ↦ 8 * δ ^ 2 * r k ^ 2) x := by
          have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun k ↦ (symmDiff (S k) (S' k)).indicator (fun _ ↦ 8 * δ ^ 2 * r k ^ 2) x)
            fun k _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) x
          rw [Finset.sum_pair hij, indicator_of_mem hxSi, indicator_of_mem hxSj] at hpair
          exact hpair
        have htri : coneScaledDist δ (q x) (q' x) ≤ 2 * δ * (r i + r j) := by
          rw [coneStep_apply_of_mem hxi, coneStep_apply_of_mem hxj]
          simpa [MetricCone.rad_ray] using coneScaledDist_le_add_rad hδ
            (.ray (u i) (r i) (hr i)) (.ray (u j) (r j) (hr j))
        have hsq := pow_le_pow_left₀ (coneScaledDist_nonneg _ _ _) htri 2
        have h2sq : (2 * δ * (r i + r j)) ^ 2 ≤ 8 * δ ^ 2 * r i ^ 2 + 8 * δ ^ 2 * r j ^ 2 := by
          have : 8 * δ ^ 2 * r i ^ 2 + 8 * δ ^ 2 * r j ^ 2 - (2 * δ * (r i + r j)) ^ 2 =
              4 * δ ^ 2 * (r i - r j) ^ 2 := by ring
          nlinarith [sq_nonneg (r i - r j), sq_nonneg δ]
        exact hsq.trans (h2sq.trans hle_sum)
    · obtain ⟨i, hxi⟩ := h1
      push Not at h2
      have hxSi : x ∈ symmDiff (S i) (S' i) := Or.inl ⟨hxi, h2 i⟩
      rw [coneStep_apply_of_mem hxi, coneStep_apply_of_notMem h2,
        coneScaledDist_ray_vertex hδ]
      have hterm : (2 * δ * r i) ^ 2 ≤
          (symmDiff (S i) (S' i)).indicator (fun _ ↦ 8 * δ ^ 2 * r i ^ 2) x := by
        rw [indicator_of_mem hxSi]
        nlinarith [sq_nonneg (δ * r i)]
      exact hterm.trans (Finset.single_le_sum (f := fun k ↦
          (symmDiff (S k) (S' k)).indicator (fun _ ↦ 8 * δ ^ 2 * r k ^ 2) x)
        (fun k _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) (Finset.mem_univ i))
    · push Not at h1
      obtain ⟨j, hxj⟩ := h2
      have hxSj : x ∈ symmDiff (S j) (S' j) := Or.inr ⟨hxj, h1 j⟩
      rw [coneStep_apply_of_notMem h1, coneStep_apply_of_mem hxj,
        coneScaledDist_vertex_ray hδ]
      have hterm : (2 * δ * r j) ^ 2 ≤
          (symmDiff (S j) (S' j)).indicator (fun _ ↦ 8 * δ ^ 2 * r j ^ 2) x := by
        rw [indicator_of_mem hxSj]
        nlinarith [sq_nonneg (δ * r j)]
      exact hterm.trans (Finset.single_le_sum (f := fun k ↦
          (symmDiff (S k) (S' k)).indicator (fun _ ↦ 8 * δ ^ 2 * r k ^ 2) x)
        (fun k _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) (Finset.mem_univ j))
    · push Not at h1 h2
      rw [coneStep_apply_of_notMem h1, coneStep_apply_of_notMem h2, coneScaledDist_self,
        zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  have hint_lhs : Integrable (fun x ↦ coneScaledDist δ (q x) (q' x) ^ 2) m :=
    integrable_coneScaledDist_sq hδ q q'
  have hint_term (i : Fin n) :
      Integrable (fun x ↦ (symmDiff (S i) (S' i)).indicator (fun _ ↦ 8 * δ ^ 2 * r i ^ 2) x) m := by
    rw [integrable_indicator_iff ((hSm i).symmDiff (hS'm i))]
    refine integrableOn_const (hs := ?_)
    exact ((measure_mono symmDiff_subset_union).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hSfin i, hS'fin i⟩))).ne
  have hint_rhs : Integrable (fun x ↦
      ∑ i : Fin n, (symmDiff (S i) (S' i)).indicator (fun _ ↦ 8 * δ ^ 2 * r i ^ 2) x) m :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_term i
  calc ∫ x, coneScaledDist δ (q x) (q' x) ^ 2 ∂m
      ≤ ∫ x, ∑ i : Fin n,
          (symmDiff (S i) (S' i)).indicator (fun _ ↦ 8 * δ ^ 2 * r i ^ 2) x ∂m :=
        integral_mono hint_lhs hint_rhs hdom
    _ = ∑ i : Fin n, ∫ x,
          (symmDiff (S i) (S' i)).indicator (fun _ ↦ 8 * δ ^ 2 * r i ^ 2) x ∂m :=
        integral_finsetSum Finset.univ fun i _ ↦ hint_term i
    _ = ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (S i) (S' i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_indicator ((hSm i).symmDiff (hS'm i)), setIntegral_const, smul_eq_mul,
          mul_comm]

/-- **Density of finite-step `coneStep` maps in `ConeL2 m`**: for any measure space `(M, m)`,
second-countable pseudometric space `N`, `δ > 0`, `q : ConeL2 m`, and `ε > 0`, there exists a
`coneStep` map within `ε` of `q` in `coneL2Dist δ`. -/
theorem exists_coneStep_coneL2Dist_lt {M N : Type*} [MeasurableSpace M] (m : Measure M)
    [PseudoMetricSpace N] [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ)
    (q : ConeL2 (N := N) m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Fin n → Set M) (hSm : ∀ i, MeasurableSet (S i))
      (hSd : Pairwise (Disjoint on S)) (hSfin : ∀ i, m (S i) < ∞)
      (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i),
      coneL2Dist δ q (coneStep m S hSm hSd hSfin u r hr) < ε := by
  classical
  let : MeasurableSpace (MetricCone N) := MetricCone.instMeasurableSpace
  have : BorelSpace (MetricCone N) := MetricCone.instBorelSpace
  let g : ℕ → SimpleFunc M (MetricCone N) := fun k ↦
    SimpleFunc.approxOn q.toFun q.measurable_toFun Set.univ .vertex (mem_univ _) k
  let C : ℝ := 2 * δ * max 1 (Real.pi / 2 * max 1 (2 * δ)⁻¹)
  have hC : 0 ≤ C := by positivity [Real.pi_pos]
  have hbound (k : ℕ) (x : M) : coneScaledDist δ (q x) (g k x) ^ 2 ≤ C ^ 2 * (q x).rad ^ 2 := by
    have h1 := coneScaledDist_le_mul_dist hδ (q x) (g k x)
    have h2 : dist (g k x) (q x) ≤ dist (.vertex : MetricCone N) (q x) := by
      have h := SimpleFunc.edist_approxOn_le q.measurable_toFun
        (mem_univ (.vertex : MetricCone N)) x k
      rw [edist_dist, edist_dist] at h
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h
    rw [dist_comm, MetricCone.dist_vertex_left] at h2
    have h3 : coneScaledDist δ (q x) (g k x) ≤ C * (q x).rad :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    have hsq := pow_le_pow_left₀ (coneScaledDist_nonneg _ _ _) h3 2
    rwa [mul_pow] at hsq
  have hlim_pt (x : M) : Tendsto (fun k ↦ coneScaledDist δ (q x) (g k x) ^ 2) atTop (𝓝 0) := by
    have hg_lim : Tendsto (fun k ↦ g k x) atTop (𝓝 (q x)) :=
      SimpleFunc.tendsto_approxOn q.measurable_toFun (mem_univ _) (by simp)
    have hcont : Continuous (fun z : MetricCone N ↦ coneScaledDist δ (q x) z ^ 2) :=
      ((continuous_coneScaledDist δ).comp (continuous_const.prodMk continuous_id)).pow 2
    have h0 : coneScaledDist δ (q x) (q x) ^ 2 = 0 := by simp
    exact h0 ▸ (hcont.tendsto _).comp hg_lim
  have hmeas_fn (k : ℕ) : AEStronglyMeasurable (fun x ↦ coneScaledDist δ (q x) (g k x) ^ 2) m := by
    have hcont : Continuous fun p : MetricCone N × MetricCone N ↦ coneScaledDist δ p.1 p.2 ^ 2 :=
      (continuous_coneScaledDist δ).pow 2
    exact (hcont.measurable.comp (q.measurable_toFun.prodMk (g k).measurable)).aestronglyMeasurable
  have hlim_int : Tendsto (fun k ↦ ∫ x, coneScaledDist δ (q x) (g k x) ^ 2 ∂m) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x ↦ C ^ 2 * (q x).rad ^ 2)
      hmeas_fn (q.integrable_rad_sq.const_mul (C ^ 2))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound k x)
      (Eventually.of_forall hlim_pt)
    simpa only [integral_zero] using h
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlim_int (ε ^ 2) (sq_pos_of_pos hε)
  let R : Finset (MetricCone N) := (g k).range.erase .vertex
  let n : ℕ := R.card
  let e : Fin n ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let c : Fin n → MetricCone N := fun i ↦ (e i).1
  have hc_ne (i : Fin n) : c i ≠ .vertex :=
    Finset.ne_of_mem_erase ((e i).2 : c i ∈ (g k).range.erase .vertex)
  have hc_pos (i : Fin n) : 0 < (c i).rad :=
    lt_of_le_of_ne (MetricCone.rad_nonneg _)
      (Ne.symm fun h0 ↦ hc_ne i (MetricCone.rad_eq_zero_iff.1 h0))
  let S : Fin n → Set M := fun i ↦ g k ⁻¹' {c i}
  have hSm (i : Fin n) : MeasurableSet (S i) := (g k).measurableSet_preimage {c i}
  have hSd : Pairwise (Disjoint on S) := fun i j hij ↦ by
    refine Set.disjoint_left.2 fun x hxi hxj ↦ hij ?_
    have hceq : c i = c j := (mem_singleton_iff.1 hxi).symm.trans (mem_singleton_iff.1 hxj)
    exact e.injective (Subtype.ext hceq)
  have hSfin (i : Fin n) : m (S i) < ∞ := by
    have hrad_le (x : M) : (g k x).rad ≤ 2 * (q x).rad := by
      have h := SimpleFunc.edist_approxOn_y0_le q.measurable_toFun
        (mem_univ (.vertex : MetricCone N)) x k
      have h' : dist (.vertex : MetricCone N) (g k x) ≤
          dist (.vertex : MetricCone N) (q x) + dist (.vertex : MetricCone N) (q x) := by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at h
        exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg dist_nonneg)).1 h
      rw [MetricCone.dist_vertex_left, MetricCone.dist_vertex_left] at h'
      linarith
    have hlint_fin : ∫⁻ x, ENNReal.ofReal (4 * (q x).rad ^ 2) ∂m < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (q.integrable_rad_sq.const_mul 4)
        (Eventually.of_forall fun x ↦ by positivity)]
      exact ENNReal.ofReal_lt_top
    have hle_lint : ENNReal.ofReal ((c i).rad ^ 2) * m (S i) ≤
        ∫⁻ x, ENNReal.ofReal (4 * (q x).rad ^ 2) ∂m := by
      calc ENNReal.ofReal ((c i).rad ^ 2) * m (S i)
          = ∫⁻ _ in S i, ENNReal.ofReal ((c i).rad ^ 2) ∂m := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in S i, ENNReal.ofReal (4 * (q x).rad ^ 2) ∂m := by
            refine setLIntegral_mono' (hSm i) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            have hgx : g k x = c i := hx
            have h1 := hrad_le x; rw [hgx] at h1
            have hsq := pow_le_pow_left₀ (MetricCone.rad_nonneg _) h1 2
            nlinarith
        _ ≤ ∫⁻ x, ENNReal.ofReal (4 * (q x).rad ^ 2) ∂m := setLIntegral_le_lintegral _ _
    have hpos_r : ENNReal.ofReal ((c i).rad ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hc_pos i))).ne'
    have hmul_lt := hle_lint.trans_lt hlint_fin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpos_r] at hmul_lt
    exact (lt_irrefl ∞) hmul_lt
  have hc_ray (i : Fin n) : ∃ (u : N) (r : ℝ) (hr : 0 < r), c i = .ray u r hr := by
    cases h : c i with
    | vertex => exact absurd h (hc_ne i)
    | ray u r hr => exact ⟨u, r, hr, rfl⟩
  let u : Fin n → N := fun i ↦ (hc_ray i).choose
  let r : Fin n → ℝ := fun i ↦ (hc_ray i).choose_spec.choose
  have hr (i : Fin n) : 0 < r i := (hc_ray i).choose_spec.choose_spec.choose
  have hc_eq (i : Fin n) : c i = .ray (u i) (r i) (hr i) :=
    (hc_ray i).choose_spec.choose_spec.choose_spec
  let q' := coneStep m S hSm hSd hSfin u r hr
  have hq'_eq (x : M) : q' x = g k x := by
    by_cases hv : g k x = .vertex
    · have hnot : ∀ i : Fin n, x ∉ S i := fun i hxi ↦ by
        have h1 : g k x = c i := hxi
        rw [hv] at h1
        exact hc_ne i h1.symm
      rw [coneStep_apply_of_notMem hnot, hv]
    · have hmem : g k x ∈ R := Finset.mem_erase.2 ⟨hv, (g k).mem_range_self x⟩
      let i : Fin n := e.symm ⟨g k x, hmem⟩
      have hxi : x ∈ S i := by
        change g k x = c i
        simp [c, i]
      rw [coneStep_apply_of_mem hxi, ← hc_eq i]
      simp [c, i]
  refine ⟨n, S, hSm, hSd, hSfin, u, r, hr, ?_⟩
  rw [coneL2Dist_def]
  have heq_int : ∫ x, coneScaledDist δ (q x) (q' x) ^ 2 ∂m =
      ∫ x, coneScaledDist δ (q x) (g k x) ^ 2 ∂m := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hq'_eq x]
  have hlt := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
  rw [heq_int, ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hlt

end ConeStep

end MeasureTheory

/-! ### 4. Manifold Interior, Compact, and Open `coneStep` Approximation -/

namespace Manifold

section ManifoldConeStep

private lemma manifold_regular_riemannianVolume
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    Measure.Regular (TauCeti.riemannianVolume I M) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hcp (x : M) : ∃ K, IsCompact K ∧ K ∈ 𝓝 x := exists_compact_mem_nhds x
  obtain ⟨t, ht, hcov⟩ :=
    LindelofSpace.elim_nhds_subcover (fun x ↦ (hcp x).choose) (fun x ↦ (hcp x).choose_spec.2)
  have hsig : IsSigmaCompact (univ : Set M) := by
    rw [← hcov, biUnion_eq_iUnion]
    have : Countable t := ht
    exact isSigmaCompact_iUnion (fun x : t ↦ (hcp x).choose)
      fun x : t ↦ (hcp x).choose_spec.1.isSigmaCompact
  have : SigmaCompactSpace M := isSigmaCompact_univ_iff.1 hsig
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : T3Space M := inferInstance
  have : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- **Interior finite-step density in `ConeL2 (TauCeti.riemannianVolume I M)`**: any `q` can be
approximated in `coneL2Dist δ` by a `coneStep` map supported on finitely many pairwise disjoint
measurable subsets of `I.interior M`. -/
theorem exists_coneStep_interior_coneL2Dist_lt
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [PseudoMetricSpace N] [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ)
    (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (S : Fin n → Set M) (hSm : ∀ i, MeasurableSet (S i))
      (hSd : Pairwise (Disjoint on S))
      (hSfin : ∀ i, TauCeti.riemannianVolume I M (S i) < ∞)
      (_ : ∀ i, S i ⊆ I.interior M) (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i),
      coneL2Dist δ q (coneStep (TauCeti.riemannianVolume I M) S hSm hSd hSfin u r hr) < ε := by
  let m := TauCeti.riemannianVolume I M
  obtain ⟨n, S₀, hS₀m, hS₀d, hS₀fin, u, r, hr, hlt⟩ := exists_coneStep_coneL2Dist_lt m hδ q hε
  let S : Fin n → Set M := fun i ↦ S₀ i ∩ I.interior M
  have hSm (i : Fin n) : MeasurableSet (S i) :=
    (hS₀m i).inter (I.isOpen_interior (M := M) one_ne_zero).measurableSet
  have hSd : Pairwise (Disjoint on S) := fun i j hij ↦
    (hS₀d hij).mono inter_subset_left inter_subset_left
  have hSfin (i : Fin n) : m (S i) < ∞ := (measure_mono inter_subset_left).trans_lt (hS₀fin i)
  have hSint (i : Fin n) : S i ⊆ I.interior M := inter_subset_right
  have hzero (i : Fin n) : m (symmDiff (S₀ i) (S i)) = 0 := by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have hsub : symmDiff (S₀ i) (S i) ⊆ I.boundary M := by
      intro x hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · by_contra hnb
        have hxi : x ∈ I.interior M := by rwa [← I.compl_boundary]
        exact hx2 ⟨hx1, hxi⟩
      · exact False.elim (hx2 hx1.1)
    exact measure_mono_null hsub
      (TauCeti.isNullSet_boundary (I := I) (M := M)).riemannianVolume_eq_zero
  have hdiff : coneL2Dist δ (coneStep m S₀ hS₀m hS₀d hS₀fin u r hr)
      (coneStep m S hSm hSd hSfin u r hr) = 0 := by
    have hsq := coneL2Dist_coneStep_replace_le hδ.le hS₀m hS₀d hS₀fin hSm hSd hSfin u r hr
    have hsum0 : (∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (S₀ i) (S i))) = 0 := by
      simp [Measure.real, hzero]
    rw [hsum0] at hsq
    have hle0 : coneL2Dist δ (coneStep m S₀ hS₀m hS₀d hS₀fin u r hr)
        (coneStep m S hSm hSd hSfin u r hr) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 < coneL2Dist δ (coneStep m S₀ hS₀m hS₀d hS₀fin u r hr)
          (coneStep m S hSm hSd hSfin u r hr) ^ 2 := sq_pos_of_pos hpos
      linarith
    exact le_antisymm hle0 (coneL2Dist_nonneg _ _ _)
  refine ⟨n, S, hSm, hSd, hSfin, hSint, u, r, hr, ?_⟩
  have htri := coneL2Dist_triangle hδ.le q (coneStep m S₀ hS₀m hS₀d hS₀fin u r hr)
    (coneStep m S hSm hSd hSfin u r hr)
  linarith

/-- **Compact interior finite-step density in `ConeL2 (TauCeti.riemannianVolume I M)`**: on a
Hausdorff manifold, any `q` can be approximated in `coneL2Dist δ` by a `coneStep` map supported on
finitely many pairwise disjoint compact subsets of `I.interior M`. -/
theorem exists_coneStep_compact_interior_coneL2Dist_lt
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [PseudoMetricSpace N] [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ)
    (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (K : Fin n → Set M) (hKc : ∀ i, IsCompact (K i))
      (hKd : Pairwise (Disjoint on K)) (_ : ∀ i, K i ⊆ I.interior M)
      (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i),
      coneL2Dist δ q
        (coneStep (TauCeti.riemannianVolume I M) K
          (fun i ↦ (hKc i).measurableSet) hKd (fun i ↦ (hKc i).measure_lt_top) u r hr) < ε := by
  let m := TauCeti.riemannianVolume I M
  have : Measure.Regular m := manifold_regular_riemannianVolume
  obtain ⟨n, S, hSm, hSd, hSfin, hSint, u, r, hr, hlt⟩ :=
    exists_coneStep_interior_coneL2Dist_lt hδ q (half_pos hε)
  let D : ℝ := ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ by positivity
  let η : ℝ := (ε / 2) ^ 2 / (D + 1)
  have hη : 0 < η := by positivity
  have hηe : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  have hKex (i : Fin n) : ∃ K, K ⊆ S i ∧ IsCompact K ∧ m (S i \ K) < ENNReal.ofReal η :=
    (hSm i).exists_isCompact_sdiff_lt (hSfin i).ne hηe
  let K : Fin n → Set M := fun i ↦ (hKex i).choose
  have hKsub (i : Fin n) : K i ⊆ S i := (hKex i).choose_spec.1
  have hKc (i : Fin n) : IsCompact (K i) := (hKex i).choose_spec.2.1
  have hKsdiff (i : Fin n) : m (S i \ K i) < ENNReal.ofReal η := (hKex i).choose_spec.2.2
  have hKd : Pairwise (Disjoint on K) := fun i j hij ↦
    (hSd hij).mono (hKsub i) (hKsub j)
  have hKint (i : Fin n) : K i ⊆ I.interior M := (hKsub i).trans (hSint i)
  have hKm (i : Fin n) : MeasurableSet (K i) := (hKc i).measurableSet
  have hKfin (i : Fin n) : m (K i) < ∞ := (hKc i).measure_lt_top
  have hdist_le : coneL2Dist δ (coneStep m S hSm hSd hSfin u r hr)
      (coneStep m K hKm hKd hKfin u r hr) < ε / 2 := by
    have hsq := coneL2Dist_coneStep_replace_le hδ.le hSm hSd hSfin hKm hKd hKfin u r hr
    have hterm (i : Fin n) : m.real (symmDiff (S i) (K i)) ≤ η := by
      have hsymm : symmDiff (S i) (K i) = S i \ K i := by
        rw [symmDiff_def, Set.sdiff_eq_empty.2 (hKsub i), union_empty]
      rw [hsymm, Measure.real, ← ENNReal.toReal_ofReal hη.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKsdiff i).le
    have hsum_le : ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (S i) (K i)) ≤
        D * η := by
      calc ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (S i) (K i))
          ≤ ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * η :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (by positivity)
        _ = D * η := by rw [← Finset.sum_mul]
    have hDη : D * η < (ε / 2) ^ 2 := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith [sq_pos_of_pos (half_pos hε)]
    have hsq_lt := hsq.trans_lt (hsum_le.trans_lt hDη)
    rw [← Real.sqrt_sq (coneL2Dist_nonneg _ _ _), ← Real.sqrt_sq (half_pos hε).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  refine ⟨n, K, hKc, hKd, hKint, u, r, hr, ?_⟩
  have htri := coneL2Dist_triangle hδ.le q (coneStep m S hSm hSd hSfin u r hr)
    (coneStep m K hKm hKd hKfin u r hr)
  linarith

/-- **Open interior finite-step density in `ConeL2 (TauCeti.riemannianVolume I M)`**: on a
Hausdorff manifold, any `q` can be approximated in `coneL2Dist δ` by a `coneStep` map supported on
finitely many pairwise disjoint open subsets of `I.interior M` of finite volume. -/
theorem exists_coneStep_isOpen_interior_coneL2Dist_lt
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [PseudoMetricSpace N] [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ)
    (q : ConeL2 (N := N) (TauCeti.riemannianVolume I M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (U : Fin n → Set M) (hUo : ∀ i, IsOpen (U i))
      (hUd : Pairwise (Disjoint on U))
      (hUfin : ∀ i, TauCeti.riemannianVolume I M (U i) < ∞)
      (_ : ∀ i, U i ⊆ I.interior M) (u : Fin n → N) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i),
      coneL2Dist δ q
        (coneStep (TauCeti.riemannianVolume I M) U
          (fun i ↦ (hUo i).measurableSet) hUd hUfin u r hr) < ε := by
  let m := TauCeti.riemannianVolume I M
  have : Measure.Regular m := manifold_regular_riemannianVolume
  obtain ⟨n, K, hKc, hKd, hKint, u, r, hr, hlt⟩ :=
    exists_coneStep_compact_interior_coneL2Dist_lt hδ q (half_pos hε)
  have hsep (i j : Fin n) : ∃ A B : Set M,
      IsOpen A ∧ IsOpen B ∧ (i ≠ j → K i ⊆ A ∧ K j ⊆ B ∧ Disjoint A B) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun hne ↦ absurd hij hne⟩
    · obtain ⟨A, B, hAo, hBo, hKA, hKB, hAB⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hKc i) (hKc j) (hKd hij)
      exact ⟨A, B, hAo, hBo, fun _ ↦ ⟨hKA, hKB, hAB⟩⟩
  let A₀ (i j : Fin n) : Set M := (hsep i j).choose
  let B₀ (i j : Fin n) : Set M := (hsep i j).choose_spec.choose
  have hAo (i j : Fin n) : IsOpen (A₀ i j) := (hsep i j).choose_spec.choose_spec.1
  have hBo (i j : Fin n) : IsOpen (B₀ i j) := (hsep i j).choose_spec.choose_spec.2.1
  have hABp {i j : Fin n} (hij : i ≠ j) :
      K i ⊆ A₀ i j ∧ K j ⊆ B₀ i j ∧ Disjoint (A₀ i j) (B₀ i j) :=
    (hsep i j).choose_spec.choose_spec.2.2 hij
  let W : Fin n → Set M := fun i ↦
    I.interior M ∩ (⋂ j : Fin n, if j = i then univ else A₀ i j) ∩
      (⋂ j : Fin n, if j = i then univ else B₀ j i)
  have hWo (i : Fin n) : IsOpen (W i) := by
    refine ((I.isOpen_interior (M := M) one_ne_zero).inter
      (isOpen_iInter_of_finite fun j ↦ ?_)).inter (isOpen_iInter_of_finite fun j ↦ ?_)
    · split_ifs <;> [exact isOpen_univ; exact hAo i j]
    · split_ifs <;> [exact isOpen_univ; exact hBo j i]
  have hKW (i : Fin n) : K i ⊆ W i := by
    intro x hxi
    refine ⟨⟨hKint i hxi, mem_iInter.2 fun j ↦ ?_⟩, mem_iInter.2 fun j ↦ ?_⟩
    · by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        exact (hABp (Ne.symm hji)).1 hxi
    · by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        exact (hABp hji).2.1 hxi
  have hWd : Pairwise (Disjoint on W) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    have hxA : x ∈ A₀ i j := by
      have h := mem_iInter.1 hxi.1.2 j
      simpa [hij.symm] using h
    have hxB : x ∈ B₀ i j := by
      have h := mem_iInter.1 hxj.2 i
      simpa [hij] using h
    exact (hABp hij).2.2.notMem_of_mem_left hxA hxB
  let D : ℝ := ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ by positivity
  let η : ℝ := (ε / 2) ^ 2 / (D + 1)
  have hη : 0 < η := by positivity
  have hηe : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  have hOex (i : Fin n) : ∃ O, K i ⊆ O ∧ IsOpen O ∧ m O < m (K i) + ENNReal.ofReal η :=
    (hKc i).exists_isOpen_lt_add hηe
  let O : Fin n → Set M := fun i ↦ (hOex i).choose
  have hKO (i : Fin n) : K i ⊆ O i := (hOex i).choose_spec.1
  have hOo (i : Fin n) : IsOpen (O i) := (hOex i).choose_spec.2.1
  have hOm (i : Fin n) : m (O i) < m (K i) + ENNReal.ofReal η := (hOex i).choose_spec.2.2
  let U : Fin n → Set M := fun i ↦ W i ∩ O i
  have hUo (i : Fin n) : IsOpen (U i) := (hWo i).inter (hOo i)
  have hUm (i : Fin n) : MeasurableSet (U i) := (hUo i).measurableSet
  have hKU (i : Fin n) : K i ⊆ U i := subset_inter (hKW i) (hKO i)
  have hUd : Pairwise (Disjoint on U) := fun i j hij ↦
    (hWd hij).mono inter_subset_left inter_subset_left
  have hUfin (i : Fin n) : m (U i) < ∞ :=
    (measure_mono inter_subset_right).trans_lt
      ((hOm i).trans (ENNReal.add_lt_top.2 ⟨(hKc i).measure_lt_top, ENNReal.ofReal_lt_top⟩))
  have hUint (i : Fin n) : U i ⊆ I.interior M :=
    inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  have hKm (i : Fin n) : MeasurableSet (K i) := (hKc i).measurableSet
  have hKfin (i : Fin n) : m (K i) < ∞ := (hKc i).measure_lt_top
  have hdist_le : coneL2Dist δ (coneStep m K hKm hKd hKfin u r hr)
      (coneStep m U hUm hUd hUfin u r hr) < ε / 2 := by
    have hsq := coneL2Dist_coneStep_replace_le hδ.le hKm hKd hKfin hUm hUd hUfin u r hr
    have hterm (i : Fin n) : m.real (symmDiff (K i) (U i)) ≤ η := by
      have hsymm : symmDiff (K i) (U i) = U i \ K i := by
        rw [symmDiff_def, Set.sdiff_eq_empty.2 (hKU i), empty_union]
      have hOdiff : m (O i \ K i) < ENNReal.ofReal η :=
        measure_sdiff_lt_of_lt_add (hKc i).nullMeasurableSet (hKO i) (hKc i).measure_lt_top.ne
          (hOm i)
      have hUdiff : m (U i \ K i) < ENNReal.ofReal η :=
        (measure_mono (sdiff_subset_sdiff_left inter_subset_right)).trans_lt hOdiff
      rw [hsymm, Measure.real, ← ENNReal.toReal_ofReal hη.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hUdiff.le
    have hsum_le : ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (K i) (U i)) ≤
        D * η := by
      calc ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * m.real (symmDiff (K i) (U i))
          ≤ ∑ i : Fin n, 8 * δ ^ 2 * r i ^ 2 * η :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (by positivity)
        _ = D * η := by rw [← Finset.sum_mul]
    have hDη : D * η < (ε / 2) ^ 2 := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith [sq_pos_of_pos (half_pos hε)]
    have hsq_lt := hsq.trans_lt (hsum_le.trans_lt hDη)
    rw [← Real.sqrt_sq (coneL2Dist_nonneg _ _ _), ← Real.sqrt_sq (half_pos hε).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  refine ⟨n, U, hUo, hUd, hUfin, hUint, u, r, hr, ?_⟩
  have htri := coneL2Dist_triangle hδ.le q (coneStep m K hKm hKd hKfin u r hr)
    (coneStep m U hUm hUd hUfin u r hr)
  linarith

end ManifoldConeStep

end Manifold

