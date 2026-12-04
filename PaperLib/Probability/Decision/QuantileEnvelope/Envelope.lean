module

public import PaperLib.Probability.Decision.QuantileEnvelope.Spectral

/-!
# Quantile-Envelope Risk Measures, Separable Reduction, and Witnesses

This module defines `ProbabilityTheory.quantileEnvelopeRisk` as the supremum
$\Sigma_M(\mu) = \sup_{\sigma \in M} M_\sigma(\mu)$ over a risk envelope $M$ of quantile spectra,
proves support-boundedness, $L^\infty$ $1$-Lipschitz continuity, $L^2$-coherence, countable
dense envelope reduction, and supplies non-vacuity and sharpness witnesses.

## Main declarations

* `ProbabilityTheory.quantileEnvelopeRisk`,
  `ProbabilityTheory.spectralRiskMeasure_le_quantileEnvelopeRisk`,
  `ProbabilityTheory.quantileEnvelopeRisk_ae_bounds`
* `ProbabilityTheory.quantileEnvelopeRisk_mono_ae_of_ae_bound`,
  `ProbabilityTheory.quantileEnvelopeRisk_mono_ae`,
  `ProbabilityTheory.quantileEnvelopeRisk_add_const_of_ae_bound`,
  `ProbabilityTheory.quantileEnvelopeRisk_add_const`,
  `ProbabilityTheory.quantileEnvelopeRisk_const_mul_of_nonneg`,
  `ProbabilityTheory.quantileEnvelopeRisk_add_le_of_ae_bound`,
  `ProbabilityTheory.quantileEnvelopeRisk_add_le`,
  `ProbabilityTheory.abs_quantileEnvelopeRisk_sub_le`,
  `ProbabilityTheory.isCoherentRiskMeasure_lpQuantileEnvelopeRisk`
* `ProbabilityTheory.exists_countable_subset_quantileEnvelopeRisk_eq`
* `ProbabilityTheory.exists_quantileEnvelopeRisk_witness`,
  `ProbabilityTheory.not_subadditive_nonmonotone_spectrum`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Quantile-Envelope Risk Measures -/

section QuantileEnvelope

/-- **Quantile-envelope risk measure** associated with a risk envelope `M : Set (ℝ → ℝ)`:
$\Sigma_M(\mu) = \sup_{\sigma \in M} M_\sigma(\mu)$. -/
noncomputable def quantileEnvelopeRisk (M : Set (ℝ → ℝ)) (μ : Measure ℝ) : ℝ :=
  sSup ((fun σ ↦ spectralRiskMeasure σ μ) '' M)

/-- Definitional equality for `ProbabilityTheory.quantileEnvelopeRisk`. -/
lemma quantileEnvelopeRisk_def (M : Set (ℝ → ℝ)) :
    quantileEnvelopeRisk M = fun μ ↦ sSup ((fun σ ↦ spectralRiskMeasure σ μ) '' M) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.quantileEnvelopeRisk`. -/
@[simp, grind =] lemma quantileEnvelopeRisk_apply (M : Set (ℝ → ℝ)) (μ : Measure ℝ) :
    quantileEnvelopeRisk M μ = sSup ((fun σ ↦ spectralRiskMeasure σ μ) '' M) := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_id_map_of_memLp' {P : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 2 P) :
    MemLp id 2 (P.map X) :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX

/-- Upper bound guaranteeing `BddAbove` for quantile envelopes in $L^2$. -/
lemma bddAbove_spectralRiskMeasure_of_memLp {M : Set (ℝ → ℝ)}
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd : BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' M) := by
  obtain ⟨B, hB⟩ := hM_bdd
  have hq : MemLp μ.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_quantile_of_memLp_id (by norm_num) hμ
  refine ⟨max B 0 * (eLpNorm μ.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal, ?_⟩
  rintro _ ⟨σ, hσM, rfl⟩
  dsimp only
  rw [spectralRiskMeasure_apply]
  refine (le_abs_self _).trans ((abs_integral_mul_le_eLpNorm_two (hM2 σ hσM) hq).trans ?_)
  exact mul_le_mul_of_nonneg_right ((hB ⟨σ, hσM, rfl⟩).trans (le_max_left B 0))
    ENNReal.toReal_nonneg

/-- Upper bound guaranteeing `BddAbove` for quantile envelopes on a.s. bounded random
variables. -/
lemma bddAbove_spectralRiskMeasure_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM : ∀ σ ∈ M, IsRiskSpectrum σ) {X : Ω → ℝ} (hX : AEMeasurable X P)
    {a b : ℝ} (ha : ∀ᵐ ω ∂P, a ≤ X ω) (hb : ∀ᵐ ω ∂P, X ω ≤ b) :
    BddAbove ((fun σ ↦ spectralRiskMeasure σ (P.map X)) '' M) := by
  refine ⟨b, ?_⟩
  rintro _ ⟨σ, hσM, rfl⟩
  exact (spectralRiskMeasure_ae_bounds (hM σ hσM) hX ha hb).2

/-- Upper bound on each spectrum's contribution to `quantileEnvelopeRisk`. -/
theorem spectralRiskMeasure_le_quantileEnvelopeRisk {M : Set (ℝ → ℝ)} {μ : Measure ℝ}
    (hM_bdd : BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' M)) {σ : ℝ → ℝ} (hσ : σ ∈ M) :
    spectralRiskMeasure σ μ ≤ quantileEnvelopeRisk M μ :=
  le_csSup hM_bdd ⟨σ, hσ, rfl⟩

/-- **Support-boundedness of `quantileEnvelopeRisk`**: if `M` is a nonempty family of risk
spectra and `a ≤ X ≤ b` `P`-almost surely, then `a ≤ quantileEnvelopeRisk M (P.map X) ≤ b`. -/
theorem quantileEnvelopeRisk_ae_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    {a b : ℝ} (ha : ∀ᵐ ω ∂P, a ≤ X ω) (hb : ∀ᵐ ω ∂P, X ω ≤ b) :
    a ≤ quantileEnvelopeRisk M (P.map X) ∧ quantileEnvelopeRisk M (P.map X) ≤ b := by
  have hbdd := bddAbove_spectralRiskMeasure_of_ae_bound hM hX ha hb
  obtain ⟨σ₀, hσ₀⟩ := hM_ne
  refine ⟨(spectralRiskMeasure_ae_bounds (hM σ₀ hσ₀) hX ha hb).1.trans
      (le_csSup hbdd ⟨σ₀, hσ₀, rfl⟩),
    csSup_le ⟨_, σ₀, hσ₀, rfl⟩ ?_⟩
  rintro _ ⟨σ, hσM, rfl⟩
  exact (spectralRiskMeasure_ae_bounds (hM σ hσM) hX ha hb).2

/-- **Bounded monotonicity of `quantileEnvelopeRisk`**: holds for any nonempty envelope `M` of
risk spectra on almost surely bounded random variables (without requiring `σ ∈ L²`). -/
theorem quantileEnvelopeRisk_mono_ae_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY)
    (hXY : X ≤ᵐ[P] Y) :
    quantileEnvelopeRisk M (P.map X) ≤ quantileEnvelopeRisk M (P.map Y) := by
  have hbddY := bddAbove_spectralRiskMeasure_of_ae_bound hM hY
    (hMY.mono fun _ h ↦ (abs_le.mp h).1) (hMY.mono fun _ h ↦ (abs_le.mp h).2)
  refine csSup_le (hM_ne.image _) ?_
  rintro _ ⟨σ, hσM, rfl⟩
  refine (spectralRiskMeasure_mono_ae (hM σ hσM) hX hY
    (integrableOn_mul_quantile_of_ae_bound (hM σ hσM) hX hMX)
    (integrableOn_mul_quantile_of_ae_bound (hM σ hσM) hY hMY) hXY).trans ?_
  exact le_csSup hbddY ⟨σ, hσM, rfl⟩

/-- **$L^2$ monotonicity of `quantileEnvelopeRisk`**: if `M` is a nonempty $L^2$-bounded family of
risk spectra and `X, Y ∈ L²(P)` satisfy `X ≤ᵐ[P] Y`, then
`quantileEnvelopeRisk M (P.map X) ≤ quantileEnvelopeRisk M (P.map Y)`. -/
theorem quantileEnvelopeRisk_mono_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : X ≤ᵐ[P] Y) :
    quantileEnvelopeRisk M (P.map X) ≤ quantileEnvelopeRisk M (P.map Y) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hbddY := bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd (memLp_id_map_of_memLp' hY)
  refine csSup_le (hM_ne.image _) ?_
  rintro _ ⟨σ, hσM, rfl⟩
  refine (spectralRiskMeasure_mono_ae (hM σ hσM) hX.aemeasurable hY.aemeasurable
    (integrableOn_mul_quantile_of_memLp_two (hM2 σ hσM) (memLp_id_map_of_memLp' hX))
    (integrableOn_mul_quantile_of_memLp_two (hM2 σ hσM) (memLp_id_map_of_memLp' hY))
    hXY).trans ?_
  exact le_csSup hbddY ⟨σ, hσM, rfl⟩

/-- **Cash-translation equivariance of `quantileEnvelopeRisk`** on bounded random variables. -/
theorem quantileEnvelopeRisk_add_const_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X : Ω → ℝ} (hX : AEMeasurable X P) {MX : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (c : ℝ) :
    quantileEnvelopeRisk M (P.map (fun ω ↦ X ω + c)) =
      quantileEnvelopeRisk M (P.map X) + c := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hmap : P.map (fun ω ↦ X ω + c) = (P.map X).map (· + c) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.add_const c).aemeasurable hX).symm
  have hbdd : BddAbove ((fun σ ↦ spectralRiskMeasure σ (P.map X)) '' M) :=
    bddAbove_spectralRiskMeasure_of_ae_bound hM hX
      (hMX.mono fun _ h ↦ (abs_le.mp h).1) (hMX.mono fun _ h ↦ (abs_le.mp h).2)
  have hMXc : ∀ᵐ ω ∂P, |X ω + c| ≤ MX + |c| :=
    hMX.mono fun _ h ↦ (abs_add_le _ _).trans (add_le_add h le_rfl)
  have hbddc : BddAbove ((fun σ ↦ spectralRiskMeasure σ (P.map (fun ω ↦ X ω + c))) '' M) :=
    bddAbove_spectralRiskMeasure_of_ae_bound hM (hX.add_const c)
      (hMXc.mono fun _ h ↦ (abs_le.mp h).1) (hMXc.mono fun _ h ↦ (abs_le.mp h).2)
  refine le_antisymm (csSup_le (hM_ne.image _) ?_) ?_
  · rintro _ ⟨σ, hσM, rfl⟩
    dsimp only
    rw [hmap, spectralRiskMeasure_map_add_const (hM σ hσM).setIntegral_eq_one
      (integrableOn_mul_quantile_of_ae_bound (hM σ hσM) hX hMX) c]
    exact add_le_add (le_csSup hbdd ⟨σ, hσM, rfl⟩) le_rfl
  · rw [← le_sub_iff_add_le]
    refine csSup_le (hM_ne.image _) ?_
    rintro _ ⟨σ, hσM, rfl⟩
    dsimp only
    rw [le_sub_iff_add_le, ← spectralRiskMeasure_map_add_const (hM σ hσM).setIntegral_eq_one
      (integrableOn_mul_quantile_of_ae_bound (hM σ hσM) hX hMX) c, ← hmap]
    exact le_csSup hbddc ⟨σ, hσM, rfl⟩

/-- **Cash-translation equivariance of `quantileEnvelopeRisk`** on $L^2(P)$. -/
theorem quantileEnvelopeRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    quantileEnvelopeRisk M (P.map (fun ω ↦ X ω + c)) =
      quantileEnvelopeRisk M (P.map X) + c := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ X ω + c)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.aemeasurable.add_const c)).mpr ‹_›
  have hmap : P.map (fun ω ↦ X ω + c) = (P.map X).map (· + c) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.add_const c).aemeasurable
      hX.aemeasurable).symm
  have hbdd := bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd (memLp_id_map_of_memLp' hX)
  have hbddc := bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd
    (memLp_id_map_of_memLp' (hX.add (memLp_const c)))
  refine le_antisymm (csSup_le (hM_ne.image _) ?_) ?_
  · rintro _ ⟨σ, hσM, rfl⟩
    dsimp only
    rw [hmap, spectralRiskMeasure_map_add_const (hM σ hσM).setIntegral_eq_one
      (integrableOn_mul_quantile_of_memLp_two (hM2 σ hσM) (memLp_id_map_of_memLp' hX)) c]
    exact add_le_add (le_csSup hbdd ⟨σ, hσM, rfl⟩) le_rfl
  · rw [← le_sub_iff_add_le]
    refine csSup_le (hM_ne.image _) ?_
    rintro _ ⟨σ, hσM, rfl⟩
    dsimp only
    rw [le_sub_iff_add_le, ← spectralRiskMeasure_map_add_const (hM σ hσM).setIntegral_eq_one
      (integrableOn_mul_quantile_of_memLp_two (hM2 σ hσM) (memLp_id_map_of_memLp' hX)) c, ← hmap]
    exact le_csSup hbddc ⟨σ, hσM, rfl⟩

/-- **Positive homogeneity of `quantileEnvelopeRisk`**: holds whenever `M` is a nonempty family of
risk spectra and `X` has bounded quantile-envelope risk. -/
theorem quantileEnvelopeRisk_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_bdd : BddAbove ((fun σ ↦ spectralRiskMeasure σ (P.map X)) '' M))
    {c : ℝ} (hc : 0 ≤ c) :
    quantileEnvelopeRisk M (P.map (fun ω ↦ c * X ω)) =
      c * quantileEnvelopeRisk M (P.map X) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hmap : P.map (fun ω ↦ c * X ω) = (P.map X).map (c * ·) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.const_mul c).aemeasurable hX).symm
  have hbddc : BddAbove ((fun σ ↦ spectralRiskMeasure σ (P.map (fun ω ↦ c * X ω))) '' M) := by
    obtain ⟨B, hB⟩ := hX_bdd
    refine ⟨c * B, ?_⟩
    rintro _ ⟨σ, hσM, rfl⟩
    dsimp only
    rw [hmap, spectralRiskMeasure_map_const_mul σ (P.map X) hc]
    exact mul_le_mul_of_nonneg_left (hB ⟨σ, hσM, rfl⟩) hc
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0_fun : (fun ω ↦ (0 : ℝ) * X ω) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ zero_mul _
    have hmap0 : P.map (fun ω ↦ (0 : ℝ) * X ω) = Measure.dirac 0 := by
      rw [h0_fun, Measure.map_const P (0 : ℝ), measure_univ, one_smul]
    rw [zero_mul, hmap0]
    refine le_antisymm (csSup_le (hM_ne.image _) ?_) ?_
    · rintro _ ⟨σ, hσM, rfl⟩
      exact (spectralRiskMeasure_dirac (hM σ hσM).setIntegral_eq_one 0).le
    · obtain ⟨σ₀, hσ₀⟩ := hM_ne
      have hbdd0 : BddAbove ((fun σ ↦ spectralRiskMeasure σ (Measure.dirac 0)) '' M) := by
        simpa only [hmap0] using hbddc
      rw [quantileEnvelopeRisk_apply]
      linarith [le_csSup hbdd0 ⟨σ₀, hσ₀, rfl⟩,
        spectralRiskMeasure_dirac (hM σ₀ hσ₀).setIntegral_eq_one 0]
  · refine le_antisymm (csSup_le (hM_ne.image _) ?_) ?_
    · rintro _ ⟨σ, hσM, rfl⟩
      dsimp only
      rw [hmap, spectralRiskMeasure_map_const_mul σ (P.map X) hc]
      exact mul_le_mul_of_nonneg_left (le_csSup hX_bdd ⟨σ, hσM, rfl⟩) hc
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hM_ne.image _) ?_
      rintro _ ⟨σ, hσM, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc_pos, ← spectralRiskMeasure_map_const_mul σ (P.map X) hc, ← hmap]
      exact le_csSup hbddc ⟨σ, hσM, rfl⟩

/-- **Subadditivity of `quantileEnvelopeRisk` on bounded random variables**. -/
theorem quantileEnvelopeRisk_add_le_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY) :
    quantileEnvelopeRisk M (P.map (X + Y)) ≤
      quantileEnvelopeRisk M (P.map X) + quantileEnvelopeRisk M (P.map Y) := by
  have hbddX := bddAbove_spectralRiskMeasure_of_ae_bound hM hX
    (hMX.mono fun _ h ↦ (abs_le.mp h).1) (hMX.mono fun _ h ↦ (abs_le.mp h).2)
  have hbddY := bddAbove_spectralRiskMeasure_of_ae_bound hM hY
    (hMY.mono fun _ h ↦ (abs_le.mp h).1) (hMY.mono fun _ h ↦ (abs_le.mp h).2)
  refine csSup_le (hM_ne.image _) ?_
  rintro _ ⟨σ, hσM, rfl⟩
  exact (spectralRiskMeasure_add_le_of_ae_bound (hM σ hσM) hX hY hMX hMY).trans
    (add_le_add (le_csSup hbddX ⟨σ, hσM, rfl⟩) (le_csSup hbddY ⟨σ, hσM, rfl⟩))

/-- **Subadditivity of `quantileEnvelopeRisk` on $L^2(P)$**. -/
theorem quantileEnvelopeRisk_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M))
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    quantileEnvelopeRisk M (P.map (X + Y)) ≤
      quantileEnvelopeRisk M (P.map X) + quantileEnvelopeRisk M (P.map Y) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hbddX := bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd (memLp_id_map_of_memLp' hX)
  have hbddY := bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd (memLp_id_map_of_memLp' hY)
  refine csSup_le (hM_ne.image _) ?_
  rintro _ ⟨σ, hσM, rfl⟩
  exact (spectralRiskMeasure_add_le_of_isRiskSpectrum (hM σ hσM) (hM2 σ hσM) hX hY).trans
    (add_le_add (le_csSup hbddX ⟨σ, hσM, rfl⟩) (le_csSup hbddY ⟨σ, hσM, rfl⟩))

/-- **$L^\infty$ $1$-Lipschitz bound for `quantileEnvelopeRisk`**: if `|X - Y| ≤ ε` `P`-almost
surely on bounded random variables, then
`|quantileEnvelopeRisk M (P.map X) - quantileEnvelopeRisk M (P.map Y)| ≤ ε`. -/
theorem abs_quantileEnvelopeRisk_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY)
    {ε : ℝ} (hXY : ∀ᵐ ω ∂P, |X ω - Y ω| ≤ ε) :
    |quantileEnvelopeRisk M (P.map X) - quantileEnvelopeRisk M (P.map Y)| ≤ ε := by
  have h1 : quantileEnvelopeRisk M (P.map X) ≤ quantileEnvelopeRisk M (P.map Y) + ε := by
    have hMY' : ∀ᵐ ω ∂P, |Y ω + ε| ≤ MY + |ε| :=
      hMY.mono fun _ hω ↦ (abs_add_le _ _).trans (add_le_add hω le_rfl)
    calc quantileEnvelopeRisk M (P.map X)
        ≤ quantileEnvelopeRisk M (P.map (fun ω ↦ Y ω + ε)) :=
          quantileEnvelopeRisk_mono_ae_of_ae_bound hM_ne hM hX (hY.add_const ε) hMX hMY'
            (hXY.mono fun _ hω ↦ by linarith [(abs_le.mp hω).2])
      _ = quantileEnvelopeRisk M (P.map Y) + ε :=
          quantileEnvelopeRisk_add_const_of_ae_bound hM_ne hM hY hMY ε
  have h2 : quantileEnvelopeRisk M (P.map Y) ≤ quantileEnvelopeRisk M (P.map X) + ε := by
    have hMX' : ∀ᵐ ω ∂P, |X ω + ε| ≤ MX + |ε| :=
      hMX.mono fun _ hω ↦ (abs_add_le _ _).trans (add_le_add hω le_rfl)
    calc quantileEnvelopeRisk M (P.map Y)
        ≤ quantileEnvelopeRisk M (P.map (fun ω ↦ X ω + ε)) :=
          quantileEnvelopeRisk_mono_ae_of_ae_bound hM_ne hM hY (hX.add_const ε) hMY hMX'
            (hXY.mono fun _ hω ↦ by linarith [(abs_le.mp hω).1])
      _ = quantileEnvelopeRisk M (P.map X) + ε :=
          quantileEnvelopeRisk_add_const_of_ae_bound hM_ne hM hX hMX ε
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Bundled $L^2$-coherence of `quantileEnvelopeRisk`**: any nonempty $L^2$-bounded set `M` of
risk spectra defines a coherent risk measure on `Lp ℝ 2 P` relative to `Lp.const 2 P (1 : ℝ)`. -/
theorem isCoherentRiskMeasure_lpQuantileEnvelopeRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty) (hM : ∀ σ ∈ M, IsRiskSpectrum σ)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hM_bdd :
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M)) :
    IsCoherentRiskMeasure (Lp.const 2 P (1 : ℝ))
      (fun f : Lp ℝ 2 P ↦ quantileEnvelopeRisk M (P.map f)) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ quantileEnvelopeRisk_mono_ae hM_ne hM hM2 hM_bdd
      (Lp.memLp f) (Lp.memLp g) ((Lp.coeFn_le f g).mpr hfg), fun f c ↦ ?_⟩,
    fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · have hae : ((f + c • Lp.const 2 P (1 : ℝ) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const 2 P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const 2 P (1 : ℝ)), Lp.coeFn_const 2 P (1 : ℝ)] with ω h1 h2 h3
      simp only [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [Measure.map_congr hae]
    exact quantileEnvelopeRisk_add_const hM_ne hM hM2 hM_bdd (Lp.memLp f) c
  · have hf := Lp.memLp f
    have _ : IsProbabilityMeasure (P.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
    rw [Measure.map_congr (Lp.coeFn_smul c f)]
    exact quantileEnvelopeRisk_const_mul_of_nonneg hM_ne hM hf.aemeasurable
      (bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd (memLp_id_map_of_memLp' hf)) hc
  · rw [Measure.map_congr (Lp.coeFn_add f g)]
    exact quantileEnvelopeRisk_add_le hM_ne hM hM2 hM_bdd (Lp.memLp f) (Lp.memLp g)

/-- **Separable envelope reduction**: any nonempty set `M ⊆ L²(0, 1)` admits a nonempty countable
subset `D ⊆ M` with the exact same `quantileEnvelopeRisk` on every real probability law `μ` with
finite second moment. -/
theorem exists_countable_subset_quantileEnvelopeRisk_eq {M : Set (ℝ → ℝ)} (hM_ne : M.Nonempty)
    (hM2 : ∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∃ D ⊆ M, D.Nonempty ∧ D.Countable ∧
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → MemLp id 2 μ →
        quantileEnvelopeRisk M μ = quantileEnvelopeRisk D μ := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ0) := separableSpace_lp_two_Ioo
  have _ : SecondCountableTopology (Lp ℝ 2 μ0) := inferInstance
  let embed : M → Lp ℝ 2 μ0 := fun σ ↦ (hM2 σ.1 σ.2).toLp σ.1
  obtain ⟨S_sub, hS_sub_cnt, hS_sub_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range embed)
  let S : Set (Lp ℝ 2 μ0) := Subtype.val '' S_sub
  have hS_sub : S ⊆ Set.range embed := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hS_cnt : S.Countable := hS_sub_cnt.image _
  have hS_dense : Set.range embed ⊆ closure S := by
    rintro x hx
    have hx_mem : (⟨x, hx⟩ : Set.range embed) ∈ closure S_sub :=
      hS_sub_dense.closure_eq ▸ Set.mem_univ _
    rw [Metric.mem_closure_iff] at hx_mem ⊢
    intro ε hε
    obtain ⟨y, hyS, hyd⟩ := hx_mem ε hε
    exact ⟨y.1, ⟨y, hyS, rfl⟩, hyd⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := hM_ne
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hmem : embed ⟨σ₀, hσ₀⟩ ∈ closure S := hS_dense ⟨⟨σ₀, hσ₀⟩, rfl⟩
    simp [h] at hmem
  let pick : S → M := fun s ↦ Classical.choose (hS_sub s.2)
  let D : Set (ℝ → ℝ) := Set.range (fun s : S ↦ (pick s).1)
  have _ : Countable S := hS_cnt.to_subtype
  have hD_sub : D ⊆ M := by rintro _ ⟨s, rfl⟩; exact (pick s).2
  have hD_ne : D.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS_ne
    exact ⟨(pick ⟨s₀, hs₀⟩).1, Set.mem_range_self (⟨s₀, hs₀⟩ : S)⟩
  refine ⟨D, hD_sub, hD_ne, Set.countable_range _, fun μ _ hμ ↦ ?_⟩
  have happrox : ∀ σ ∈ M, ∀ ε > 0, ∃ τ ∈ D,
      (eLpNorm (fun t ↦ σ t - τ t) 2 μ0).toReal < ε := by
    intro σ hσM ε hε
    obtain ⟨y, hyS, hy_dist⟩ := Metric.mem_closure_iff.mp
      (hS_dense (Set.mem_range_self ⟨σ, hσM⟩)) ε hε
    let τ : ℝ → ℝ := (pick ⟨y, hyS⟩).1
    have hτM : τ ∈ M := (pick ⟨y, hyS⟩).2
    have h_embed : embed ⟨τ, hτM⟩ = y := Classical.choose_spec (hS_sub hyS)
    refine ⟨τ, Set.mem_range_self (⟨y, hyS⟩ : S), ?_⟩
    have hnorm : (eLpNorm (fun t ↦ σ t - τ t) 2 μ0).toReal =
        dist (embed ⟨σ, hσM⟩) (embed ⟨τ, hτM⟩) := by
      rw [Lp.dist_def (embed ⟨σ, hσM⟩) (embed ⟨τ, hτM⟩),
        eLpNorm_congr_ae ((hM2 σ hσM).coeFn_toLp.sub (hM2 τ hτM).coeFn_toLp)]
      rfl
    rw [hnorm, h_embed]
    exact hy_dist
  have hbdd_iff : BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' M) ↔
      BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' D) := by
    constructor
    · intro ⟨B, hB⟩; exact ⟨B, fun _ ⟨τ, hτ, hy⟩ ↦ hB ⟨τ, hD_sub hτ, hy⟩⟩
    · intro ⟨B, hB⟩
      refine ⟨B + (eLpNorm μ.quantile 2 μ0).toReal, ?_⟩
      rintro _ ⟨σ, hσM, rfl⟩
      obtain ⟨τ, hτD, hτ_dist⟩ := happrox σ hσM 1 zero_lt_one
      have hstab := abs_spectralRiskMeasure_sub_spectrum_le_of_memLp (hM2 σ hσM)
        (hM2 τ (hD_sub hτD)) hμ
      have hle : spectralRiskMeasure σ μ - spectralRiskMeasure τ μ ≤
          (eLpNorm μ.quantile 2 μ0).toReal :=
        (le_abs_self _).trans (hstab.trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ_dist.le ENNReal.toReal_nonneg))
      linarith [hB ⟨τ, hτD, rfl⟩]
  by_cases hbddM : BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' M)
  · have hbddD : BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' D) := hbdd_iff.mp hbddM
    refine le_antisymm ?_ (csSup_le (hD_ne.image _) fun _ ⟨τ, hτD, hy⟩ ↦
        hy ▸ le_csSup hbddM ⟨τ, hD_sub hτD, rfl⟩)
    refine csSup_le (hM_ne.image _) ?_
    rintro _ ⟨σ, hσM, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hq_pos : 0 < (eLpNorm μ.quantile 2 μ0).toReal + 1 := by positivity
    obtain ⟨τ, hτD, hτ_dist⟩ := happrox σ hσM (ε / ((eLpNorm μ.quantile 2 μ0).toReal + 1))
      (by positivity)
    have hstab := abs_spectralRiskMeasure_sub_spectrum_le_of_memLp (hM2 σ hσM)
      (hM2 τ (hD_sub hτD)) hμ
    have hmul_le : (eLpNorm (fun t ↦ σ t - τ t) 2 μ0).toReal *
        (eLpNorm μ.quantile 2 μ0).toReal ≤ ε := by
      calc (eLpNorm (fun t ↦ σ t - τ t) 2 μ0).toReal * (eLpNorm μ.quantile 2 μ0).toReal
          ≤ (ε / ((eLpNorm μ.quantile 2 μ0).toReal + 1)) * (eLpNorm μ.quantile 2 μ0).toReal :=
            mul_le_mul_of_nonneg_right hτ_dist.le ENNReal.toReal_nonneg
        _ ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hq_pos]
            nlinarith [ENNReal.toReal_nonneg (a := eLpNorm μ.quantile 2 μ0)]
    have hdiff : spectralRiskMeasure σ μ - spectralRiskMeasure τ μ ≤ ε :=
      (le_abs_self _).trans (hstab.trans hmul_le)
    have hτ_le := le_csSup hbddD ⟨τ, hτD, rfl⟩
    change spectralRiskMeasure τ μ ≤ quantileEnvelopeRisk D μ at hτ_le
    linarith
  · have hnbD : ¬ BddAbove ((fun σ ↦ spectralRiskMeasure σ μ) '' D) :=
      fun h ↦ hbddM (hbdd_iff.mpr h)
    rw [quantileEnvelopeRisk_apply, Real.sSup_of_not_bddAbove hbddM,
      quantileEnvelopeRisk_apply, Real.sSup_of_not_bddAbove hnbD]

end QuantileEnvelope

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: the uncountable $\mathrm{CVaR}$ family
`{cvarSpectrum α | α ∈ [0, 1/2]}` is nonempty, consists of $L^2(0, 1)$ risk spectra with
uniformly bounded $L^2$-norm, and evaluates on the uniform distribution on `(0, 1)` to `3 / 4`
(strictly exceeding the expectation `1 / 2`). -/
theorem exists_quantileEnvelopeRisk_witness :
    ∃ M : Set (ℝ → ℝ), M.Nonempty ∧ (∀ σ ∈ M, IsRiskSpectrum σ) ∧
      (∀ σ ∈ M, MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      BddAbove ((fun σ ↦ (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal) '' M) ∧
      quantileEnvelopeRisk M (volume.restrict (Set.Ioo (0 : ℝ) 1)) = 3 / 4 := by
  let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let M : Set (ℝ → ℝ) := cvarSpectrum '' Set.Icc (0 : ℝ) (1 / 2)
  have hM_ne : M.Nonempty := ⟨cvarSpectrum 0, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hM : ∀ σ ∈ M, IsRiskSpectrum σ := by
    rintro _ ⟨α, hα, rfl⟩
    exact isRiskSpectrum_cvarSpectrum ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
  have hcvar_bd : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t : ℝ, ‖cvarSpectrum α t‖ ≤ 2 := by
    intro α hα t
    rw [Real.norm_eq_abs, cvarSpectrum_apply]
    split_ifs
    · rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [hα.2]))]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hα.2])
    · norm_num
  have hM2 : ∀ σ ∈ M, MemLp σ 2 P := by
    rintro _ ⟨α, hα, rfl⟩
    exact MemLp.of_bound (hM _ ⟨α, hα, rfl⟩).integrableOn.aestronglyMeasurable
      2 (ae_of_all _ (hcvar_bd α hα))
  have hM_bdd : BddAbove ((fun σ ↦ (eLpNorm σ 2 P).toReal) '' M) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    have hle : eLpNorm (cvarSpectrum α) 2 P ≤ ENNReal.ofReal 2 := by
      have hbd := eLpNorm_le_of_ae_bound (p := 2) (C := 2)
        (hM2 _ ⟨α, hα, rfl⟩).aestronglyMeasurable (ae_of_all _ (hcvar_bd α hα))
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hbd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hcdf_unit : ∀ x : ℝ, cdf P x = if x ≤ 0 then 0 else if x < 1 then x else 1 := fun x ↦ by
    rw [cdf_eq_real, Measure.real, Measure.restrict_apply measurableSet_Iic]
    split_ifs with h0 h1
    · have : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hx hu0 _; linarith
      simp [this]
    · have hle0 : 0 ≤ x := (not_le.mp h0).le
      have : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨hux, hu0, _⟩ ↦ ⟨hu0, hux⟩, fun ⟨hu0, hux⟩ ↦ ⟨hux, hu0, hux.trans_lt h1⟩⟩
      rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle0), sub_zero]
    · have h1x : 1 ≤ x := not_lt.mp h1
      have : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, and_iff_right_iff_imp]
        intro ⟨_, hu1⟩; exact hu1.le.trans h1x
      rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero]
  have hq_unit : ∀ t ∈ Set.Ioo (0 : ℝ) 1, P.quantile t = t := fun t ht ↦ by
    refine le_antisymm ((Measure.quantile_le_iff _ ht.1 ht.2).mpr ?_)
      (le_of_not_gt fun hlt ↦ ?_)
    · rw [hcdf_unit]; simp [ht.1.not_ge, ht.2]
    · have hle := Measure.le_cdf_quantile P ht.2
      rw [hcdf_unit] at hle
      split_ifs at hle with h0 h1 <;> linarith [ht.1]
  have hval : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 2),
      spectralRiskMeasure (cvarSpectrum α) P = (1 + α) / 2 := by
    intro α hα
    have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, hα.2.trans_lt (by norm_num)⟩
    rw [spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall hα_ico P, expectedShortfall_apply]
    have hcongr : ∫ u in Set.Ioo α 1, P.quantile u = ∫ u in Set.Ioo α 1, u :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hq_unit u ⟨hα.1.trans_lt hu.1, hu.2⟩
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hα_ico.2.le, integral_id]
    have hne : (1 - α : ℝ) ≠ 0 := (sub_pos.mpr hα_ico.2).ne'
    field_simp [hne]; ring
  refine ⟨M, hM_ne, hM, hM2, hM_bdd, le_antisymm (csSup_le (hM_ne.image _) ?_) ?_⟩
  · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    dsimp only; rw [hval α hα]; linarith [hα.2]
  · have hbdd_eval : BddAbove ((fun σ ↦ spectralRiskMeasure σ P) '' M) :=
      bddAbove_spectralRiskMeasure_of_memLp hM2 hM_bdd (MemLp.of_bound aestronglyMeasurable_id 1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
          simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx.1.le]; exact hx.2.le))
    have h12 : spectralRiskMeasure (cvarSpectrum (1 / 2)) P = 3 / 4 := by
      rw [hval (1 / 2) ⟨by norm_num, le_rfl⟩]; norm_num
    rw [← h12]
    exact le_csSup hbdd_eval ⟨cvarSpectrum (1 / 2), ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩

/-- **Sharpness of spectrum monotonicity for subadditivity**: for the nonnegative,
unit-integral, $L^2(0, 1)$, non-monotone density `Q₀(u) = 2 * 1_{[0, 1/2)}(u)` on
`([0, 1], Leb)`, both `spectralRiskMeasure Q₀` and `quantileEnvelopeRisk {Q₀}` fail
subadditivity on `X = -1_{[0, 1/2)} + 1_{[1/2, 1)}` and `Y = -X`. -/
theorem not_subadditive_nonmonotone_spectrum :
    let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let Q₀ : ℝ → ℝ := fun u ↦ if u < 1 / 2 then 2 else 0
    let X : ℝ → ℝ := fun ω ↦ if ω < 1 / 2 then -1 else 1
    let Y : ℝ → ℝ := fun ω ↦ -X ω
    (∀ u, 0 ≤ Q₀ u) ∧ (∫ u in Set.Ioo (0 : ℝ) 1, Q₀ u = 1) ∧
      MemLp Q₀ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
      spectralRiskMeasure Q₀ (P.map X) + spectralRiskMeasure Q₀ (P.map Y) <
        spectralRiskMeasure Q₀ (P.map (X + Y)) ∧
      quantileEnvelopeRisk {Q₀} (P.map X) + quantileEnvelopeRisk {Q₀} (P.map Y) <
        quantileEnvelopeRisk {Q₀} (P.map (X + Y)) := by
  intro P Q₀ X Y
  have _ : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hQ0_nonneg : ∀ u, 0 ≤ Q₀ u := fun u ↦ by dsimp [Q₀]; split_ifs <;> norm_num
  have hQ0_int : ∫ u in Set.Ioo (0 : ℝ) 1, Q₀ u = 1 := by
    have hsplit : (fun u : ℝ ↦ Q₀ u) = (Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ 2) := by
      ext u; simp [Q₀, Set.indicator_apply]
    rw [hsplit, setIntegral_indicator measurableSet_Iio,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (1 / 2) = Set.Ioo (0 : ℝ) (1 / 2) from
        Set.ext fun u ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (by norm_num)⟩, h.2⟩⟩,
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hQ0_memLp : MemLp Q₀ 2 P :=
    MemLp.of_bound
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
      2 (ae_of_all _ fun u ↦ by dsimp [Q₀]; split_ifs <;> norm_num)
  have hX_meas : Measurable X := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hY_meas : Measurable Y := hX_meas.neg
  have h_cdf_sym : ∀ (Z : ℝ → ℝ), Measurable Z →
      (∀ x : ℝ, cdf (P.map Z) x = if x < -1 then 0 else if x < 1 then 1 / 2 else 1) →
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, (P.map Z).quantile t = if t ≤ 1 / 2 then -1 else 1 := by
    intro Z hZm hcdf t ht
    have _ : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr ‹_›
    split_ifs with ht12
    · refine le_antisymm ((Measure.quantile_le_iff _ ht.1 ht.2).mpr ?_)
        (le_of_not_gt fun hlt ↦ ?_)
      · rw [hcdf (-1)]; norm_num; exact ht12
      · have hle := Measure.le_cdf_quantile (P.map Z) ht.2
        rw [hcdf] at hle
        simp only [hlt, ↓reduceIte] at hle; linarith [ht.1]
    · refine le_antisymm ((Measure.quantile_le_iff _ ht.1 ht.2).mpr ?_)
        (le_of_not_gt fun hlt ↦ ?_)
      · rw [hcdf 1]; norm_num; exact ht.2.le
      · have hle := Measure.le_cdf_quantile (P.map Z) ht.2
        rw [hcdf] at hle
        split_ifs at hle <;> linarith [ht.1]
  have hcdfX : ∀ x : ℝ, cdf (P.map X) x = if x < -1 then 0 else if x < 1 then 1 / 2 else 1 := by
    intro x
    rw [cdf_eq_real, Measure.real, Measure.map_apply hX_meas measurableSet_Iic,
      Measure.restrict_apply (hX_meas measurableSet_Iic)]
    split_ifs with hx1 hx2
    · have hpre : X ⁻¹' Set.Iic x = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
          X]; split_ifs <;> linarith
      simp [hpre]
    · have hx_ge : -1 ≤ x := not_lt.mp hx1
      have hpre : X ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, X]
        constructor
        · rintro ⟨h1, h0, _⟩
          by_cases hω : ω < 1 / 2
          · exact ⟨h0, hω⟩
          · simp only [hω, ↓reduceIte] at h1; linarith
        · rintro ⟨h0, hω⟩
          simp only [hω, ↓reduceIte]
          exact ⟨hx_ge, h0, hω.trans (by norm_num)⟩
      rw [hpre, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero]
    · have hx_ge : 1 ≤ x := not_lt.mp hx2
      have hpre : X ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          and_iff_right_iff_imp, X]
        intro _; split_ifs <;> linarith
      rw [hpre, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero]
  have hcdfY : ∀ x : ℝ, cdf (P.map Y) x = if x < -1 then 0 else if x < 1 then 1 / 2 else 1 := by
    intro x
    rw [cdf_eq_real, Measure.real, Measure.map_apply hY_meas measurableSet_Iic,
      Measure.restrict_apply (hY_meas measurableSet_Iic)]
    split_ifs with hx1 hx2
    · have hpre : Y ⁻¹' Set.Iic x = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
          Y, X]; split_ifs <;> linarith
      simp [hpre]
    · have hx_ge : -1 ≤ x := not_lt.mp hx1
      have hpre : Y ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (1 / 2 : ℝ) 1 := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          Set.mem_Ico, Y, X]
        constructor
        · rintro ⟨h1, _, hω1⟩
          by_cases hω : ω < 1 / 2
          · simp only [hω, ↓reduceIte] at h1; linarith
          · exact ⟨not_lt.mp hω, hω1⟩
        · rintro ⟨hω, hω1⟩
          simp only [not_lt.mpr hω, ↓reduceIte]
          exact ⟨by linarith, (by norm_num : (0 : ℝ) < 1 / 2).trans_le hω, hω1⟩
      rw [hpre, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    · have hx_ge : 1 ≤ x := not_lt.mp hx2
      have hpre : Y ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          and_iff_right_iff_imp, Y, X]
        intro _; split_ifs <;> linarith
      rw [hpre, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero]
  have hval_calc : ∀ (Z : ℝ → ℝ), (∀ t ∈ Set.Ioo (0 : ℝ) 1, (P.map Z).quantile t =
      if t ≤ 1 / 2 then -1 else 1) → spectralRiskMeasure Q₀ (P.map Z) = -1 := by
    intro Z hqZ
    rw [spectralRiskMeasure_apply]
    have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Q₀ t * (P.map Z).quantile t = (Set.Iio (1 / 2 : ℝ)).indicator (fun _ ↦ (-2 : ℝ)) t :=
      fun t ht ↦ by
        rw [hqZ t ht]
        simp only [Q₀, Set.indicator_apply, Set.mem_Iio]
        split_ifs <;> linarith
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Iio,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (1 / 2) = Set.Ioo (0 : ℝ) (1 / 2) from
        Set.ext fun u ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (by norm_num)⟩, h.2⟩⟩,
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hvalX := hval_calc X (h_cdf_sym X hX_meas hcdfX)
  have hvalY := hval_calc Y (h_cdf_sym Y hY_meas hcdfY)
  have hvalXY : spectralRiskMeasure Q₀ (P.map (X + Y)) = 0 := by
    have h0 : X + Y = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by simp [Y]
    rw [h0, Measure.map_const P (0 : ℝ), measure_univ, one_smul]
    have hq0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (Measure.dirac (0 : ℝ)).quantile t = 0 := fun t ht ↦
      Set.mem_singleton_iff.mp (ordConnected_singleton.quantile_mem (by simp) ht.1 ht.2)
    rw [spectralRiskMeasure_apply, setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [hq0 t ht, mul_zero], integral_zero]
  refine ⟨hQ0_nonneg, hQ0_int, hQ0_memLp, by linarith, ?_⟩
  simp only [quantileEnvelopeRisk_apply, Set.image_singleton, csSup_singleton]
  linarith

end Witnesses

end ProbabilityTheory
