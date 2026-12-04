module

public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
public import TauCeti.Probability.StochasticOrder

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.Monotone

/-!
# $L^2$-Regularity, Wasserstein Stability, and General Coherence of Spectral Risk Measures

This module extends `PaperLib.Probability.Decision.SpectralRiskMeasure` with Hilbert-space
separability and full $L^2$ / $L^\infty$ coherence for general measurable risk spectra:

1. **Separability of $L^2((0, 1))$**: `ProbabilityTheory.separableSpace_lp_two_Ioo` proves
   separability of `Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))` via polynomial approximation
   with rational coefficients.
2. **Wasserstein–quantile $L^p$ contractivity and $L^2$ stability**:
   `ProbabilityTheory.eLpNorm_quantile_sub_le_eLpNorm`,
   `ProbabilityTheory.memLp_quantile_of_memLp`, `ProbabilityTheory.memLp_quantile_of_memLp_id`,
   `ProbabilityTheory.integrableOn_mul_quantile_of_memLp_two`,
   `ProbabilityTheory.abs_spectralRiskMeasure_sub_le_of_memLp`, and
   `ProbabilityTheory.abs_spectralRiskMeasure_sub_spectrum_le_of_memLp`.
3. **Support bounds and $L^\infty$ stability**:
   `ProbabilityTheory.integrableOn_mul_quantile_of_ae_bound`,
   `ProbabilityTheory.spectralRiskMeasure_ae_bounds`,
   `ProbabilityTheory.spectralRiskMeasure_mono_ae`, and
   `ProbabilityTheory.abs_spectralRiskMeasure_sub_le_of_ae_abs_sub_le`.
4. **General coherence of spectral risk measures**:
   `ProbabilityTheory.spectralRiskMeasure_add_le_of_isRiskSpectrum`,
   `ProbabilityTheory.spectralRiskMeasure_add_le_of_ae_bound`, and
   `ProbabilityTheory.isCoherentRiskMeasure_lpSpectralRiskMeasure` prove subadditivity and
   coherence for every `IsRiskSpectrum σ` by dyadic step-spectrum approximation and Kusuoka
   summation by parts.

## Main declarations

* `ProbabilityTheory.separableSpace_lp_two_Ioo`
* `ProbabilityTheory.eLpNorm_quantile_sub_le_eLpNorm`, `ProbabilityTheory.memLp_quantile_of_memLp`,
  `ProbabilityTheory.memLp_quantile_of_memLp_id`
* `ProbabilityTheory.integrableOn_mul_quantile_of_memLp_two`,
  `ProbabilityTheory.abs_spectralRiskMeasure_sub_le_of_memLp`,
  `ProbabilityTheory.abs_spectralRiskMeasure_sub_spectrum_le_of_memLp`
* `ProbabilityTheory.integrableOn_mul_quantile_of_ae_bound`,
  `ProbabilityTheory.spectralRiskMeasure_ae_bounds`,
  `ProbabilityTheory.spectralRiskMeasure_mono_ae`,
  `ProbabilityTheory.abs_spectralRiskMeasure_sub_le_of_ae_abs_sub_le`
* `ProbabilityTheory.spectralRiskMeasure_add_le_of_isRiskSpectrum`,
  `ProbabilityTheory.spectralRiskMeasure_add_le_of_ae_bound`,
  `ProbabilityTheory.isCoherentRiskMeasure_lpSpectralRiskMeasure`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Separability of `Lp ℝ 2` on `(0, 1)` -/

section UnitLpSeparable

private def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure]⟩

private lemma memLp_poly_unitInterval (p : ℝ[X]) :
    MemLp (fun x : ℝ ↦ p.eval x) 2 unitIntervalMeasure := by
  let M : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k|
  refine MemLp.of_bound p.continuous.aestronglyMeasurable M ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_pos hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)

private def ratPolyFun (t : Σ n : ℕ, Fin n → ℚ) (x : ℝ) : ℝ :=
  ∑ k : Fin t.1, (t.2 k : ℝ) * x ^ k.1

private lemma memLp_ratPolyFun_unitInterval (t : Σ n : ℕ, Fin n → ℚ) :
    MemLp (ratPolyFun t) 2 unitIntervalMeasure := by
  have heq : ratPolyFun t =
      fun x ↦ (∑ k : Fin t.1, Polynomial.C (t.2 k : ℝ) * Polynomial.X ^ k.1).eval x := by
    ext x; simp [ratPolyFun, Polynomial.eval_finsetSum]
  rw [heq]
  exact memLp_poly_unitInterval _

private lemma dist_toLp_le_of_abs_le {f g : ℝ → ℝ} (hf : MemLp f 2 unitIntervalMeasure)
    (hg : MemLp g 2 unitIntervalMeasure) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x - g x| ≤ δ) :
    dist (hf.toLp f) (hg.toLp g) ≤ δ := by
  rw [Lp.dist_def (hf.toLp f) (hg.toLp g), eLpNorm_congr_ae (hf.coeFn_toLp.sub hg.coeFn_toLp)]
  have hle : eLpNorm (fun x ↦ f x - g x) 2 unitIntervalMeasure ≤ ENNReal.ofReal δ := by
    have hbound : eLpNorm (fun x ↦ f x - g x) 2 unitIntervalMeasure ≤
        unitIntervalMeasure Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ :=
      eLpNorm_le_of_ae_bound (hf.sub hg).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (Real.norm_eq_abs _).trans_le (hbd x hx))
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hδ)

/-- The Hilbert space `Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))` is separable. -/
theorem separableSpace_lp_two_Ioo :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  change TopologicalSpace.SeparableSpace (Lp ℝ 2 unitIntervalMeasure)
  let ratAtom : (Σ n : ℕ, Fin n → ℚ) → Lp ℝ 2 unitIntervalMeasure := fun t ↦
    (memLp_ratPolyFun_unitInterval t).toLp (ratPolyFun t)
  refine ⟨⟨Set.range ratAtom, Set.countable_range ratAtom, fun f ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hdense :
      DenseRange (BoundedContinuousFunction.toLp (E := ℝ) 2 unitIntervalMeasure ℝ) :=
    BoundedContinuousFunction.toLp_denseRange ℝ unitIntervalMeasure ℝ (by norm_num)
  obtain ⟨_, ⟨g, rfl⟩, hgf⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_eq ▸ Set.mem_univ f) (ε / 3) (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
    (ε / 3) (by positivity)
  let N : ℕ := p.natDegree + 1
  have hN : 0 < (N : ℝ) := by positivity
  let η : ℝ := ε / (3 * N)
  have hη : 0 < η := by positivity
  have hcoeff : ∀ k : Fin N, ∃ r : ℚ, |(r : ℝ) - p.coeff k.1| < η := fun k ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show p.coeff k.1 - η < p.coeff k.1 + η by linarith)
    exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose rc hrc using hcoeff
  let t : Σ n : ℕ, Fin n → ℚ := ⟨N, rc⟩
  have hq_eval : ∀ x ∈ Set.Icc (0 : ℝ) 1, |ratPolyFun t x - p.eval x| ≤ ε / 3 := by
    intro x hx
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range
      (fun k ↦ p.coeff k * x ^ k), show ratPolyFun t x =
        ∑ k : Fin N, (rc k : ℝ) * x ^ k.1 from rfl, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin N, |(rc k : ℝ) * x ^ k.1 - p.coeff k.1 * x ^ k.1|
        = ∑ k : Fin N, |(rc k : ℝ) - p.coeff k.1| * |x| ^ k.1 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, abs_mul, abs_pow]
      _ ≤ ∑ _k : Fin N, η * 1 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul (hrc k).le (by rw [abs_of_nonneg hx.1]; exact pow_le_one₀ hx.1 hx.2)
            (by positivity) (by positivity)
      _ = ε / 3 := by
          simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, η]
          field_simp [hN.ne']
  have hpg_mem : MemLp (fun x : ℝ ↦ p.eval x) 2 unitIntervalMeasure := memLp_poly_unitInterval p
  have hg_mem : MemLp (fun x : ℝ ↦ g x) 2 unitIntervalMeasure :=
    (BoundedContinuousFunction.memLp_top g).mono_exponent le_top
  have hglp_eq : BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ g = hg_mem.toLp g :=
    Lp.ext ((BoundedContinuousFunction.coeFn_toLp 2 unitIntervalMeasure ℝ g).trans
      hg_mem.coeFn_toLp.symm)
  have h1 : dist (ratAtom t) (hpg_mem.toLp _) ≤ ε / 3 :=
    dist_toLp_le_of_abs_le _ _ (by positivity) fun x hx ↦ hq_eval x ⟨hx.1.le, hx.2.le⟩
  have h2 : dist (hpg_mem.toLp _) (hg_mem.toLp g) ≤ ε / 3 :=
    dist_toLp_le_of_abs_le _ _ (by positivity) fun x hx ↦ (hp x ⟨hx.1.le, hx.2.le⟩).le
  have hqg : dist (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ g) (ratAtom t) ≤
      2 * (ε / 3) := by
    rw [dist_comm, hglp_eq]
    calc dist (ratAtom t) (hg_mem.toLp g)
        ≤ dist (ratAtom t) (hpg_mem.toLp _) + dist (hpg_mem.toLp _) (hg_mem.toLp g) :=
          dist_triangle _ _ _
      _ ≤ 2 * (ε / 3) := by linarith
  refine ⟨ratAtom t, Set.mem_range_self t, ?_⟩
  calc dist f (ratAtom t)
      ≤ dist f (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ g) +
          dist (BoundedContinuousFunction.toLp 2 unitIntervalMeasure ℝ g) (ratAtom t) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end UnitLpSeparable

/-! ### 2. Wasserstein–Quantile Contractivity and $L^2$ / $L^\infty$ Regularity -/

section SpectralRegularity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Wasserstein–quantile $L^p$ contractivity**: for any `1 ≤ p ≤ ∞` and `AEMeasurable`
real random variables `X, Y` on a probability space `(Ω, P)`, the $L^p(0, 1)$ distance between
their quantile functions is bounded above by `eLpNorm (X - Y) p P`. -/
theorem eLpNorm_quantile_sub_le_eLpNorm {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    eLpNorm (fun t ↦ (P.map X).quantile t - (P.map Y).quantile t) p
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤ eLpNorm (fun ω ↦ X ω - Y ω) p P := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  let π : Measure (ℝ × ℝ) := P.map (fun ω ↦ (X ω, Y ω))
  have hπ : TauCeti.IsCoupling π (P.map X) (P.map Y) :=
    ⟨Measure.fst_map_prodMk₀ hX hY, Measure.snd_map_prodMk₀ hX hY⟩
  rw [← TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub hp]
  refine (TauCeti.wassersteinEDist_le hπ p).trans_eq ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable (hX.prodMk hY)]
  refine eLpNorm_congr_eNorm_ae
    (measurable_edist.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable
    (hX.sub hY).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  simp [Function.comp_apply, eDist_eq_eNorm_sub, eNorm_eq_self]

/-- Any `MemLp X p P` random variable (`1 ≤ p ≤ ∞`) has quantile function in `MemLp _ p` on
`(0, 1)`. -/
theorem memLp_quantile_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {X : Ω → ℝ} (hX : MemLp X p P) :
    MemLp (P.map X).quantile p (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have _ : IsProbabilityMeasure (P.map (0 : Ω → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff aemeasurable_zero).mpr ‹_›
  have h0 := eLpNorm_quantile_sub_le_eLpNorm hp hX.aemeasurable aemeasurable_zero
  have hq0 :
      (fun t ↦ (P.map X).quantile t - (P.map (0 : Ω → ℝ)).quantile t) =ᵐ[unitIntervalMeasure]
        (P.map X).quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmem : (P.map (0 : Ω → ℝ)).quantile t ∈ ({0} : Set ℝ) :=
      ordConnected_singleton.quantile_mem
        ((mem_ae_map_iff aemeasurable_zero (measurableSet_singleton 0)).mpr
          (ae_of_all _ fun _ ↦ rfl)) ht.1 ht.2
    rw [Set.mem_singleton_iff.mp hmem, sub_zero]
  change eLpNorm (P.map X).quantile p unitIntervalMeasure < ∞
  rw [← eLpNorm_congr_ae hq0]
  exact h0.trans_lt (by simpa only [Pi.zero_apply, sub_zero] using hX.eLpNorm_lt_top)

/-- A probability measure `μ` on `ℝ` with `MemLp id p μ` (`1 ≤ p ≤ ∞`) has quantile function in
`MemLp _ p` on `(0, 1)`. -/
theorem memLp_quantile_of_memLp_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hμ : MemLp id p μ) :
    MemLp μ.quantile p (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  simpa only [Measure.map_id] using memLp_quantile_of_memLp (P := μ) hp hμ

private lemma memLp_id_map_of_memLp {P : Measure Ω} {p : ℝ≥0∞} {X : Ω → ℝ}
    (hX : MemLp X p P) : MemLp id p (P.map X) :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma holderConjugate_two_two : (2 : ℝ).HolderConjugate 2 :=
  Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma integrableOn_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 unitIntervalMeasure) (hg : MemLp g 2 unitIntervalMeasure) :
    IntegrableOn (fun t ↦ f t * g t) (Set.Ioo (0 : ℝ) 1) :=
  memLp_one_iff_integrable.mp (hf.fun_mul hg)

/-- Cauchy–Schwarz $L^2$ integrability for `σ * μ.quantile` on `(0, 1)`. -/
theorem integrableOn_mul_quantile_of_memLp_two {σ : ℝ → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hσ : MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hμ : MemLp id 2 μ) :
    IntegrableOn (fun t ↦ σ t * μ.quantile t) (Set.Ioo (0 : ℝ) 1) :=
  integrableOn_mul_of_memLp_two hσ (memLp_quantile_of_memLp_id (by norm_num) hμ)

/-- Cauchy–Schwarz $L^2$ inner-product bound on `(0, 1)`. -/
lemma abs_integral_mul_le_eLpNorm_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    |∫ t in Set.Ioo (0 : ℝ) 1, f t * g t| ≤
      (eLpNorm f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal *
        (eLpNorm g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal := by
  change MemLp f 2 unitIntervalMeasure at hf
  change MemLp g 2 unitIntervalMeasure at hg
  have hf' : MemLp f (ENNReal.ofReal 2) unitIntervalMeasure := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) unitIntervalMeasure := by simpa using hg
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq holderConjugate_two_two hf' hg'
  have hnorm_eq : ∀ h : ℝ → ℝ, MemLp h 2 unitIntervalMeasure →
      (∫ t, ‖h t‖ ^ (2 : ℝ) ∂unitIntervalMeasure) ^ (1 / (2 : ℝ)) =
        (eLpNorm h 2 unitIntervalMeasure).toReal := fun h hh ↦ by
    have hlint : ∫⁻ t, ENNReal.ofReal (‖h t‖ ^ (2 : ℝ)) ∂unitIntervalMeasure =
        ∫⁻ t, ‖h t‖ₑ ^ (2 : ℝ) ∂unitIntervalMeasure := lintegral_congr fun t ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hh.aestronglyMeasurable, ENNReal.toReal_ofNat,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
        (hh.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
      hlint, ← ENNReal.toReal_rpow]
  calc |∫ t in Set.Ioo (0 : ℝ) 1, f t * g t|
      ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t * g t‖ := abs_integral_le_integral_abs
    _ = ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖ * ‖g t‖ := by simp_rw [norm_mul]
    _ ≤ (∫ t, ‖f t‖ ^ (2 : ℝ) ∂unitIntervalMeasure) ^ (1 / (2 : ℝ)) *
          (∫ t, ‖g t‖ ^ (2 : ℝ) ∂unitIntervalMeasure) ^ (1 / (2 : ℝ)) := hholder
    _ = (eLpNorm f 2 unitIntervalMeasure).toReal * (eLpNorm g 2 unitIntervalMeasure).toReal := by
          rw [hnorm_eq f hf, hnorm_eq g hg]

/-- **Cauchy–Schwarz $L^2$ stability of `spectralRiskMeasure` in the random variable**: for
`σ ∈ L²(0, 1)` and `X, Y ∈ L²(P)`,
`|M_σ(P.map X) - M_σ(P.map Y)| ≤ ‖σ‖_{L²(0,1)} · ‖X - Y‖_{L²(P)}`. -/
theorem abs_spectralRiskMeasure_sub_le_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |spectralRiskMeasure σ (P.map X) - spectralRiskMeasure σ (P.map Y)| ≤
      (eLpNorm σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal *
        (eLpNorm (fun ω ↦ X ω - Y ω) 2 P).toReal := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hqX := memLp_quantile_of_memLp (by norm_num) hX
  have hqY := memLp_quantile_of_memLp (by norm_num) hY
  rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply,
    ← integral_sub (integrableOn_mul_of_memLp_two hσ hqX) (integrableOn_mul_of_memLp_two hσ hqY)]
  have heq : (fun t ↦ σ t * (P.map X).quantile t - σ t * (P.map Y).quantile t) =
      fun t ↦ σ t * ((P.map X).quantile t - (P.map Y).quantile t) := by ext t; ring
  rw [heq]
  calc |∫ t in Set.Ioo (0 : ℝ) 1, σ t * ((P.map X).quantile t - (P.map Y).quantile t)|
      ≤ (eLpNorm σ 2 unitIntervalMeasure).toReal *
          (eLpNorm (fun t ↦ (P.map X).quantile t - (P.map Y).quantile t) 2
            unitIntervalMeasure).toReal :=
        abs_integral_mul_le_eLpNorm_two hσ (hqX.sub hqY)
    _ ≤ (eLpNorm σ 2 unitIntervalMeasure).toReal *
          (eLpNorm (fun ω ↦ X ω - Y ω) 2 P).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hX.sub hY).eLpNorm_ne_top
          (eLpNorm_quantile_sub_le_eLpNorm (by norm_num) hX.aemeasurable hY.aemeasurable))
          ENNReal.toReal_nonneg

/-- **Cauchy–Schwarz $L^2$ stability of `spectralRiskMeasure` in the risk spectrum**: for
`σ₁, σ₂ ∈ L²(0, 1)` and `μ` with finite second moment,
`|M_{σ₁}(μ) - M_{σ₂}(μ)| ≤ ‖σ₁ - σ₂‖_{L²(0,1)} · ‖q_μ‖_{L²(0,1)}`. -/
theorem abs_spectralRiskMeasure_sub_spectrum_le_of_memLp {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    |spectralRiskMeasure σ₁ μ - spectralRiskMeasure σ₂ μ| ≤
      (eLpNorm (fun t ↦ σ₁ t - σ₂ t) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal *
        (eLpNorm μ.quantile 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal := by
  have hq : MemLp μ.quantile 2 unitIntervalMeasure := memLp_quantile_of_memLp_id (by norm_num) hμ
  rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply,
    ← integral_sub (integrableOn_mul_of_memLp_two hσ₁ hq) (integrableOn_mul_of_memLp_two hσ₂ hq)]
  have heq : (fun t ↦ σ₁ t * μ.quantile t - σ₂ t * μ.quantile t) =
      fun t ↦ (σ₁ t - σ₂ t) * μ.quantile t := by ext t; ring
  rw [heq]
  exact abs_integral_mul_le_eLpNorm_two (hσ₁.sub hσ₂) hq

private lemma integrableOn_mul_abs_quantile_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X : Ω → ℝ} (hX : AEMeasurable X P)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, |X ω| ≤ M) :
    IntegrableOn (fun t ↦ σ t * |(P.map X).quantile t|) (Set.Ioo (0 : ℝ) 1) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hIcc : ∀ᵐ x ∂P.map X, x ∈ Set.Icc (-M) M :=
    (mem_ae_map_iff hX measurableSet_Icc).mpr (hM.mono fun _ hω ↦ abs_le.mp hω)
  refine (hσ.integrableOn.norm.const_mul (max M 0)).mono'
    (hσ.integrableOn.aestronglyMeasurable.mul
      (Measure.measurable_quantile (P.map X)).norm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hqt := ordConnected_Icc.quantile_mem hIcc ht.1 ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((abs_le.mpr hqt).trans (le_max_left M 0))
    (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Integrability of `σ * (P.map X).quantile` on `(0, 1)` whenever `σ` is a risk spectrum and
`X` is almost surely bounded. -/
theorem integrableOn_mul_quantile_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X : Ω → ℝ} (hX : AEMeasurable X P)
    {M : ℝ} (hM : ∀ᵐ ω ∂P, |X ω| ≤ M) :
    IntegrableOn (fun t ↦ σ t * (P.map X).quantile t) (Set.Ioo (0 : ℝ) 1) := by
  refine (integrableOn_mul_abs_quantile_of_ae_bound hσ hX hM).mono'
    (hσ.integrableOn.aestronglyMeasurable.mul
      (Measure.measurable_quantile (P.map X)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ.nonneg_of_mem_Ioo ht), le_rfl]

/-- **Support-boundedness of `spectralRiskMeasure`**: for any risk spectrum `σ`, if
`a ≤ X ≤ b` `P`-almost surely, then `a ≤ spectralRiskMeasure σ (P.map X) ≤ b`. -/
theorem spectralRiskMeasure_ae_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X : Ω → ℝ} (hX : AEMeasurable X P)
    {a b : ℝ} (ha : ∀ᵐ ω ∂P, a ≤ X ω) (hb : ∀ᵐ ω ∂P, X ω ≤ b) :
    a ≤ spectralRiskMeasure σ (P.map X) ∧ spectralRiskMeasure σ (P.map X) ≤ b := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hIcc : ∀ᵐ x ∂P.map X, x ∈ Set.Icc a b :=
    (mem_ae_map_iff hX measurableSet_Icc).mpr (ha.and hb)
  have hM : ∀ᵐ ω ∂P, |X ω| ≤ max |a| |b| := (ha.and hb).mono fun _ ⟨h1, h2⟩ ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hint := integrableOn_mul_quantile_of_ae_bound hσ hX hM
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (P.map X).quantile t ∈ Set.Icc a b := fun t ht ↦
    ordConnected_Icc.quantile_mem hIcc ht.1 ht.2
  have hlo : ∫ t in Set.Ioo (0 : ℝ) 1, a * σ t ≤ spectralRiskMeasure σ (P.map X) := by
    rw [spectralRiskMeasure_apply]
    refine setIntegral_mono_on (hσ.integrableOn.const_mul a) hint measurableSet_Ioo fun t ht ↦ ?_
    rw [mul_comm a (σ t)]
    exact mul_le_mul_of_nonneg_left (hq t ht).1 (hσ.nonneg_of_mem_Ioo ht)
  have hhi : spectralRiskMeasure σ (P.map X) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, b * σ t := by
    rw [spectralRiskMeasure_apply]
    refine setIntegral_mono_on hint (hσ.integrableOn.const_mul b) measurableSet_Ioo fun t ht ↦ ?_
    rw [mul_comm b (σ t)]
    exact mul_le_mul_of_nonneg_left (hq t ht).2 (hσ.nonneg_of_mem_Ioo ht)
  rw [integral_const_mul, hσ.setIntegral_eq_one, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Almost-everywhere monotonicity of `spectralRiskMeasure`**: if `σ` is a risk spectrum and
`X ≤ Y` `P`-almost surely on integrable-quantile random variables, then
`spectralRiskMeasure σ (P.map X) ≤ spectralRiskMeasure σ (P.map Y)`. -/
theorem spectralRiskMeasure_mono_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_int : IntegrableOn (fun t ↦ σ t * (P.map X).quantile t) (Set.Ioo (0 : ℝ) 1))
    (hY_int : IntegrableOn (fun t ↦ σ t * (P.map Y).quantile t) (Set.Ioo (0 : ℝ) 1))
    (hXY : X ≤ᵐ[P] Y) :
    spectralRiskMeasure σ (P.map X) ≤ spectralRiskMeasure σ (P.map Y) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  exact spectralRiskMeasure_mono_of_cdf_le (fun _ ht ↦ hσ.nonneg_of_mem_Ioo ht) hX_int hY_int
    (HasLaw.cdf_le_of_ae_le ⟨hX, rfl⟩ ⟨hY, rfl⟩ hXY)

/-- **$L^\infty$ $1$-Lipschitz bound for `spectralRiskMeasure`**: if `|X - Y| ≤ ε` `P`-almost
surely on bounded random variables, then
`|spectralRiskMeasure σ (P.map X) - spectralRiskMeasure σ (P.map Y)| ≤ ε`. -/
theorem abs_spectralRiskMeasure_sub_le_of_ae_abs_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY)
    {ε : ℝ} (hXY : ∀ᵐ ω ∂P, |X ω - Y ω| ≤ ε) :
    |spectralRiskMeasure σ (P.map X) - spectralRiskMeasure σ (P.map Y)| ≤ ε := by
  have hX_int := integrableOn_mul_quantile_of_ae_bound hσ hX hMX
  have hY_int := integrableOn_mul_quantile_of_ae_bound hσ hY hMY
  have hMX' : ∀ᵐ ω ∂P, |X ω + ε| ≤ MX + |ε| :=
    hMX.mono fun _ hω ↦ (abs_add_le _ _).trans (add_le_add hω le_rfl)
  have hMY' : ∀ᵐ ω ∂P, |Y ω + ε| ≤ MY + |ε| :=
    hMY.mono fun _ hω ↦ (abs_add_le _ _).trans (add_le_add hω le_rfl)
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have h1 : spectralRiskMeasure σ (P.map X) ≤ spectralRiskMeasure σ (P.map Y) + ε := by
    have hmap : P.map (fun ω ↦ Y ω + ε) = (P.map Y).map (· + ε) :=
      (AEMeasurable.map_map_of_aemeasurable (g := (· + ε))
        (measurable_id.add_const ε).aemeasurable hY).symm
    have hmono := spectralRiskMeasure_mono_ae hσ hX (hY.add_const ε) hX_int
      (integrableOn_mul_quantile_of_ae_bound hσ (hY.add_const ε) hMY')
      (hXY.mono fun _ hω ↦ by linarith [(abs_le.mp hω).2])
    rwa [hmap, spectralRiskMeasure_map_add_const hσ.setIntegral_eq_one hY_int ε] at hmono
  have h2 : spectralRiskMeasure σ (P.map Y) ≤ spectralRiskMeasure σ (P.map X) + ε := by
    have hmap : P.map (fun ω ↦ X ω + ε) = (P.map X).map (· + ε) :=
      (AEMeasurable.map_map_of_aemeasurable (g := (· + ε))
        (measurable_id.add_const ε).aemeasurable hX).symm
    have hmono := spectralRiskMeasure_mono_ae hσ hY (hX.add_const ε) hY_int
      (integrableOn_mul_quantile_of_ae_bound hσ (hX.add_const ε) hMX')
      (hXY.mono fun _ hω ↦ by linarith [(abs_le.mp hω).1])
    rwa [hmap, spectralRiskMeasure_map_add_const hσ.setIntegral_eq_one hX_int ε] at hmono
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end SpectralRegularity

/-! ### 3. General Subadditivity and Coherence of `spectralRiskMeasure` -/

section SpectralCoherence

variable {Ω : Type*} [MeasurableSpace Ω]

private def dyadicPart (n : ℕ) : ℕ := 2 ^ n - 1

private lemma dyadicPart_add_one (n : ℕ) : dyadicPart n + 1 = 2 ^ n :=
  Nat.sub_add_cancel Nat.one_le_two_pow

private def dyadicBreakpoints (n : ℕ) : Fin (dyadicPart n + 2) → ℝ :=
  fun k ↦ (k.1 : ℝ) / (2 ^ n : ℝ)

private lemma dyadicBreakpoints_strictMono (n : ℕ) : StrictMono (dyadicBreakpoints n) :=
  fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

private lemma dyadicBreakpoints_zero (n : ℕ) : dyadicBreakpoints n 0 = 0 := by
  simp [dyadicBreakpoints]

private lemma dyadicBreakpoints_last (n : ℕ) :
    dyadicBreakpoints n (Fin.last (dyadicPart n + 1)) = 1 := by
  rw [dyadicBreakpoints, Fin.val_last, dyadicPart_add_one, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

private def dyadicHeights (σ : ℝ → ℝ) (n : ℕ) : Fin (dyadicPart n + 1) → ℝ :=
  fun i ↦ σ (dyadicBreakpoints n i.castSucc)

private lemma dyadicIndex (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ i : Fin (dyadicPart n + 1),
      u ∈ Set.Ico (dyadicBreakpoints n i.castSucc) (dyadicBreakpoints n i.succ) ∧
        u - 1 / (2 ^ n : ℝ) ≤ dyadicBreakpoints n i.castSucc := by
  have hpow_pos : (0 : ℝ) < 2 ^ n := by positivity
  let k : ℕ := Nat.floor (u * (2 ^ n : ℝ))
  have hk_le : (k : ℝ) ≤ u * (2 ^ n : ℝ) := Nat.floor_le (mul_nonneg hu.1.le hpow_pos.le)
  have hk_lt_add : u * (2 ^ n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_lt_pow : k < dyadicPart n + 1 := by
    rw [dyadicPart_add_one]
    have hkr : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      push_cast; exact hk_le.trans_lt (by nlinarith [hu.2])
    exact Nat.cast_lt.mp hkr
  let i : Fin (dyadicPart n + 1) := ⟨k, hk_lt_pow⟩
  have hu_mem : u ∈ Set.Ico (dyadicBreakpoints n i.castSucc) (dyadicBreakpoints n i.succ) := by
    refine ⟨(div_le_iff₀ hpow_pos).mpr hk_le, (lt_div_iff₀ hpow_pos).mpr ?_⟩
    simpa [i, Nat.cast_add, Nat.cast_one] using hk_lt_add
  refine ⟨i, hu_mem, ?_⟩
  have h2' := hu_mem.2
  dsimp only [dyadicBreakpoints, Fin.val_succ] at h2'
  have h2mul := (lt_div_iff₀ hpow_pos).mp h2'
  rw [sub_le_iff_le_add, dyadicBreakpoints, Fin.val_castSucc, ← add_div,
    le_div_iff₀ hpow_pos]
  simpa [i, Nat.cast_add, Nat.cast_one] using h2mul.le

private lemma dyadicStep_le_of_mem_Ioo {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n) u ∧
      stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n) u ≤ σ u := by
  obtain ⟨i, hi, _⟩ := dyadicIndex n hu
  rw [stepSpectrum_eq_of_mem_Ico (dyadicBreakpoints_strictMono n) (dyadicBreakpoints_last n) _ hi]
  have hpt : dyadicBreakpoints n i.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨dyadicBreakpoints_zero n ▸ (dyadicBreakpoints_strictMono n).monotone (Fin.zero_le _),
      hi.1.trans_lt hu.2⟩
  exact ⟨hσ.nonneg _ hpt, hσ.monotoneOn hpt ⟨hu.1.le, hu.2⟩ hi.1⟩

private lemma tendsto_dyadicStep_ae {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    ∀ᵐ u ∂unitIntervalMeasure,
      Tendsto (fun n : ℕ ↦ stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n) u)
        atTop (𝓝 (σ u)) := by
  have hcnt : ({u ∈ Set.Ico (0 : ℝ) 1 | ¬ ContinuousWithinAt σ (Set.Ico (0 : ℝ) 1) u}).Countable :=
    hσ.monotoneOn.countable_not_continuousWithinAt
  have hnull : unitIntervalMeasure {u ∈ Set.Ico (0 : ℝ) 1 |
      ¬ ContinuousWithinAt σ (Set.Ico (0 : ℝ) 1) u} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (hcnt.measure_zero volume).le)
  have hae_cont : ∀ᵐ u ∂unitIntervalMeasure,
      u ∈ Set.Ioo (0 : ℝ) 1 ∧ ContinuousWithinAt σ (Set.Ico (0 : ℝ) 1) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      compl_mem_ae_iff.mpr hnull] with u hu hnot
    refine ⟨hu, ?_⟩
    by_contra hc
    exact hnot ⟨⟨hu.1.le, hu.2⟩, hc⟩
  filter_upwards [hae_cont] with u ⟨hu, hcont⟩
  have h2_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 ^ n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hval : ∀ n : ℕ, ∃ x ∈ Set.Ico (0 : ℝ) 1,
      stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n) u = σ x ∧
        u - 1 / (2 ^ n : ℝ) ≤ x ∧ x ≤ u := fun n ↦ by
    obtain ⟨i, hi, hlo⟩ := dyadicIndex n hu
    refine ⟨dyadicBreakpoints n i.castSucc, ⟨dyadicBreakpoints_zero n ▸
      (dyadicBreakpoints_strictMono n).monotone (Fin.zero_le _), hi.1.trans_lt hu.2⟩,
      stepSpectrum_eq_of_mem_Ico (dyadicBreakpoints_strictMono n) (dyadicBreakpoints_last n) _ hi,
      hlo, hi.1⟩
  choose xn hxn_mem hxn_eq hxn_lo hxn_hi using hval
  have hxn_tend : Tendsto xn atTop (𝓝 u) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds.sub h2_tend)
      tendsto_const_nhds hxn_lo hxn_hi
  have hlim := hcont.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hxn_tend, Eventually.of_forall hxn_mem⟩)
  simpa only [Function.comp_def, ← hxn_eq] using hlim

private lemma tendsto_spectralRiskMeasure_dyadicStep {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    {μ : Measure ℝ}
    (hq_int : IntegrableOn (fun t ↦ σ t * |μ.quantile t|) (Set.Ioo (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦
        spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n)) μ)
      atTop (𝓝 (spectralRiskMeasure σ μ)) := by
  simp_rw [spectralRiskMeasure_apply]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ σ t * |μ.quantile t|)
    (fun n ↦ ?_) hq_int (fun n ↦ ?_) ?_
  · have hmeas : Measurable (stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n)) := by
      rw [stepSpectrum_def]
      refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Ico
    exact (hmeas.mul (Measure.measurable_quantile μ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hbd := dyadicStep_le_of_mem_Ioo hσ n ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbd.1]
    exact mul_le_mul_of_nonneg_right hbd.2 (abs_nonneg _)
  · filter_upwards [tendsto_dyadicStep_ae hσ] with t ht
    exact ht.mul_const (μ.quantile t)

private lemma spectralRiskMeasure_dyadicStep_add_le {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) (n : ℕ) {X Y : Ω → ℝ}
    (hX_int : Integrable X P) (hY_int : Integrable Y P) :
    spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n))
        (P.map (X + Y)) ≤
      spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n)) (P.map X) +
        spectralRiskMeasure (stepSpectrum (dyadicBreakpoints n) (dyadicHeights σ n))
          (P.map Y) := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_int.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_int.aemeasurable).mpr ‹_›
  have hXY_int : Integrable (X + Y) P := hX_int.add hY_int
  have _ : IsProbabilityMeasure (P.map (X + Y)) :=
    (Measure.isProbabilityMeasure_map_iff hXY_int.aemeasurable).mpr ‹_›
  have hid : ∀ {Z : Ω → ℝ}, Integrable Z P → Integrable id (P.map Z) := fun hZ ↦
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  have ht := dyadicBreakpoints_strictMono n
  have ht0 := dyadicBreakpoints_zero n
  have ht1 := dyadicBreakpoints_last n
  rw [spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht ht0 ht1 _
      ((Measure.integrableOn_quantile_iff _).mpr (hid hXY_int)),
    spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht ht0 ht1 _
      ((Measure.integrableOn_quantile_iff _).mpr (hid hX_int)),
    spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht ht0 ht1 _
      ((Measure.integrableOn_quantile_iff _).mpr (hid hY_int)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ht_lt : ∀ k : Fin (dyadicPart n + 1), dyadicBreakpoints n k.castSucc < 1 := fun k ↦
    ht1 ▸ ht (Fin.castSucc_lt_last k)
  have hs_nonneg : ∀ k : Fin (dyadicPart n + 1), 0 ≤ dyadicHeights σ n k := fun k ↦
    hσ.nonneg _ ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht_lt k⟩
  have hs_mono : Monotone (dyadicHeights σ n) := fun i₁ i₂ hle ↦
    hσ.monotoneOn ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht_lt i₁⟩
      ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht_lt i₂⟩
      (ht.monotone (Fin.castSucc_le_castSucc_iff.mpr hle))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (kusuokaWeight_nonneg ht_lt hs_nonneg hs_mono j)
  by_cases hj0 : j = 0
  · subst hj0
    rw [Fin.castSucc_zero, ht0, expectedShortfall_zero, expectedShortfall_zero,
      expectedShortfall_zero,
      integral_map (f := fun x : ℝ ↦ x) hXY_int.aemeasurable aestronglyMeasurable_id,
      integral_map (f := fun x : ℝ ↦ x) hX_int.aemeasurable aestronglyMeasurable_id,
      integral_map (f := fun x : ℝ ↦ x) hY_int.aemeasurable aestronglyMeasurable_id]
    exact (integral_add hX_int hY_int).le
  · have hj_pos : 0 < dyadicBreakpoints n j.castSucc := by
      rw [← ht0]; exact ht (Fin.castSucc_pos (Fin.pos_iff_ne_zero.mpr hj0))
    simpa only [rvExpectedShortfall_apply] using
      rvExpectedShortfall_add_le ⟨hj_pos, ht_lt j⟩ hX_int hY_int

/-- **General subadditivity of `spectralRiskMeasure` on $L^2$**: for every risk spectrum
`σ ∈ L²(0, 1)` and `X, Y ∈ L²(P)`,
`M_σ(P.map (X + Y)) ≤ M_σ(P.map X) + M_σ(P.map Y)`. -/
theorem spectralRiskMeasure_add_le_of_isRiskSpectrum {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    (hσ2 : MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    spectralRiskMeasure σ (P.map (X + Y)) ≤
      spectralRiskMeasure σ (P.map X) + spectralRiskMeasure σ (P.map Y) := by
  have hXY : MemLp (X + Y) 2 P := hX.add hY
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map (X + Y)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr ‹_›
  have hint_abs : ∀ {Z : Ω → ℝ}, MemLp Z 2 P →
      IntegrableOn (fun t ↦ σ t * |(P.map Z).quantile t|) (Set.Ioo (0 : ℝ) 1) := fun hZ ↦
    integrableOn_mul_of_memLp_two hσ2 (memLp_quantile_of_memLp (by norm_num) hZ).abs
  exact le_of_tendsto_of_tendsto
    (tendsto_spectralRiskMeasure_dyadicStep hσ (hint_abs hXY))
    ((tendsto_spectralRiskMeasure_dyadicStep hσ (hint_abs hX)).add
      (tendsto_spectralRiskMeasure_dyadicStep hσ (hint_abs hY)))
    (Eventually.of_forall fun n ↦ spectralRiskMeasure_dyadicStep_add_le hσ n
      (hX.integrable (by norm_num)) (hY.integrable (by norm_num)))

/-- **General subadditivity of `spectralRiskMeasure` on bounded random variables**: holds for
every `IsRiskSpectrum σ` without assuming `σ ∈ L²(0, 1)`. -/
theorem spectralRiskMeasure_add_le_of_ae_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {MX MY : ℝ} (hMX : ∀ᵐ ω ∂P, |X ω| ≤ MX) (hMY : ∀ᵐ ω ∂P, |Y ω| ≤ MY) :
    spectralRiskMeasure σ (P.map (X + Y)) ≤
      spectralRiskMeasure σ (P.map X) + spectralRiskMeasure σ (P.map Y) := by
  have hX1 : Integrable X P := Integrable.of_mem_Icc (-MX) MX hX
    (hMX.mono fun _ hω ↦ abs_le.mp hω)
  have hY1 : Integrable Y P := Integrable.of_mem_Icc (-MY) MY hY
    (hMY.mono fun _ hω ↦ abs_le.mp hω)
  have hXYm : AEMeasurable (X + Y) P := hX.add hY
  have hMXY : ∀ᵐ ω ∂P, |(X + Y) ω| ≤ MX + MY := by
    filter_upwards [hMX, hMY] with ω hx hy; exact (abs_add_le _ _).trans (add_le_add hx hy)
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have _ : IsProbabilityMeasure (P.map (X + Y)) :=
    (Measure.isProbabilityMeasure_map_iff hXYm).mpr ‹_›
  exact le_of_tendsto_of_tendsto
    (tendsto_spectralRiskMeasure_dyadicStep hσ
      (integrableOn_mul_abs_quantile_of_ae_bound hσ hXYm hMXY))
    ((tendsto_spectralRiskMeasure_dyadicStep hσ
      (integrableOn_mul_abs_quantile_of_ae_bound hσ hX hMX)).add
      (tendsto_spectralRiskMeasure_dyadicStep hσ
        (integrableOn_mul_abs_quantile_of_ae_bound hσ hY hMY)))
    (Eventually.of_forall fun n ↦ spectralRiskMeasure_dyadicStep_add_le hσ n hX1 hY1)

/-- **Bundled $L^2$-coherence of general spectral risk measures**: every `IsRiskSpectrum σ`
in `L²(0, 1)` defines a coherent risk measure on `Lp ℝ 2 P` relative to `Lp.const 2 P (1 : ℝ)`. -/
theorem isCoherentRiskMeasure_lpSpectralRiskMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ)
    (hσ2 : MemLp σ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IsCoherentRiskMeasure (Lp.const 2 P (1 : ℝ))
      (fun f : Lp ℝ 2 P ↦ spectralRiskMeasure σ (P.map f)) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · have hf := Lp.memLp f
    have hg := Lp.memLp g
    exact spectralRiskMeasure_mono_ae hσ hf.aemeasurable hg.aemeasurable
      (let _ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
       integrableOn_mul_quantile_of_memLp_two hσ2 (memLp_id_map_of_memLp hf))
      (let _ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr ‹_›
       integrableOn_mul_quantile_of_memLp_two hσ2 (memLp_id_map_of_memLp hg))
      ((Lp.coeFn_le f g).mpr hfg)
  · have hf := Lp.memLp f
    have _ : IsProbabilityMeasure (P.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
    have hae : ((f + c • Lp.const 2 P (1 : ℝ) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const 2 P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const 2 P (1 : ℝ)), Lp.coeFn_const 2 P (1 : ℝ)] with ω h1 h2 h3
      simp only [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul,
        mul_one]
    have hmap : P.map (fun ω ↦ f ω + c) = (P.map f).map (· + c) :=
      (AEMeasurable.map_map_of_aemeasurable (g := (· + c))
        (measurable_id.add_const c).aemeasurable hf.aemeasurable).symm
    rw [Measure.map_congr hae, hmap]
    exact spectralRiskMeasure_map_add_const hσ.setIntegral_eq_one
      (integrableOn_mul_quantile_of_memLp_two hσ2 (memLp_id_map_of_memLp hf)) c
  · have hf := Lp.memLp f
    have _ : IsProbabilityMeasure (P.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr ‹_›
    have hae : ((c • f : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ c * f ω := Lp.coeFn_smul c f
    have hmap : P.map (fun ω ↦ c * f ω) = (P.map f).map (c * ·) :=
      (AEMeasurable.map_map_of_aemeasurable (g := (c * ·))
        (measurable_id.const_mul c).aemeasurable hf.aemeasurable).symm
    rw [Measure.map_congr hae, hmap]
    exact spectralRiskMeasure_map_const_mul σ (P.map f) hc
  · rw [Measure.map_congr (Lp.coeFn_add f g)]
    exact spectralRiskMeasure_add_le_of_isRiskSpectrum hσ hσ2 (Lp.memLp f) (Lp.memLp g)

end SpectralCoherence

end ProbabilityTheory
