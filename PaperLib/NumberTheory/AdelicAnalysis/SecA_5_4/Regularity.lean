module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.DPrimeSequence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Support

import PaperLib.MeasureTheory.Group.FolnerSmoothing
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation

/-!
# Regularity of Haar Averaging Operators

This module establishes continuity, uniform continuity, and compact-support preservation for the
Haar averaging operators

$$A_{U_k}(f)(x) := \frac{1}{\mu(x \cdot U_k)} \int_{x \cdot U_k} f(y) \, d\mu(y)$$

(`MeasureTheory.haarAverage`) along an Edwards–Hewitt $D'$-sequence $U = \{U_k\}_{k \ge 0}$ on a
second-countable locally compact topological group $G$ equipped with a left Haar measure $\mu$.

For $1 \le p < \infty$ and $f \in L^p(G, \mu)$, left invariance of $\mu$ and strong continuity of
left translation on $L^p$ yield right-uniform continuity of $A_{U_k}(f)$ (in particular, continuity
for all $f \in L^1_{\mathrm{loc}}(G, \mu)$ by localizing to a compact neighborhood). For
$f \in L^\infty(G, \mu)$, continuity of the symmetric-difference measure
$g \mapsto \mu((g \cdot U_k) \triangle U_k)$ yields left-uniform continuity of $A_{U_k}(f)$.

## Main declarations

- `MeasureTheory.hasCompactSupport_haarAverage`: Haar averages preserve compact support.
- `MeasureTheory.uniformContinuous_haarAverage_of_memLp_entourage`,
  `MeasureTheory.uniformContinuous_haarAverage_of_integrable_entourage`,
  `MeasureTheory.uniformContinuous_haarAverage_of_memLp_top_entourage`: entourage estimates for
  Haar averages of $L^p$, $L^1$, and $L^\infty$ functions.
- `MeasureTheory.continuous_haarAverage_of_integrable`,
  `MeasureTheory.continuous_haarAverage_of_locallyIntegrable`: continuity of Haar averages for
  integrable and locally integrable functions.
- `MeasureTheory.uniformContinuous_haarAverage_of_memLp`,
  `MeasureTheory.uniformContinuous_haarAverage_of_integrable`: right-uniform continuity for $L^p$
  ($1 \le p < \infty$) and $L^1$ functions.
- `MeasureTheory.uniformContinuous_haarAverage_of_memLp_top`: left-uniform continuity for $L^\infty$
  functions.
- `MeasureTheory.uniformContinuousOn_haarAverage_of_isCompact`,
  `MeasureTheory.uniformContinuous_haarAverage_of_hasCompactSupport`,
  `MeasureTheory.uniformContinuous_haarAverage_of_compactSpace`: uniform continuity on compact sets,
  for compactly supported locally integrable functions, and on compact groups under any compatible
  uniform structure.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise Uniformity

namespace MeasureTheory

private lemma uniformContinuous_of_right_entourage {G E : Type*} [Group G] [UniformSpace G]
    [IsRightUniformGroup G] [NormedAddCommGroup E] {F : G → E}
    (hF : ∀ ε > 0, ∃ V ∈ 𝓝 (1 : G), ∀ x₁ x₂ : G, x₂ * x₁⁻¹ ∈ V → ‖F x₁ - F x₂‖ < ε) :
    UniformContinuous F := by
  rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  obtain ⟨V, hV, hVbound⟩ := hF ε hε
  rw [uniformity_eq_comap_mul_inv_nhds_one G, eventually_comap]
  filter_upwards [hV] with g hg p hEq
  rw [dist_eq_norm]
  exact hVbound p.1 p.2 (hEq.symm ▸ hg)

private lemma uniformContinuous_of_left_entourage {G E : Type*} [Group G] [UniformSpace G]
    [IsLeftUniformGroup G] [NormedAddCommGroup E] {F : G → E}
    (hF : ∀ ε > 0, ∃ V ∈ 𝓝 (1 : G), ∀ x₁ x₂ : G, x₂⁻¹ * x₁ ∈ V → ‖F x₁ - F x₂‖ < ε) :
    UniformContinuous F := by
  rw [UniformContinuous, Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  obtain ⟨V, hV, hVbound⟩ := hF ε hε
  rw [uniformity_eq_comap_inv_mul_nhds_one_swapped G, eventually_comap]
  filter_upwards [hV] with g hg p hEq
  rw [dist_eq_norm]
  exact hVbound p.1 p.2 (hEq.symm ▸ hg)

/-! ### Compact Support Preservation -/

section CompactSupport

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` has compact support, then its Haar average `haarAverage μ U k f` along a
$D'$-sequence also has compact support. -/
theorem hasCompactSupport_haarAverage {μ : Measure G} {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) {f : G → E} (hcs : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (haarAverage μ U k f) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hcs.mul (hU.isCompact_closure k).inv) fun x hx ↦ ?_
  by_contra hxnot
  apply hx
  rw [haarAverage_def, setAverage_eq]
  have hzero : ∫ y in x • U k, f y ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hy
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hxnot ?_
    exact ⟨x * u, hmem, u⁻¹, Set.mem_inv.mpr (by simpa using subset_closure hu), by simp⟩
  rw [hzero, smul_zero]

end CompactSupport

/-! ### Entourage Estimates and Continuity -/

section Entourage

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-uniform entourage estimate for the Haar average of a function in `L^p(G, μ)` with
`1 ≤ p < ∞` along a $D'$-sequence. -/
theorem uniformContinuous_haarAverage_of_memLp_entourage {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : G → E} (hf : MemLp f p μ) (k : ℕ) :
    ∀ ε > 0, ∃ V ∈ 𝓝 (1 : G), ∀ x₁ x₂ : G, x₂ * x₁⁻¹ ∈ V →
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖ < ε := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp_real_ge : (1 : ℝ) ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp hp1
  have htexp_nonneg : 0 ≤ 1 - 1 / p.toReal := by
    have hinv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_real_ge (by linarith)
    linarith
  have hUk_fin : IsFiniteMeasure (μ.restrict (U k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top k⟩
  have hUk_rpow_ne_top : μ (U k) ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg htexp_nonneg (hU.measure_ne_top k)
  let fLp : Lp E p μ := hf.toLp f
  let C : ℝ := (μ.real (U k))⁻¹ * (μ (U k) ^ (1 - 1 / p.toReal)).toReal
  have hbound : ∀ x₁ x₂ : G,
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖ ≤
        C * ‖fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp‖ := by
    intro x₁ x₂
    have hshift : ∀ x : G, MemLp (fun y ↦ f (x * y)) p μ := fun x ↦
      hf.comp_measurePreserving (measurePreserving_mul_left μ x)
    have hint₁ : IntegrableOn (fun y ↦ f (x₁ * y)) (U k) μ :=
      ((hshift x₁).restrict (U k)).integrable hp1
    have hint₂ : IntegrableOn (fun y ↦ f (x₂ * y)) (U k) μ :=
      ((hshift x₂).restrict (U k)).integrable hp1
    let d : G → E := fun y ↦ f (x₁ * y) - f (x₂ * y)
    have hd_meas : AEStronglyMeasurable d (μ.restrict (U k)) :=
      (hint₁.sub hint₂).aestronglyMeasurable
    have hdiff_eq :
        haarAverage μ U k f x₁ - haarAverage μ U k f x₂ =
          (μ.real (U k))⁻¹ • ∫ y in U k, d y ∂μ := by
      rw [haarAverage_eq_smul_integral_mul_left hU.measurableSet,
        haarAverage_eq_smul_integral_mul_left hU.measurableSet,
        ← smul_sub, ← integral_sub hint₁ hint₂]
    let g : G → E := fun z ↦ f z - f ((x₂ * x₁⁻¹) * z)
    have hg_meas : AEStronglyMeasurable g μ :=
      hf.aestronglyMeasurable.sub (hshift (x₂ * x₁⁻¹)).aestronglyMeasurable
    have hd_comp : d = g ∘ (fun y ↦ x₁ * y) := by
      ext y
      simp only [d, g, Function.comp_apply, mul_assoc, inv_mul_cancel_left]
    have hLp_ae :
        g =ᵐ[μ] (fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp : Lp E p μ) := by
      filter_upwards [Lp.coeFn_sub fLp (Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp),
        Lp.coeFn_leftTranslation (𝕜 := ℝ) (x₂ * x₁⁻¹)⁻¹ fLp,
        hf.coeFn_toLp,
        (measurePreserving_mul_left μ (x₂ * x₁⁻¹)).quasiMeasurePreserving.ae hf.coeFn_toLp]
        with z hsub htr hf1 hf2
      rw [hsub, Pi.sub_apply, htr, inv_inv]
      dsimp only [g, fLp]
      rw [hf1, hf2]
    have heLp_eq :
        eLpNorm d p μ =
          eLpNorm (fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp : Lp E p μ) p μ := by
      rw [hd_comp, eLpNorm_comp_measurePreserving hg_meas (measurePreserving_mul_left μ x₁),
        eLpNorm_congr_ae hLp_ae]
    have hnorm_le :
        ∫ y in U k, ‖d y‖ ∂μ ≤
          (μ (U k) ^ (1 - 1 / p.toReal)).toReal *
            ‖fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp‖ := by
      rw [integral_norm_eq_lintegral_eNorm hd_meas, ← eLpNorm_one_eq_lintegral_eNorm hd_meas,
        Lp.norm_def, ← ENNReal.toReal_mul, mul_comm]
      refine ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hUk_rpow_ne_top) ?_
      calc
        eLpNorm d 1 (μ.restrict (U k))
            ≤ eLpNorm d p (μ.restrict (U k)) *
                (μ.restrict (U k) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
              eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hd_meas
        _ ≤ eLpNorm d p μ * μ (U k) ^ (1 - 1 / p.toReal) := by
              rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one]
              gcongr
              exact Measure.restrict_le_self
        _ = eLpNorm (fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp : Lp E p μ) p μ *
              μ (U k) ^ (1 - 1 / p.toReal) := by rw [heLp_eq]
    calc
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖
          = (μ.real (U k))⁻¹ * ‖∫ y in U k, d y ∂μ‖ := by
            rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
      _ ≤ (μ.real (U k))⁻¹ * ∫ y in U k, ‖d y‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr measureReal_nonneg)
      _ ≤ (μ.real (U k))⁻¹ * ((μ (U k) ^ (1 - 1 / p.toReal)).toReal *
            ‖fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp‖) :=
            mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr measureReal_nonneg)
      _ = C * ‖fLp - Lp.leftTranslation μ p ℝ (x₂ * x₁⁻¹)⁻¹ fLp‖ := by
            dsimp only [C]; ring
  intro ε hε
  let φ : G → ℝ := fun g ↦ C * ‖fLp - Lp.leftTranslation μ p ℝ g⁻¹ fLp‖
  have hφ_cont : Continuous φ :=
    continuous_const.mul
      (continuous_const.sub
        ((Lp.continuous_leftTranslation_apply hp fLp).comp continuous_inv)).norm
  have hφ_one : φ 1 = 0 := by
    simp only [φ, inv_one, map_one, LinearIsometryEquiv.coe_one, id_eq, sub_self, norm_zero,
      mul_zero]
  have hV : φ ⁻¹' Iio ε ∈ 𝓝 (1 : G) :=
    hφ_cont.continuousAt.preimage_mem_nhds (by rw [hφ_one]; exact Iio_mem_nhds hε)
  exact ⟨φ ⁻¹' Iio ε, hV, fun x₁ x₂ hx ↦ (hbound x₁ x₂).trans_lt hx⟩

/-- Right-uniform entourage estimate for the Haar average of an integrable function along a
$D'$-sequence. -/
theorem uniformContinuous_haarAverage_of_integrable_entourage {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : Integrable f μ) (k : ℕ) :
    ∀ ε > 0, ∃ V ∈ 𝓝 (1 : G), ∀ x₁ x₂ : G, x₂ * x₁⁻¹ ∈ V →
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖ < ε :=
  uniformContinuous_haarAverage_of_memLp_entourage hU ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hf) k

/-- Left-uniform entourage estimate for the Haar average of an essentially bounded function
`f ∈ L^∞(G, μ)` along a $D'$-sequence. -/
theorem uniformContinuous_haarAverage_of_memLp_top_entourage {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : MemLp f ∞ μ) (k : ℕ) :
    ∀ ε > 0, ∃ V ∈ 𝓝 (1 : G), ∀ x₁ x₂ : G, x₂⁻¹ * x₁ ∈ V →
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖ < ε := by
  have hess_ne_top : eLpNormEssSup f μ ≠ ∞ := by
    have hlt := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
    exact hlt.ne
  let M : ℝ := (eLpNormEssSup f μ).toReal
  have hM_ae : ∀ᵐ y ∂μ, ‖f y‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with y hy
    have hle : ‖f y‖ₑ.toReal ≤ (eLpNormEssSup f μ).toReal := ENNReal.toReal_mono hess_ne_top hy
    simpa [M] using hle
  have hbound : ∀ x₁ x₂ : G,
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖ ≤
        (μ.real (U k))⁻¹ * M * (μ (symmDiff ((x₂⁻¹ * x₁) • U k) (U k))).toReal := by
    intro x₁ x₂
    have hint_smul : ∀ x : G, IntegrableOn f (x • U k) μ := fun x ↦ by
      have hfin : IsFiniteMeasure (μ.restrict (x • U k)) :=
        ⟨by rw [Measure.restrict_apply_univ, hU.measure_smul]; exact hU.measure_lt_top k⟩
      exact (hf.restrict (x • U k)).integrable le_top
    have hind₁ : Integrable ((x₁ • U k).indicator f) μ :=
      (integrable_indicator_iff (hU.measurableSet_smul x₁ k)).mpr (hint_smul x₁)
    have hind₂ : Integrable ((x₂ • U k).indicator f) μ :=
      (integrable_indicator_iff (hU.measurableSet_smul x₂ k)).mpr (hint_smul x₂)
    have hdiff_eq :
        haarAverage μ U k f x₁ - haarAverage μ U k f x₂ =
          (μ.real (U k))⁻¹ •
            ∫ y, ((x₁ • U k).indicator f y - (x₂ • U k).indicator f y) ∂μ := by
      rw [haarAverage_eq_smul_setIntegral, haarAverage_eq_smul_setIntegral, ← smul_sub,
        ← integral_indicator (hU.measurableSet_smul x₁ k),
        ← integral_indicator (hU.measurableSet_smul x₂ k),
        ← integral_sub hind₁ hind₂]
    let S : Set G := symmDiff (x₁ • U k) (x₂ • U k)
    have hSm : MeasurableSet S :=
      (hU.measurableSet_smul x₁ k).symmDiff (hU.measurableSet_smul x₂ k)
    have hS_ne_top : μ S ≠ ∞ :=
      measure_symmDiff_ne_top
        (by rw [hU.measure_smul]; exact hU.measure_ne_top k)
        (by rw [hU.measure_smul]; exact hU.measure_ne_top k)
    have hS_ind : Integrable (S.indicator (fun _ : G ↦ M)) μ :=
      (integrable_indicator_iff hSm).mpr (integrableOn_const hS_ne_top)
    have hpre_S : S = (fun y ↦ x₂⁻¹ * y) ⁻¹' symmDiff ((x₂⁻¹ * x₁) • U k) (U k) := by
      ext y
      simp only [S, Set.mem_symmDiff, Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem,
        smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    have hμS_eq : μ S = μ (symmDiff ((x₂⁻¹ * x₁) • U k) (U k)) := by
      rw [hpre_S, measure_preimage_mul]
    have hint_le :
        ∫ y, ‖(x₁ • U k).indicator f y - (x₂ • U k).indicator f y‖ ∂μ ≤
          M * (μ (symmDiff ((x₂⁻¹ * x₁) • U k) (U k))).toReal := by
      have hae_le : ∀ᵐ y ∂μ,
          ‖(x₁ • U k).indicator f y - (x₂ • U k).indicator f y‖ ≤
            S.indicator (fun _ : G ↦ M) y := by
        filter_upwards [hM_ae] with y hy
        by_cases h1 : y ∈ x₁ • U k <;> by_cases h2 : y ∈ x₂ • U k <;>
          simp [S, Set.mem_symmDiff, h1, h2, hy]
      calc
        ∫ y, ‖(x₁ • U k).indicator f y - (x₂ • U k).indicator f y‖ ∂μ
            ≤ ∫ y, S.indicator (fun _ : G ↦ M) y ∂μ :=
              integral_mono_ae (hind₁.sub hind₂).norm hS_ind hae_le
        _ = ∫ _ in S, M ∂μ := integral_indicator hSm
        _ = M * (μ S).toReal := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ = M * (μ (symmDiff ((x₂⁻¹ * x₁) • U k) (U k))).toReal := by rw [hμS_eq]
    calc
      ‖haarAverage μ U k f x₁ - haarAverage μ U k f x₂‖
          = (μ.real (U k))⁻¹ *
              ‖∫ y, ((x₁ • U k).indicator f y - (x₂ • U k).indicator f y) ∂μ‖ := by
            rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
      _ ≤ (μ.real (U k))⁻¹ *
            ∫ y, ‖(x₁ • U k).indicator f y - (x₂ • U k).indicator f y‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr measureReal_nonneg)
      _ ≤ (μ.real (U k))⁻¹ * (M * (μ (symmDiff ((x₂⁻¹ * x₁) • U k) (U k))).toReal) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr measureReal_nonneg)
      _ = (μ.real (U k))⁻¹ * M * (μ (symmDiff ((x₂⁻¹ * x₁) • U k) (U k))).toReal := by ring
  intro ε hε
  let ψ : G → ℝ := fun g ↦ (μ.real (U k))⁻¹ * M * (μ (symmDiff (g • U k) (U k))).toReal
  have hψ_cont : Continuous ψ :=
    continuous_const.mul
      (PaperLib.MeasureTheory.continuous_measure_symmDiff_left
        (hU.measurableSet k) (hU.measure_ne_top k))
  have hψ_one : ψ 1 = 0 := by
    simp [ψ]
  have hV : ψ ⁻¹' Iio ε ∈ 𝓝 (1 : G) :=
    hψ_cont.continuousAt.preimage_mem_nhds (by rw [hψ_one]; exact Iio_mem_nhds hε)
  exact ⟨ψ ⁻¹' Iio ε, hV, fun x₁ x₂ hx ↦ (hbound x₁ x₂).trans_lt hx⟩

/-- The Haar average of an integrable function along a $D'$-sequence is continuous. -/
theorem continuous_haarAverage_of_integrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : Integrable f μ) (k : ℕ) :
    Continuous (haarAverage μ U k f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV, hVbound⟩ := uniformContinuous_haarAverage_of_integrable_entourage hU hf k ε hε
  have hpre : (fun x : G ↦ x * x₀⁻¹) ⁻¹' V ∈ 𝓝 x₀ :=
    (continuous_mul_const x₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hV)
  filter_upwards [hpre] with x hx
  rw [dist_comm, dist_eq_norm]
  exact hVbound x₀ x hx

/-- The Haar average of a locally integrable function along a $D'$-sequence is continuous. -/
theorem continuous_haarAverage_of_locallyIntegrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) (k : ℕ) :
    Continuous (haarAverage μ U k f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds (1 : G)
  let K : Set G := closure ((x₀ • W) * closure (U k))
  have hKc : IsCompact K := ((hWc.smul x₀).mul (hU.isCompact_closure k)).closure
  have hKm : MeasurableSet K := isClosed_closure.measurableSet
  let g : G → E := K.indicator f
  have hg : Integrable g μ := (integrable_indicator_iff hKm).mpr (hf.integrableOn_isCompact hKc)
  have hW_nhds : x₀ • W ∈ 𝓝 x₀ := by
    have hpre : x₀ • W = (fun y : G ↦ x₀⁻¹ * y) ⁻¹' W := by
      ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre]
    exact (continuous_const_mul x₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
  have hEq : haarAverage μ U k g =ᶠ[𝓝 x₀] haarAverage μ U k f := by
    filter_upwards [hW_nhds] with x hx
    rw [haarAverage_eq_smul_setIntegral, haarAverage_eq_smul_setIntegral]
    congr 1
    refine setIntegral_congr_fun (hU.measurableSet_smul x k) fun y hy ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hy
    have hmem : x * u ∈ K :=
      subset_closure ⟨x, hx, u, subset_closure hu, rfl⟩
    exact Set.indicator_of_mem hmem f
  exact (continuous_haarAverage_of_integrable hU hg k).continuousAt.congr hEq

end Entourage

/-! ### Uniform Continuity Under Right, Left, and Compatible Uniformities -/

section RightUniform

variable {G E : Type*} [Group G] [UniformSpace G] [IsRightUniformGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Haar average of a function in `L^p(G, μ)` with `1 ≤ p < ∞` along a $D'$-sequence is
right-uniformly continuous. -/
theorem uniformContinuous_haarAverage_of_memLp {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : G → E} (hf : MemLp f p μ) (k : ℕ) :
    UniformContinuous (haarAverage μ U k f) :=
  uniformContinuous_of_right_entourage
    (uniformContinuous_haarAverage_of_memLp_entourage hU hp hf k)

/-- The Haar average of an integrable function along a $D'$-sequence is right-uniformly
continuous. -/
theorem uniformContinuous_haarAverage_of_integrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : Integrable f μ) (k : ℕ) :
    UniformContinuous (haarAverage μ U k f) :=
  uniformContinuous_of_right_entourage
    (uniformContinuous_haarAverage_of_integrable_entourage hU hf k)

end RightUniform

section LeftUniform

variable {G E : Type*} [Group G] [UniformSpace G] [IsLeftUniformGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Haar average of an essentially bounded function `f ∈ L^∞(G, μ)` along a $D'$-sequence is
left-uniformly continuous. -/
theorem uniformContinuous_haarAverage_of_memLp_top {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : MemLp f ∞ μ) (k : ℕ) :
    UniformContinuous (haarAverage μ U k f) :=
  uniformContinuous_of_left_entourage
    (uniformContinuous_haarAverage_of_memLp_top_entourage hU hf k)

end LeftUniform

section CompatibleUniform

variable {G E : Type*} [Group G] [UniformSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Haar average of a locally integrable function along a $D'$-sequence is uniformly
continuous on every compact subset under any compatible uniform structure on `G`. -/
theorem uniformContinuousOn_haarAverage_of_isCompact {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ)
    {K : Set G} (hK : IsCompact K) (k : ℕ) :
    UniformContinuousOn (haarAverage μ U k f) K :=
  hK.uniformContinuousOn_of_continuous
    (continuous_haarAverage_of_locallyIntegrable hU hf k).continuousOn

/-- The Haar average of a compactly supported locally integrable function along a $D'$-sequence is
uniformly continuous under any compatible uniform structure on `G`. -/
theorem uniformContinuous_haarAverage_of_hasCompactSupport {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ)
    (hcs : HasCompactSupport f) (k : ℕ) :
    UniformContinuous (haarAverage μ U k f) :=
  (hasCompactSupport_haarAverage hU hcs k).uniformContinuous_of_continuous
    (continuous_haarAverage_of_locallyIntegrable hU hf k)

end CompatibleUniform

section CompactUniform

variable {G E : Type*} [Group G] [UniformSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a compact group, the Haar average of a locally integrable function along a $D'$-sequence is
uniformly continuous under any compatible uniform structure on `G`. -/
theorem uniformContinuous_haarAverage_of_compactSpace {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) (k : ℕ) :
    UniformContinuous (haarAverage μ U k f) :=
  CompactSpace.uniformContinuous_of_continuous
    (continuous_haarAverage_of_locallyIntegrable hU hf k)

end CompactUniform

end MeasureTheory
