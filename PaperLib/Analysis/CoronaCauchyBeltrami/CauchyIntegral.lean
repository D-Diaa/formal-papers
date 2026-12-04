module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyProof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated Cauchy Singular Integrals and the Calderón–David $L^p$ Boundedness Theorem

This module builds on `PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic` to develop
the $\varepsilon$-truncated Cauchy singular integral $T_{\Gamma, \varepsilon} f$, uniform
$L^p(\sigma_\Gamma)$ boundedness of truncated Cauchy integrals, fixed-scale $L^p$ bounds, endpoint
sharpness counterexamples, and the Calderón–Coifman–McIntosh–Meyer–David $L^p$ boundedness
theorem with its standard corollaries.

All foundational definitions, empty/singleton witnesses, fixed-scale $L^p$ estimates
(`eLpNorm_truncatedCauchyIntegral_le_of_finiteMeasure`,
`eLpNorm_truncatedCauchyIntegral_ofReal_Icc_le`), endpoint sharpness counterexamples
(`not_isTruncatedCauchyLpBounded_ofReal_Icc_zero`,
`not_isTruncatedCauchyLpBounded_ofReal_Icc_one`,
`not_isTruncatedCauchyLpBounded_ofReal_Icc_top`), and the uniform scale-independent $L^p$ bound
($1 < p < \infty$) `Complex.david_cauchyIntegral_Lp_bounded` together with its specializations to
$L^2$, real intervals, Lipschitz graphs (Coifman–McIntosh–Meyer), and chord-arc curves are proved
unconditionally under standard Lean axioms.

## Main declarations

- `Complex.truncatedCauchyIntegral`, `Complex.IsTruncatedCauchyLpBounded`,
  `Complex.isTruncatedCauchyLpBounded_empty`, `Complex.isTruncatedCauchyLpBounded_singleton`,
  `Complex.eLpNorm_truncatedCauchyIntegral_le_of_finiteMeasure`,
  `Complex.eLpNorm_truncatedCauchyIntegral_ofReal_Icc_le`,
  `Complex.not_isTruncatedCauchyLpBounded_ofReal_Icc_zero`,
  `Complex.not_isTruncatedCauchyLpBounded_ofReal_Icc_top`,
  `Complex.not_isTruncatedCauchyLpBounded_ofReal_Icc_one`: the $\varepsilon$-truncated Cauchy
  singular integral $T_{\Gamma, \varepsilon} f$, fixed-scale $L^p$ base bounds, and sharp $p = 1$
  and $p = \infty$ endpoint counterexamples on $[0, 1]$.
- `Complex.david_cauchyIntegral_Lp_bounded`, `Complex.david_cauchyIntegral_L2_bounded`,
  `Complex.isTruncatedCauchyLpBounded_ofReal_Icc`,
  `Complex.isTruncatedCauchyLpBounded_ofReal_Icc_of_lt`,
  `Complex.david_cauchyIntegral_Lp_bounded_lipschitzGraph`,
  `Complex.david_cauchyIntegral_Lp_bounded_chordArc`: the Calderón–Coifman–McIntosh–Meyer–David
  $L^p$ Cauchy singular integral theorem on connected Ahlfors–David $1$-regular planar sets
  (regular curves) and its corollaries on $L^2$, intervals, Lipschitz graphs, and chord-arc curves.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### Truncated Cauchy singular integral and Calderón–David theorem -/

/-- Truncated Cauchy singular integral
$T_{\Gamma, \varepsilon} f(\zeta) = \int_{\Gamma \setminus \overline{B}(\zeta, \varepsilon)}
\frac{f(\eta)}{\eta - \zeta} \, d\mathcal{H}^1(\eta)$ at scale $\varepsilon \in \mathbb{R}$. -/
noncomputable def truncatedCauchyIntegral (Γ : Set ℂ) (ε : ℝ) (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂curveArcLengthMeasure Γ

/-- Pointwise evaluation formula for `Complex.truncatedCauchyIntegral`. -/
@[simp, grind =]
theorem truncatedCauchyIntegral_apply (Γ : Set ℂ) (ε : ℝ) (f : ℂ → ℂ) (ζ : ℂ) :
    truncatedCauchyIntegral Γ ε f ζ =
      ∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂curveArcLengthMeasure Γ := rfl

/-- Explicit function-level formula for `Complex.truncatedCauchyIntegral`. -/
theorem truncatedCauchyIntegral_def (Γ : Set ℂ) (ε : ℝ) (f : ℂ → ℂ) :
    truncatedCauchyIntegral Γ ε f =
      fun ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂curveArcLengthMeasure Γ := rfl

/-- The truncated Cauchy singular integral of the zero density vanishes identically. -/
theorem truncatedCauchyIntegral_zero (Γ : Set ℂ) (ε : ℝ) (ζ : ℂ) :
    truncatedCauchyIntegral Γ ε 0 ζ = 0 := by
  simp

/-- Uniform $L^p(\sigma_\Gamma)$ boundedness of the truncated Cauchy singular integral family
$\{T_{\Gamma, \varepsilon}\}_{\varepsilon > 0}$ with operator bound $B \in \mathbb{R}_{\ge 0}$:
for every $f \in L^p(\sigma_\Gamma)$ and every $\varepsilon > 0$,
$T_{\Gamma, \varepsilon} f \in L^p(\sigma_\Gamma)$ and
$\|T_{\Gamma, \varepsilon} f\|_{L^p(\sigma_\Gamma)} \le B \|f\|_{L^p(\sigma_\Gamma)}$. -/
def IsTruncatedCauchyLpBounded (Γ : Set ℂ) (p : ℝ≥0∞) (B : ℝ≥0) : Prop :=
  ∀ f : ℂ → ℂ, MemLp f p (curveArcLengthMeasure Γ) →
    ∀ ε : ℝ, 0 < ε →
      MemLp (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ∧
        eLpNorm (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ≤
          (B : ℝ≥0∞) * eLpNorm f p (curveArcLengthMeasure Γ)

/-- Explicit propositional formula for `Complex.IsTruncatedCauchyLpBounded`. -/
theorem isTruncatedCauchyLpBounded_def (Γ : Set ℂ) (p : ℝ≥0∞) (B : ℝ≥0) :
    IsTruncatedCauchyLpBounded Γ p B =
      (∀ f : ℂ → ℂ, MemLp f p (curveArcLengthMeasure Γ) →
        ∀ ε : ℝ, 0 < ε →
          MemLp (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ∧
            eLpNorm (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ≤
              (B : ℝ≥0∞) * eLpNorm f p (curveArcLengthMeasure Γ)) := rfl

/-- Definitional characterization of `Complex.IsTruncatedCauchyLpBounded`. -/
@[simp, grind =]
theorem isTruncatedCauchyLpBounded_iff {Γ : Set ℂ} {p : ℝ≥0∞} {B : ℝ≥0} :
    IsTruncatedCauchyLpBounded Γ p B ↔
      ∀ f : ℂ → ℂ, MemLp f p (curveArcLengthMeasure Γ) →
        ∀ ε : ℝ, 0 < ε →
          MemLp (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ∧
            eLpNorm (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ≤
              (B : ℝ≥0∞) * eLpNorm f p (curveArcLengthMeasure Γ) := Iff.rfl

private lemma isTruncatedCauchyLpBounded_of_curveArcLengthMeasure_eq_zero {Γ : Set ℂ}
    (hμ : curveArcLengthMeasure Γ = 0) (p : ℝ≥0∞) :
    IsTruncatedCauchyLpBounded Γ p 0 := by
  intro f _ ε _
  have hzero : truncatedCauchyIntegral Γ ε f = 0 := by ext ζ; simp [hμ]
  rw [hμ, hzero]
  exact ⟨MemLp.zero, by simp⟩

/-- Positive non-vacuity witness: on the empty set $\varnothing$, the truncated Cauchy integral is
uniformly $L^p$-bounded with constant $0$. -/
theorem isTruncatedCauchyLpBounded_empty (p : ℝ≥0∞) :
    IsTruncatedCauchyLpBounded ∅ p 0 :=
  isTruncatedCauchyLpBounded_of_curveArcLengthMeasure_eq_zero curveArcLengthMeasure_empty p

/-- Positive non-vacuity witness on a nonempty set: on a singleton $\{z_0\} \subseteq \mathbb{C}$,
the truncated Cauchy integral is uniformly $L^p$-bounded with constant $0$. -/
theorem isTruncatedCauchyLpBounded_singleton (z₀ : ℂ) (p : ℝ≥0∞) :
    IsTruncatedCauchyLpBounded ({z₀} : Set ℂ) p 0 :=
  isTruncatedCauchyLpBounded_of_curveArcLengthMeasure_eq_zero
    (curveArcLengthMeasure_singleton z₀) p

private lemma stronglyMeasurable_truncatedCauchyIntegral_of_finiteMeasure {Γ : Set ℂ}
    (hΓ : curveArcLengthMeasure Γ Set.univ < ⊤) (ε : ℝ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (curveArcLengthMeasure Γ)) :
    StronglyMeasurable (truncatedCauchyIntegral Γ ε f) := by
  let μ := curveArcLengthMeasure Γ
  have : IsFiniteMeasure μ := ⟨hΓ⟩
  let g : ℂ → ℂ := hf.mk f
  have hg_meas : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  let S : Set (ℂ × ℂ) := {p : ℂ × ℂ | ε < dist p.2 p.1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_snd.dist continuous_fst)).measurableSet
  let K : ℂ × ℂ → ℂ := S.indicator (fun p ↦ g p.2 / (p.2 - p.1))
  have hK_meas : StronglyMeasurable K := by
    have hdiv : StronglyMeasurable (fun p : ℂ × ℂ ↦ g p.2 / (p.2 - p.1)) :=
      (hg_meas.comp_measurable measurable_snd).div
        (measurable_snd.sub measurable_fst).stronglyMeasurable
    exact hdiv.indicator hS_meas
  have hsm : StronglyMeasurable (fun ζ : ℂ ↦ ∫ η, K (ζ, η) ∂μ) := hK_meas.integral_prod_right'
  have heq : truncatedCauchyIntegral Γ ε f = fun ζ : ℂ ↦ ∫ η, K (ζ, η) ∂μ := by
    ext ζ
    rw [truncatedCauchyIntegral_apply]
    have hcongr :
        (∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂μ) =
          ∫ η in (Metric.closedBall ζ ε)ᶜ, g η / (η - ζ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfg] with η hη
      rw [hη]
    rw [hcongr, ← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
    congr 1
    ext η
    by_cases hη : η ∈ (Metric.closedBall ζ ε)ᶜ
    · have hmem : (ζ, η) ∈ S := by simpa [S, Metric.mem_closedBall] using hη
      simp [K, hη, hmem]
    · have hmem : (ζ, η) ∉ S := by simpa [S, Metric.mem_closedBall] using hη
      simp [K, hη, hmem]
  rwa [heq]

/-- Fixed-scale $L^p$ base estimate on finite-length sets: for any $\Gamma \subseteq \mathbb{C}$
with $\sigma_\Gamma(\mathbb{C}) < \infty$, any scale $\varepsilon > 0$, any exponent $p \ge 1$,
and any $f \in L^p(\sigma_\Gamma)$, the $\varepsilon$-truncated Cauchy integral satisfies
$\|T_{\Gamma, \varepsilon} f\|_{L^p(\sigma_\Gamma)} \le \varepsilon^{-1} \sigma_\Gamma(\mathbb{C})
\|f\|_{L^p(\sigma_\Gamma)}$. -/
theorem eLpNorm_truncatedCauchyIntegral_le_of_finiteMeasure {Γ : Set ℂ}
    (hΓ : curveArcLengthMeasure Γ Set.univ < ⊤) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : MemLp f p (curveArcLengthMeasure Γ)) :
    eLpNorm (truncatedCauchyIntegral Γ ε f) p (curveArcLengthMeasure Γ) ≤
      ENNReal.ofReal ε⁻¹ * curveArcLengthMeasure Γ Set.univ *
        eLpNorm f p (curveArcLengthMeasure Γ) := by
  let μ := curveArcLengthMeasure Γ
  have : IsFiniteMeasure μ := ⟨hΓ⟩
  have hsm : AEStronglyMeasurable (truncatedCauchyIntegral Γ ε f) μ :=
    (stronglyMeasurable_truncatedCauchyIntegral_of_finiteMeasure hΓ ε
      hf.aestronglyMeasurable).aestronglyMeasurable
  have hf1 : Integrable f μ := (memLp_one_iff_integrable).mp (hf.mono_exponent hp)
  let C : ℝ := ε⁻¹ * ∫ η, ‖f η‖ ∂μ
  have hpt : ∀ ζ : ℂ, ‖truncatedCauchyIntegral Γ ε f ζ‖ ≤ C := by
    intro ζ
    have hball_meas : MeasurableSet (Metric.closedBall ζ ε)ᶜ :=
      isClosed_closedBall.isOpen_compl.measurableSet
    have hae : ∀ᵐ η ∂μ.restrict (Metric.closedBall ζ ε)ᶜ, ‖f η / (η - ζ)‖ ≤ ε⁻¹ * ‖f η‖ := by
      filter_upwards [ae_restrict_mem hball_meas] with η hη
      rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hη
      rw [norm_div, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hη.le) (norm_nonneg _)
    have hint_dom : IntegrableOn (fun η ↦ ε⁻¹ * ‖f η‖) (Metric.closedBall ζ ε)ᶜ μ :=
      (hf1.norm.const_mul ε⁻¹).integrableOn
    calc ‖truncatedCauchyIntegral Γ ε f ζ‖
        ≤ ∫ η in (Metric.closedBall ζ ε)ᶜ, ‖f η / (η - ζ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ η in (Metric.closedBall ζ ε)ᶜ, ε⁻¹ * ‖f η‖ ∂μ := by
          by_cases hint : IntegrableOn (fun η ↦ ‖f η / (η - ζ)‖) (Metric.closedBall ζ ε)ᶜ μ
          · exact integral_mono_ae hint hint_dom hae
          · rw [integral_undef hint]
            exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _)
      _ ≤ ∫ η, ε⁻¹ * ‖f η‖ ∂μ :=
          setIntegral_le_integral (hf1.norm.const_mul ε⁻¹)
            (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _))
      _ = C := integral_const_mul ε⁻¹ _
  have hC_eq : ENNReal.ofReal C = ENNReal.ofReal ε⁻¹ * eLpNorm f 1 μ := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
      ofReal_integral_norm_eq_lintegral_eNorm hf1,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have hbound : eLpNorm (truncatedCauchyIntegral Γ ε f) p μ ≤
      μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal C :=
    eLpNorm_le_of_ae_bound hsm (Filter.Eventually.of_forall hpt)
  have hholder : eLpNorm f 1 μ ≤ eLpNorm f p μ * μ Set.univ ^ (1 - 1 / p.toReal) := by
    simpa only [ENNReal.toReal_one, div_one] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable
  by_cases hμ0 : μ Set.univ = 0
  · have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [μ, hμ_zero]
  have hpow : μ Set.univ ^ p.toReal⁻¹ * μ Set.univ ^ (1 - 1 / p.toReal) = μ Set.univ := by
    rw [← ENNReal.rpow_add _ _ hμ0 hΓ.ne]
    have hexp : p.toReal⁻¹ + (1 - 1 / p.toReal) = 1 := by rw [one_div]; ring
    rw [hexp, ENNReal.rpow_one]
  calc eLpNorm (truncatedCauchyIntegral Γ ε f) p μ
      ≤ μ Set.univ ^ p.toReal⁻¹ * (ENNReal.ofReal ε⁻¹ * eLpNorm f 1 μ) := by
        rwa [← hC_eq]
    _ ≤ μ Set.univ ^ p.toReal⁻¹ *
          (ENNReal.ofReal ε⁻¹ * (eLpNorm f p μ * μ Set.univ ^ (1 - 1 / p.toReal))) := by
        gcongr
    _ = ENNReal.ofReal ε⁻¹ * (μ Set.univ ^ p.toReal⁻¹ * μ Set.univ ^ (1 - 1 / p.toReal)) *
          eLpNorm f p μ := by ring
    _ = ENNReal.ofReal ε⁻¹ * μ Set.univ * eLpNorm f p μ := by rw [hpow]

/-- Fixed-scale $L^p$ base estimate on the unit segment $[0, 1] \subseteq \mathbb{C}$: for any
scale $\varepsilon > 0$, any exponent $p \ge 1$, and any $f \in L^p(\sigma_{[0, 1]})$,
$\|T_{[0, 1], \varepsilon} f\|_{L^p(\sigma_{[0, 1]})} \le \varepsilon^{-1}
\|f\|_{L^p(\sigma_{[0, 1]})}$. -/
theorem eLpNorm_truncatedCauchyIntegral_ofReal_Icc_le {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp f p (curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1))) :
    eLpNorm (truncatedCauchyIntegral (Complex.ofReal '' Set.Icc (0 : ℝ) 1) ε f) p
        (curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal ε⁻¹ *
        eLpNorm f p (curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) := by
  have huniv : curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1) Set.univ = 1 := by
    rw [curveArcLengthMeasure_ofReal_Icc]
    norm_num
  have hfin : curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1) Set.univ < ⊤ := by
    rw [huniv]
    exact ENNReal.one_lt_top
  simpa only [huniv, mul_one] using
    eLpNorm_truncatedCauchyIntegral_le_of_finiteMeasure hfin hε hp hf

private lemma truncatedCauchyIntegral_ofReal_Icc_const_one {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x)
    (hxε : x ≤ ε) (hx1 : x + ε ≤ 1) :
    truncatedCauchyIntegral (Complex.ofReal '' Set.Icc (0 : ℝ) 1) ε (fun _ ↦ (1 : ℂ)) (x : ℂ) =
      Complex.ofReal (Real.log ((1 - x) / ε)) := by
  have hmap : Measure.map Complex.ofReal (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1) :=
    curveArcLengthMeasure_ofReal_image isClosed_Icc.measurableSet
  have hpre : Complex.ofReal ⁻¹' (Metric.closedBall (x : ℂ) ε)ᶜ ∩ Set.Icc (0 : ℝ) 1 =
      Set.Ioc (x + ε) 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall,
      Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, not_le,
      Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨hyx, hy0, hy1⟩ ↦
        ⟨by rcases lt_abs.mp hyx with h1 | h2 <;> linarith, hy1⟩,
      fun ⟨hyx, hy1⟩ ↦ ⟨lt_of_lt_of_le (by linarith) (le_abs_self _), by linarith, hy1⟩⟩
  rw [truncatedCauchyIntegral_apply, ← hmap, Measure.restrict_map
    Complex.continuous_ofReal.measurable isClosed_closedBall.isOpen_compl.measurableSet,
    Measure.restrict_restrict
      (Complex.continuous_ofReal.measurable isClosed_closedBall.isOpen_compl.measurableSet),
    hpre]
  have hint_re : IntegrableOn (fun y : ℝ ↦ (y - x)⁻¹) (Set.Ioc (x + ε) 1) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_id.sub measurable_const).inv.aestronglyMeasurable) ε⁻¹ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hy.1]))]
    exact inv_anti₀ hε (by linarith [hy.1])
  have hmeas_div : AEStronglyMeasurable (fun ζ : ℂ ↦ (1 : ℂ) / (ζ - (x : ℂ)))
      (Measure.map Complex.ofReal (volume.restrict (Set.Ioc (x + ε) 1))) :=
    (measurable_const.div (measurable_id.sub measurable_const)).aestronglyMeasurable
  rw [integral_map Complex.continuous_ofReal.aemeasurable hmeas_div]
  have heq_int : (∫ y in Set.Ioc (x + ε) 1, (1 : ℂ) / ((y : ℂ) - (x : ℂ))) =
      Complex.ofReal (∫ y in Set.Ioc (x + ε) 1, (y - x)⁻¹) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_re
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    simp [← Complex.ofReal_sub, one_div]
  rw [heq_int]
  congr 1
  rw [← intervalIntegral.integral_of_le hx1,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) x, add_sub_cancel_left]
  exact integral_inv_of_pos hε (by linarith)

private lemma isFiniteMeasure_curveArcLengthMeasure_ofReal_Icc :
    IsFiniteMeasure (curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [curveArcLengthMeasure_ofReal_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma curveArcLengthMeasure_ofReal_Icc_subinterval {c : ℝ} (hc1 : c ≤ 1) :
    curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1)
      (Complex.ofReal '' Set.Icc (0 : ℝ) c) = ENNReal.ofReal c := by
  rw [← curveArcLengthMeasure_ofReal_image isClosed_Icc.measurableSet,
    Measure.map_apply Complex.continuous_ofReal.measurable
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.measurableSet,
    Set.preimage_image_eq _ Complex.ofReal_injective,
    Measure.restrict_apply isClosed_Icc.measurableSet,
    Set.Icc_inter_Icc, max_self, min_eq_left hc1, Real.volume_Icc, sub_zero]

/-- Negative non-tautology witness: on the unit segment $[0, 1] \subseteq \mathbb{C}$, the
truncated Cauchy integral is not uniformly $L^p$-bounded with constant $0$ for any $p \ne 0$. -/
theorem not_isTruncatedCauchyLpBounded_ofReal_Icc_zero {p : ℝ≥0∞} (hp : p ≠ 0) :
    ¬ IsTruncatedCauchyLpBounded (Complex.ofReal '' Set.Icc (0 : ℝ) 1) p 0 := by
  intro h
  have := isFiniteMeasure_curveArcLengthMeasure_ofReal_Icc
  obtain ⟨_, hle⟩ := h (fun _ ↦ 1) (memLp_const 1) (1 / 4) (by norm_num)
  rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff hp] at hle
  have hpos_img : 0 < curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1)
      (Complex.ofReal '' Set.Icc (0 : ℝ) (1 / 4)) := by
    rw [curveArcLengthMeasure_ofReal_Icc_subinterval (by norm_num)]
    norm_num
  have hex : ∃ x ∈ Set.Icc (0 : ℝ) (1 / 4),
      truncatedCauchyIntegral (Complex.ofReal '' Set.Icc (0 : ℝ) 1) (1 / 4)
        (fun _ ↦ 1) (x : ℂ) = 0 := by
    by_contra! hall
    refine hpos_img.ne' (measure_mono_null ?_ (ae_iff.mp hle))
    rintro _ ⟨x, hx, rfl⟩
    exact hall x hx
  rcases hex with ⟨x, hx, hx0⟩
  rw [truncatedCauchyIntegral_ofReal_Icc_const_one (by norm_num) hx.1 hx.2 (by linarith [hx.2]),
    Complex.ofReal_eq_zero] at hx0
  have hgt : 1 < (1 - x) / (1 / 4 : ℝ) := by linarith [hx.2]
  exact (Real.log_pos hgt).ne' hx0

/-- Sharpness counterexample at the $p = \infty$ endpoint: on the unit segment
$[0, 1] \subseteq \mathbb{C}$, the truncated Cauchy singular integral family is not uniformly
bounded on $L^\infty(\sigma_{[0, 1]})$ for any constant $B \in \mathbb{R}_{\ge 0}$. -/
theorem not_isTruncatedCauchyLpBounded_ofReal_Icc_top (B : ℝ≥0) :
    ¬ IsTruncatedCauchyLpBounded (Complex.ofReal '' Set.Icc (0 : ℝ) 1) ⊤ B := by
  intro h
  let Γ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have := isFiniteMeasure_curveArcLengthMeasure_ofReal_Icc
  let ε : ℝ := min (1 / 8) (Real.exp (-(B : ℝ) - 2) / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos (Real.exp_pos _))
  have hε_le_18 : ε ≤ 1 / 8 := min_le_left _ _
  have hε_le_exp : ε ≤ Real.exp (-(B : ℝ) - 2) / 2 := min_le_right _ _
  obtain ⟨hT_mem, hle⟩ := h (fun _ ↦ 1) (memLp_const 1) ε hε_pos
  have h1_le : eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) ⊤ (curveArcLengthMeasure Γ) ≤ 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hess : eLpNormEssSup (truncatedCauchyIntegral Γ ε (fun _ ↦ 1)) (curveArcLengthMeasure Γ) ≤
      (B : ℝ≥0∞) := by
    rw [← eLpNorm_exponent_top hT_mem.aestronglyMeasurable]
    calc eLpNorm (truncatedCauchyIntegral Γ ε (fun _ ↦ 1)) ⊤ (curveArcLengthMeasure Γ)
        ≤ (B : ℝ≥0∞) * eLpNorm (fun _ : ℂ ↦ (1 : ℂ)) ⊤ (curveArcLengthMeasure Γ) := hle
      _ ≤ (B : ℝ≥0∞) * 1 := by gcongr
      _ = (B : ℝ≥0∞) := mul_one _
  have hae : ∀ᵐ ζ ∂curveArcLengthMeasure Γ,
      ‖truncatedCauchyIntegral Γ ε (fun _ ↦ 1) ζ‖ₑ ≤ (B : ℝ≥0∞) :=
    ae_le_eLpNormEssSup.mono fun _ hζ ↦ hζ.trans hess
  have hpos_img : 0 < curveArcLengthMeasure Γ (Complex.ofReal '' Set.Icc (0 : ℝ) (ε / 2)) := by
    rw [curveArcLengthMeasure_ofReal_Icc_subinterval (by linarith)]
    exact ENNReal.ofReal_pos.mpr (half_pos hε_pos)
  have hex : ∃ x ∈ Set.Icc (0 : ℝ) (ε / 2),
      ‖truncatedCauchyIntegral Γ ε (fun _ ↦ 1) (x : ℂ)‖ₑ ≤ (B : ℝ≥0∞) := by
    by_contra! hall
    refine hpos_img.ne' (measure_mono_null ?_ (ae_iff.mp hae))
    rintro _ ⟨x, hx, rfl⟩
    exact not_le_of_gt (hall x hx)
  rcases hex with ⟨x, hx, hxB⟩
  rw [truncatedCauchyIntegral_ofReal_Icc_const_one hε_pos hx.1 (by linarith [hx.2])
    (by linarith [hx.2])] at hxB
  have hratio : Real.exp ((B : ℝ) + 2) ≤ (1 - x) / ε := by
    have h2ε : 2 * ε ≤ Real.exp (-(B : ℝ) - 2) := by linarith
    have hexp_inv : Real.exp ((B : ℝ) + 2) = (Real.exp (-(B : ℝ) - 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have h1 : Real.exp ((B : ℝ) + 2) ≤ (2 * ε)⁻¹ := by
      rw [hexp_inv]
      exact inv_anti₀ (by positivity) h2ε
    have h2 : (2 * ε)⁻¹ ≤ (1 - x) / ε := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hε_pos]
      nlinarith [hx.2, hε_le_18]
    exact h1.trans h2
  have hlog : (B : ℝ) + 2 ≤ Real.log ((1 - x) / ε) := by
    have := Real.log_le_log (Real.exp_pos _) hratio
    rwa [Real.log_exp] at this
  have hnorm_le : ‖(Real.log ((1 - x) / ε) : ℂ)‖ ≤ (B : ℝ) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hxB
    exact (ENNReal.ofReal_le_ofReal_iff B.coe_nonneg).mp hxB
  have hnorm_eq : ‖(Real.log ((1 - x) / ε) : ℂ)‖ = Real.log ((1 - x) / ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [B.coe_nonneg])]
  linarith

/-- Sharpness counterexample at the $p = 1$ endpoint: on the unit segment
$[0, 1] \subseteq \mathbb{C}$, the truncated Cauchy singular integral family is not uniformly
bounded on $L^1(\sigma_{[0, 1]})$ for any constant $B \in \mathbb{R}_{\ge 0}$. -/
theorem not_isTruncatedCauchyLpBounded_ofReal_Icc_one (B : ℝ≥0) :
    ¬ IsTruncatedCauchyLpBounded (Complex.ofReal '' Set.Icc (0 : ℝ) 1) 1 B := by
  intro h
  let Γ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hmap : Measure.map Complex.ofReal (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      curveArcLengthMeasure Γ := curveArcLengthMeasure_ofReal_image isClosed_Icc.measurableSet
  have := isFiniteMeasure_curveArcLengthMeasure_ofReal_Icc
  let δ : ℝ := min (1 / 8) (Real.exp (-(B : ℝ) - 2) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (Real.exp_pos _))
  have hδ_le_18 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_exp : δ ≤ Real.exp (-(B : ℝ) - 2) / 2 := min_le_right _ _
  let S : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) δ
  have hS_meas : MeasurableSet S :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.measurableSet
  let f : ℂ → ℂ := S.indicator (fun _ ↦ (1 : ℂ))
  have hf_mem : MemLp f 1 (curveArcLengthMeasure Γ) :=
    (memLp_const (1 : ℂ)).indicator hS_meas.nullMeasurableSet
  have hS_vol : curveArcLengthMeasure Γ S = ENNReal.ofReal δ :=
    curveArcLengthMeasure_ofReal_Icc_subinterval (by linarith)
  have hf_norm : eLpNorm f 1 (curveArcLengthMeasure Γ) = ENNReal.ofReal δ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_mem.aestronglyMeasurable]
    have hfn : (fun z : ℂ ↦ ‖f z‖ₑ) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext z
      by_cases hz : z ∈ S <;> simp [f, hz]
    rw [hfn, lintegral_indicator hS_meas, setLIntegral_const, one_mul, hS_vol]
  obtain ⟨hT_mem, hle⟩ := h f hf_mem δ hδ_pos
  rw [hf_norm] at hle
  have hpt : ∀ x ∈ Set.Ioc (2 * δ) 1,
      ENNReal.ofReal (δ / x) ≤ ‖truncatedCauchyIntegral Γ δ f (x : ℂ)‖ₑ := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hsub : Set.Icc (0 : ℝ) δ ⊆
        Complex.ofReal ⁻¹' (Metric.closedBall (x : ℂ) δ)ᶜ ∩ Set.Icc (0 : ℝ) 1 := by
      intro y hy
      refine ⟨?_, hy.1, by linarith [hy.2, hδ_le_18]⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, Complex.dist_eq,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, not_le]
      exact lt_of_lt_of_le (by linarith [hx.1, hy.2]) (neg_le_abs (y - x))
    have hmeas_div : AEStronglyMeasurable (fun ζ : ℂ ↦ f ζ / (ζ - (x : ℂ)))
        (Measure.map Complex.ofReal
          (volume.restrict (Complex.ofReal ⁻¹' (Metric.closedBall (x : ℂ) δ)ᶜ ∩ Set.Icc 0 1))) :=
      ((measurable_const.indicator hS_meas).div
        (measurable_id.sub measurable_const)).aestronglyMeasurable
    have hint_re : IntegrableOn (fun y : ℝ ↦ (x - y)⁻¹) (Set.Icc (0 : ℝ) δ) := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((measurable_const.sub measurable_id).inv.aestronglyMeasurable) δ⁻¹ ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with y hy
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hx.1, hy.2]))]
      exact inv_anti₀ hδ_pos (by linarith [hx.1, hy.2])
    have hT_eq : truncatedCauchyIntegral Γ δ f (x : ℂ) =
        -Complex.ofReal (∫ y in Set.Icc (0 : ℝ) δ, (x - y)⁻¹) := by
      rw [truncatedCauchyIntegral_apply, ← hmap, Measure.restrict_map
        Complex.continuous_ofReal.measurable isClosed_closedBall.isOpen_compl.measurableSet,
        Measure.restrict_restrict
          (Complex.continuous_ofReal.measurable isClosed_closedBall.isOpen_compl.measurableSet),
        integral_map Complex.continuous_ofReal.aemeasurable hmeas_div]
      have hind : ∀ y : ℝ, f (y : ℂ) / ((y : ℂ) - (x : ℂ)) =
          (Set.Icc (0 : ℝ) δ).indicator (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) - (x : ℂ))) y := by
        intro y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) δ
        · have hyS : (y : ℂ) ∈ S := ⟨y, hy, rfl⟩
          simp [f, hy, hyS]
        · have hyS : (y : ℂ) ∉ S := by
            rintro ⟨t, ht, hty⟩
            exact hy (Complex.ofReal_injective hty ▸ ht)
          simp [f, hy, hyS]
      have hset_eq :
          (∫ y in Complex.ofReal ⁻¹' (Metric.closedBall (x : ℂ) δ)ᶜ ∩ Set.Icc 0 1,
            f (y : ℂ) / ((y : ℂ) - (x : ℂ))) =
          ∫ y in Set.Icc (0 : ℝ) δ, (1 : ℂ) / ((y : ℂ) - (x : ℂ)) := by
        simp_rw [hind]
        rw [setIntegral_indicator isClosed_Icc.measurableSet, Set.inter_eq_right.mpr hsub]
      rw [hset_eq]
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_re
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm, ← integral_neg]
      refine setIntegral_congr_fun isClosed_Icc.measurableSet fun y _ ↦ ?_
      have hsub_ne : (y : ℂ) - (x : ℂ) = -((x - y : ℝ) : ℂ) := by push_cast; ring
      rw [hsub_ne, one_div, inv_neg, Complex.ofReal_inv]
    have hint_ge : δ / x ≤ ∫ y in Set.Icc (0 : ℝ) δ, (x - y)⁻¹ := by
      have hconst_int : ∫ _ in Set.Icc (0 : ℝ) δ, x⁻¹ = δ / x := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hδ_pos.le, div_eq_mul_inv]
      rw [← hconst_int]
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint_re
        isClosed_Icc.measurableSet fun y hy ↦ ?_
      exact inv_anti₀ (by linarith [hx.1, hy.2]) (by linarith [hy.1])
    rw [hT_eq, ← ofReal_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((div_nonneg hδ_pos.le hx_pos.le).trans hint_ge)]
    exact ENNReal.ofReal_le_ofReal hint_ge
  have hlog_ge : (B : ℝ) + 2 ≤ Real.log (1 / (2 * δ)) := by
    have h2δ : 2 * δ ≤ Real.exp (-(B : ℝ) - 2) := by linarith
    have hexp_inv : Real.exp ((B : ℝ) + 2) = (Real.exp (-(B : ℝ) - 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hratio : Real.exp ((B : ℝ) + 2) ≤ 1 / (2 * δ) := by
      rw [hexp_inv, one_div]
      exact inv_anti₀ (by positivity) h2δ
    have := Real.log_le_log (Real.exp_pos _) hratio
    rwa [Real.log_exp] at this
  have hint_dx : IntegrableOn (fun x : ℝ ↦ δ / x) (Set.Ioc (2 * δ) 1) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_const.div measurable_id).aestronglyMeasurable) (1 / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (div_nonneg hδ_pos.le (by linarith [hx.1]))]
    rw [div_le_div_iff₀ (by linarith [hx.1]) (by norm_num)]
    linarith [hx.1]
  have hlint_eq : ∫⁻ x in Set.Ioc (2 * δ) 1, ENNReal.ofReal (δ / x) =
      ENNReal.ofReal (δ * Real.log (1 / (2 * δ))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dx
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact div_nonneg hδ_pos.le (by linarith [hx.1]))]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith [hδ_le_18]),
      integral_inv_of_pos (by positivity) zero_lt_one, div_eq_mul_inv]
  have hlow : ENNReal.ofReal (δ * ((B : ℝ) + 2)) ≤
      eLpNorm (truncatedCauchyIntegral Γ δ f) 1 (curveArcLengthMeasure Γ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hT_mem.aestronglyMeasurable, ← hmap,
      lintegral_map' (hmap ▸ hT_mem.aestronglyMeasurable.eNorm)
        Complex.continuous_ofReal.aemeasurable]
    have hsub_Ioc : Set.Ioc (2 * δ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    calc ENNReal.ofReal (δ * ((B : ℝ) + 2))
        ≤ ENNReal.ofReal (δ * Real.log (1 / (2 * δ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog_ge hδ_pos.le)
      _ = ∫⁻ x in Set.Ioc (2 * δ) 1, ENNReal.ofReal (δ / x) := hlint_eq.symm
      _ ≤ ∫⁻ x in Set.Ioc (2 * δ) 1, ‖truncatedCauchyIntegral Γ δ f (x : ℂ)‖ₑ :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖truncatedCauchyIntegral Γ δ f (x : ℂ)‖ₑ :=
          lintegral_mono_set hsub_Ioc
  have hcomb : ENNReal.ofReal (δ * ((B : ℝ) + 2)) ≤ ENNReal.ofReal ((B : ℝ) * δ) := by
    calc ENNReal.ofReal (δ * ((B : ℝ) + 2))
        ≤ (B : ℝ≥0∞) * ENNReal.ofReal δ := hlow.trans hle
      _ = ENNReal.ofReal ((B : ℝ) * δ) := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul B.coe_nonneg]
  have hreal : δ * ((B : ℝ) + 2) ≤ (B : ℝ) * δ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg B.coe_nonneg hδ_pos.le)).mp hcomb
  linarith

/-- The Calderón–Coifman–McIntosh–Meyer–David theorem on the Cauchy singular integral (1977–1984):
for every Ahlfors–David $1$-regularity constant $D \ge 1$ and every real exponent $p > 1$, there
exists an operator norm bound $B \in \mathbb{R}_{\ge 0}$ depending only on $(D, p)$ such that on
every connected Ahlfors–David $1$-regular planar set $\Gamma \subseteq \mathbb{C}$ (regular curve)
with constant $D$, the truncated Cauchy singular integral family
$\{T_{\Gamma, \varepsilon}\}_{\varepsilon > 0}$ is uniformly bounded on $L^p(\sigma_\Gamma)$ with
constant $B$. Connectedness cannot be omitted: Garnett's planar four-corner Cantor set is
$(1, D)$-Ahlfors–David regular yet purely $1$-unrectifiable with unbounded Cauchy integral
(Mattila–Melnikov–Verdera 1996). -/
theorem david_cauchyIntegral_Lp_bounded {D : ℝ} (hD : 1 ≤ D) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0, ∀ Γ : Set ℂ, IsAhlforsDavidOneRegularSet D Γ → IsConnected Γ →
      IsTruncatedCauchyLpBounded Γ (ENNReal.ofReal p) B :=
  david_cauchyIntegral_Lp_bounded_proof hD hp

/-- Hilbert-space $L^2$ specialization of `Complex.david_cauchyIntegral_Lp_bounded`: for every
Ahlfors–David $1$-regularity constant $D \ge 1$, there exists a uniform constant
$B \in \mathbb{R}_{\ge 0}$ such that $\{T_{\Gamma, \varepsilon}\}_{\varepsilon > 0}$ is uniformly
bounded on $L^2(\sigma_\Gamma)$ on every connected $(1, D)$-Ahlfors–David regular planar set
$\Gamma$. -/
theorem david_cauchyIntegral_L2_bounded {D : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ≥0, ∀ Γ : Set ℂ, IsAhlforsDavidOneRegularSet D Γ → IsConnected Γ →
      IsTruncatedCauchyLpBounded Γ 2 B := by
  simpa [ENNReal.ofReal_ofNat] using
    david_cauchyIntegral_Lp_bounded hD (by norm_num : (1 : ℝ) < 2)

/-- Specialization of `Complex.david_cauchyIntegral_Lp_bounded` to any non-degenerate compact real
interval $[a, b] \subseteq \mathbb{C}$ ($a < b$): for every real exponent $p > 1$, the truncated
Cauchy singular integral is uniformly bounded on $L^p(\sigma_{[a, b]})$. -/
theorem isTruncatedCauchyLpBounded_ofReal_Icc_of_lt {a b : ℝ} (hab : a < b) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0,
      IsTruncatedCauchyLpBounded (Complex.ofReal '' Set.Icc a b) (ENNReal.ofReal p) B := by
  obtain ⟨B, hB⟩ := david_cauchyIntegral_Lp_bounded (D := 2) (by norm_num) hp
  exact ⟨B, hB _ (isAhlforsDavidOneRegularSet_ofReal_Icc_of_lt hab)
    ((isConnected_Icc hab.le).image _ Complex.continuous_ofReal.continuousOn)⟩

/-- Specialization of `Complex.david_cauchyIntegral_Lp_bounded` to the unit real segment
$[0, 1] \subseteq \mathbb{C}$: for every real exponent $p > 1$, the truncated Cauchy singular
integral is uniformly bounded on $L^p(\sigma_{[0, 1]})$. -/
theorem isTruncatedCauchyLpBounded_ofReal_Icc {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0,
      IsTruncatedCauchyLpBounded (Complex.ofReal '' Set.Icc (0 : ℝ) 1) (ENNReal.ofReal p) B :=
  isTruncatedCauchyLpBounded_ofReal_Icc_of_lt zero_lt_one hp

/-- Coifman–McIntosh–Meyer Cauchy integral theorem on Lipschitz graphs: for every Lipschitz
constant $L \ge 0$ and every real exponent $p > 1$, there exists a uniform constant
$B \in \mathbb{R}_{\ge 0}$ depending only on $(L, p)$ such that the truncated Cauchy singular
integral is uniformly $L^p$-bounded on every $L$-Lipschitz graph
$\{t + i \varphi(t) : t \in \mathbb{R}\}$. -/
theorem david_cauchyIntegral_Lp_bounded_lipschitzGraph (L : ℝ≥0) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0, ∀ φ : ℝ → ℝ, LipschitzWith L φ →
      IsTruncatedCauchyLpBounded
        (Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ))) (ENNReal.ofReal p) B := by
  have hD : 1 ≤ 2 * (1 + (L : ℝ)) := by linarith [L.coe_nonneg]
  obtain ⟨B, hB⟩ := david_cauchyIntegral_Lp_bounded hD hp
  refine ⟨B, fun φ hφ ↦ hB _ (isAhlforsDavidOneRegularSet_lipschitzGraph hφ) ?_⟩
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ)) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  simpa [Set.image_univ] using isConnected_univ.image _ hcont.continuousOn

/-- Uniform $L^p$ Cauchy singular integral boundedness on $L$-chord-arc curves: for every chord-arc
constant $L \ge 1$ and every real exponent $p > 1$, there exists a uniform constant
$B \in \mathbb{R}_{\ge 0}$ depending only on $(L, p)$ such that the truncated Cauchy singular
integral is uniformly $L^p$-bounded on the image of every $L$-chord-arc curve parameterization. -/
theorem david_cauchyIntegral_Lp_bounded_chordArc {L : ℝ} (hL : 1 ≤ L) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0, ∀ γ : ℝ → ℂ, IsChordArcCurveParam L γ →
      IsTruncatedCauchyLpBounded (Set.range γ) (ENNReal.ofReal p) B := by
  have hD : 1 ≤ 2 * L ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ := david_cauchyIntegral_Lp_bounded hD hp
  refine ⟨B, fun γ hγ ↦ hB _ (isAhlforsDavidOneRegularSet_of_isChordArcCurveParam hγ) ?_⟩
  have hcont : Continuous γ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun s t ↦ by
      simpa [Real.coe_toNNReal L (by linarith), dist_eq_norm] using
        ((isChordArcCurveParam_iff.mp hγ).2.1 s t).2).continuous
  simpa [Set.image_univ] using isConnected_univ.image _ hcont.continuousOn

end Complex

end
