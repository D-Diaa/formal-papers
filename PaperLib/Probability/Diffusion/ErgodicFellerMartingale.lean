module

public import PaperLib.Probability.Diffusion.ErgodicPathLaw
public import PaperLib.Probability.Diffusion.FellerExistence

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Probability.Diffusion.ScaleSpeed

/-!
# Feller Realization and Martingale Problem for 1D Ergodic Diffusions

Constructs the canonical continuous-path Feller diffusion law family
`PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw` for any ergodic one-dimensional diffusion
coefficient pair `(b, σ)` (`IsErgodicDiffusionCoeff b σ`) under standard Lean axioms, and proves:

1. **Scale and speed Stieltjes functions** (`ergodicScaleStieltjes`, `ergodicSpeedStieltjes`):
   regularity, strict monotonicity, divergence of scale at `±∞`, and speed-measure proportionality
   `v.measure = (2 Z) • diffusionInvariantMeasure b (σ²)`.
2. **Continuous-time Markov semigroup** (`isMarkovSemigroup_diffusionPathTransitionKernel`):
   Chapman–Kolmogorov semigroup identity for `diffusionPathTransitionKernel` from the Markov
   path-law property.
3. **`C^2_b` Stroock–Varadhan martingale problem**
   (`isMartingaleProblemSolution_ergodicDiffusionPathLaw`): smooth truncated Lyapunov first-moment
   estimate `E_x[√(1 + ω(t)²)] ≤ √(1 + x²) + C t` combined with smooth compactly supported cutoffs
   and dominated convergence.

## Main declarations

* `PaperLib.ProbabilityTheory.ergodicScaleStieltjes`
* `PaperLib.ProbabilityTheory.ergodicSpeedStieltjes`
* `PaperLib.ProbabilityTheory.ergodicDiffusionPathLaw`
* `PaperLib.ProbabilityTheory.isFellerDiffusion_ergodicDiffusionPathLaw`
* `PaperLib.ProbabilityTheory.ergodicSpeedStieltjes_measure_eq_smul`
* `PaperLib.ProbabilityTheory.isMarkovSemigroup_diffusionPathTransitionKernel`
* `PaperLib.ProbabilityTheory.hasFellerGen_diffusionGenerator_ergodic`
* `PaperLib.ProbabilityTheory.isMartingaleProblemSolution_ergodicDiffusionPathLaw`

## References

* W. Feller, *Diffusion Processes in One Dimension*, Trans. Amer. Math. Soc. 77 (1954), 1–31.
* K. Itô and H. P. McKean, *Diffusion Processes and their Sample Paths*, Springer, 1996.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999.

* `\label{sec:ergodic-feller-martingale}`: module overview.
* `\label{def:ergodic-feller-scale-speed}`: `ergodicScaleStieltjes`, `ergodicSpeedStieltjes`,
  `ergodicDiffusionPathLaw`.
* `\label{thm:ergodic-feller-martingale-problem}`:
  `isFellerDiffusion_ergodicDiffusionPathLaw`, `isMarkovSemigroup_diffusionPathTransitionKernel`,
  `isMartingaleProblemSolution_ergodicDiffusionPathLaw`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Scale and Speed Stieltjes Functions for Ergodic Coefficients -/

section ScaleSpeedStieltjes

/-- Scale Stieltjes function `u(x) = ∫_0^x s'(y) dy` for an ergodic diffusion pair `(b, σ)`. -/
def ergodicScaleStieltjes {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) : StieltjesFunction ℝ :=
  stieltjesOfContinuousNonneg (scaleDeriv b (fun y ↦ σ y ^ 2) 0)
    (continuous_scaleDeriv h.continuous_b h.continuous_a h.a_pos 0)
    (fun y ↦ (scaleDeriv_pos b (fun z ↦ σ z ^ 2) 0 y).le)

/-- Speed Stieltjes function `v(x) = ∫_0^x m(y) dy` for an ergodic diffusion pair `(b, σ)`. -/
def ergodicSpeedStieltjes {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) : StieltjesFunction ℝ :=
  stieltjesOfContinuousNonneg (speedDensity b (fun y ↦ σ y ^ 2) 0)
    (continuous_speedDensity h.continuous_b h.continuous_a h.a_pos 0)
    (fun y ↦ (speedDensity_pos b (a := fun z ↦ σ z ^ 2) 0 (h.a_pos y)).le)

/-- Canonical continuous-path diffusion law family associated with `(b, σ)`, defined as
`fellerDiffusionLaw` for `(ergodicScaleStieltjes h, ergodicSpeedStieltjes h)` when
`IsErgodicDiffusionCoeff b σ` holds (and `constPathLaw` otherwise). -/
def ergodicDiffusionPathLaw (b σ : ℝ → ℝ) : ℝ → Measure C(ℝ≥0, ℝ) := by
  classical
  exact if h : IsErgodicDiffusionCoeff b σ then
    fellerDiffusionLaw (ergodicScaleStieltjes h) (ergodicSpeedStieltjes h)
  else constPathLaw

@[fun_prop]
lemma continuous_ergodicScaleStieltjes {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous (ergodicScaleStieltjes h) :=
  continuous_stieltjesOfContinuousNonneg _ _ _

lemma strictMono_ergodicScaleStieltjes {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    StrictMono (ergodicScaleStieltjes h) :=
  strictMono_stieltjesOfContinuousNonneg _ _ fun y ↦ scaleDeriv_pos b _ 0 y

lemma strictMono_ergodicSpeedStieltjes {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    StrictMono (ergodicSpeedStieltjes h) :=
  strictMono_stieltjesOfContinuousNonneg _ _ fun y ↦
    speedDensity_pos b (a := fun z ↦ σ z ^ 2) 0 (h.a_pos y)

lemma tendsto_ergodicScaleStieltjes_atTop {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Tendsto (ergodicScaleStieltjes h) atTop atTop := by
  obtain ⟨A, γ, hA, hγ, hdiss⟩ := h.drift_dissipative
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  have hcont_r : Continuous (fun y ↦ 2 * b y / a y) :=
    (continuous_const.mul h.continuous_b).div h.continuous_a fun y ↦ (h.a_pos y).ne'
  have hcont_s : Continuous (scaleDeriv b a 0) :=
    continuous_scaleDeriv h.continuous_b h.continuous_a h.a_pos 0
  set c : ℝ := Real.exp (-diffusionPotentialG b a A)
  have hsd_ge (y : ℝ) (hy : A ≤ y) : c ≤ scaleDeriv b a 0 y := by
    rw [scaleDeriv_zero_eq_exp_neg_diffusionPotentialG]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hdiff : diffusionPotentialG b a y - diffusionPotentialG b a A =
        ∫ z in A..y, 2 * b z / a z := by
      simp only [diffusionPotentialG_apply]
      exact intervalIntegral.integral_interval_sub_left (μ := volume)
        (hcont_r.intervalIntegrable 0 y) (hcont_r.intervalIntegrable 0 A)
    have hle0 : ∫ z in A..y, 2 * b z / a z ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := A) (b := y)]
      refine intervalIntegral.integral_mono_on hy (hcont_r.intervalIntegrable A y)
        intervalIntegrable_const fun z hz ↦ ?_
      have hz_pos : 0 < z := lt_of_lt_of_le hA hz.1
      have hdz := hdiss z (by rw [abs_of_pos hz_pos]; exact hz.1)
      rw [Real.sign_of_pos hz_pos, mul_one] at hdz
      have : 2 * b z / a z = 2 * (b z / a z) := by ring
      linarith
    linarith
  have hbound : ∀ᶠ x in atTop,
      ergodicScaleStieltjes h A + c * (x - A) ≤ ergodicScaleStieltjes h x := by
    filter_upwards [eventually_ge_atTop A] with x hx
    have hsub : ergodicScaleStieltjes h x - ergodicScaleStieltjes h A =
        ∫ y in A..x, scaleDeriv b a 0 y := by
      simp only [ergodicScaleStieltjes, stieltjesOfContinuousNonneg_apply]
      exact intervalIntegral.integral_interval_sub_left (μ := volume)
        (hcont_s.intervalIntegrable 0 x) (hcont_s.intervalIntegrable 0 A)
    have hge : c * (x - A) ≤ ∫ y in A..x, scaleDeriv b a 0 y := by
      rw [show c * (x - A) = ∫ _ in A..x, c by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (hcont_s.intervalIntegrable A x) fun y hy ↦ hsd_ge y hy.1
    linarith
  exact tendsto_atTop_mono' atTop hbound <| tendsto_const_nhds.add_atTop <|
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (Real.exp_pos _)

lemma tendsto_ergodicScaleStieltjes_atBot {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Tendsto (ergodicScaleStieltjes h) atBot atBot := by
  obtain ⟨A, γ, hA, hγ, hdiss⟩ := h.drift_dissipative
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  have hcont_r : Continuous (fun y ↦ 2 * b y / a y) :=
    (continuous_const.mul h.continuous_b).div h.continuous_a fun y ↦ (h.a_pos y).ne'
  have hcont_s : Continuous (scaleDeriv b a 0) :=
    continuous_scaleDeriv h.continuous_b h.continuous_a h.a_pos 0
  set c : ℝ := Real.exp (-diffusionPotentialG b a (-A))
  have hsd_ge (y : ℝ) (hy : y ≤ -A) : c ≤ scaleDeriv b a 0 y := by
    rw [scaleDeriv_zero_eq_exp_neg_diffusionPotentialG]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hdiff : diffusionPotentialG b a (-A) - diffusionPotentialG b a y =
        ∫ z in y..(-A), 2 * b z / a z := by
      simp only [diffusionPotentialG_apply]
      exact intervalIntegral.integral_interval_sub_left (μ := volume)
        (hcont_r.intervalIntegrable 0 (-A)) (hcont_r.intervalIntegrable 0 y)
    have hge0 : 0 ≤ ∫ z in y..(-A), 2 * b z / a z := by
      rw [← intervalIntegral.integral_zero (a := y) (b := -A)]
      refine intervalIntegral.integral_mono_on hy intervalIntegrable_const
        (hcont_r.intervalIntegrable y (-A)) fun z hz ↦ ?_
      have hz_neg : z < 0 := lt_of_le_of_lt hz.2 (neg_lt_zero.mpr hA)
      have hdz := hdiss z (by rw [abs_of_neg hz_neg]; linarith [hz.2])
      rw [Real.sign_of_neg hz_neg, mul_neg_one] at hdz
      have : 2 * b z / a z = 2 * (b z / a z) := by ring
      linarith
    linarith
  have hbound : ∀ᶠ x in atBot,
      ergodicScaleStieltjes h x ≤ ergodicScaleStieltjes h (-A) + c * (x + A) := by
    filter_upwards [eventually_le_atBot (-A)] with x hx
    have hsub : ergodicScaleStieltjes h (-A) - ergodicScaleStieltjes h x =
        ∫ y in x..(-A), scaleDeriv b a 0 y := by
      simp only [ergodicScaleStieltjes, stieltjesOfContinuousNonneg_apply]
      exact intervalIntegral.integral_interval_sub_left (μ := volume)
        (hcont_s.intervalIntegrable 0 (-A)) (hcont_s.intervalIntegrable 0 x)
    have hge : c * (-A - x) ≤ ∫ y in x..(-A), scaleDeriv b a 0 y := by
      rw [show c * (-A - x) = ∫ _ in x..(-A), c by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      exact intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (hcont_s.intervalIntegrable x (-A)) fun y hy ↦ hsd_ge y hy.2
    linarith
  exact tendsto_atBot_mono' atBot hbound <| tendsto_const_nhds.add_atBot <|
    (tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot (Real.exp_pos _)

/-- For every ergodic diffusion coefficient pair `(b, σ)`, `ergodicDiffusionPathLaw b σ` satisfies
`IsFellerDiffusion (ergodicScaleStieltjes h) (ergodicSpeedStieltjes h)`. -/
theorem isFellerDiffusion_ergodicDiffusionPathLaw {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) :
    IsFellerDiffusion (ergodicScaleStieltjes h) (ergodicSpeedStieltjes h)
      (ergodicDiffusionPathLaw b σ) := by
  classical
  simp only [ergodicDiffusionPathLaw, h, ↓reduceDIte]
  exact isFellerDiffusion_fellerDiffusionLaw (continuous_ergodicScaleStieltjes h)
    (strictMono_ergodicScaleStieltjes h) (strictMono_ergodicSpeedStieltjes h)
    (tendsto_ergodicScaleStieltjes_atTop h) (tendsto_ergodicScaleStieltjes_atBot h)

/-- Relation between the speed Stieltjes measure and `diffusionInvariantMeasure`. -/
theorem ergodicSpeedStieltjes_measure_eq_smul {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    (ergodicSpeedStieltjes h).measure =
      ENNReal.ofReal (2 * diffusionInvariantZ b (fun y ↦ σ y ^ 2)) •
        diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  have hZ_pos : 0 < diffusionInvariantZ b a := diffusionInvariantZ_pos h
  have h2Z_pos : 0 < 2 * diffusionInvariantZ b a := mul_pos two_pos hZ_pos
  ext s hs
  rw [ergodicSpeedStieltjes, stieltjesOfContinuousNonneg_measure_eq_withDensity,
    withDensity_apply _ hs, smul_apply, smul_eq_mul,
    diffusionInvariantMeasure_apply _ _ hs,
    ← lintegral_const_mul (ENNReal.ofReal (2 * diffusionInvariantZ b a))
      (f := fun x ↦ ENNReal.ofReal (diffusionInvariantDensity b a x))
      (ENNReal.measurable_ofReal.comp (continuous_diffusionInvariantDensity h).measurable)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul h2Z_pos.le, diffusionInvariantDensity_eq_speedDensity_div]
  have hZne : diffusionInvariantZ b (fun y ↦ σ y ^ 2) ≠ 0 := hZ_pos.ne'
  congr 1; field_simp [hZne]; rfl

/-- The scale Stieltjes measure equals `volume.withDensity (ENNReal.ofReal ∘ scaleDeriv)`. -/
theorem ergodicScaleStieltjes_measure_eq_withDensity {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) :
    (ergodicScaleStieltjes h).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (scaleDeriv b (fun y ↦ σ y ^ 2) 0 x)) :=
  stieltjesOfContinuousNonneg_measure_eq_withDensity _ _ _

/-- The speed Stieltjes measure equals `volume.withDensity (ENNReal.ofReal ∘ speedDensity)`. -/
theorem ergodicSpeedStieltjes_measure_eq_withDensity {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) :
    (ergodicSpeedStieltjes h).measure =
      volume.withDensity (fun x ↦ ENNReal.ofReal (speedDensity b (fun y ↦ σ y ^ 2) 0 x)) :=
  stieltjesOfContinuousNonneg_measure_eq_withDensity _ _ _

end ScaleSpeedStieltjes

/-! ### 2. Markov Semigroup and `C^2_b` Martingale Problem -/

section SemigroupAndMartingaleProblem

/-- For any Markov path law family `P : ℝ → Measure C(ℝ≥0, ℝ)`, the coordinate-evaluation kernels
`diffusionPathTransitionKernel P` form a continuous-time `IsMarkovSemigroup`. -/
theorem isMarkovSemigroup_diffusionPathTransitionKernel {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hP : IsMarkovPathLawFamily P) :
    IsMarkovSemigroup (diffusionPathTransitionKernel P) := by
  refine ⟨fun t ht ↦ hP.isMarkovKernel_diffusionPathTransitionKernel t,
    diffusionPathTransitionKernel_zero hP, fun s hs t ht ↦ ?_⟩
  ext x A hA
  have hcomp_eval : (diffusionPathTransitionKernel P t ∘ₖ diffusionPathTransitionKernel P s) x A =
      ∫⁻ y, diffusionPathTransitionKernel P t y A ∂(diffusionPathTransitionKernel P s x) :=
    Kernel.comp_apply' _ _ x hA
  rw [hcomp_eval, diffusionPathTransitionKernel_apply hP.measurable hs,
    diffusionPathTransitionKernel_apply hP.measurable (add_nonneg hs ht),
    lintegral_map (Kernel.measurable_coe _ hA) (continuous_eval_const s.toNNReal).measurable]
  have heval_ind (r : ℝ≥0) (y : ℝ) :
      ((P y) ((fun ω : C(ℝ≥0, ℝ) ↦ ω r) ⁻¹' A)).toReal =
        ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (ω r) ∂P y := by
    have := hP.isProbabilityMeasure y
    rw [show (fun ω : C(ℝ≥0, ℝ) ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω r)) =
        ((fun ω : C(ℝ≥0, ℝ) ↦ ω r) ⁻¹' A).indicator 1 by ext ω; by_cases h : ω r ∈ A <;> simp [h],
      integral_indicator_one ((continuous_eval_const r).measurable hA)]; rfl
  have hlhs_fin : (P x) ((fun ω : C(ℝ≥0, ℝ) ↦ ω (s + t).toNNReal) ⁻¹' A) ≠ ⊤ := by
    have := hP.isProbabilityMeasure x; exact measure_ne_top _ _
  have hrhs_fin : (∫⁻ ω, diffusionPathTransitionKernel P t (ω s.toNNReal) A ∂P x) ≠ ⊤ := by
    have := hP.isProbabilityMeasure x
    have hle : ∀ ω : C(ℝ≥0, ℝ), diffusionPathTransitionKernel P t (ω s.toNNReal) A ≤ 1 := fun ω ↦ by
      have := hP.isMarkovKernel_diffusionPathTransitionKernel t; exact prob_le_one
    exact ((lintegral_mono hle).trans_eq (by simp)).trans_lt ENNReal.one_lt_top |>.ne
  rw [Measure.map_apply (continuous_eval_const (s + t).toNNReal).measurable hA]
  refine (ENNReal.toReal_eq_toReal_iff' hlhs_fin hrhs_fin).mp ?_
  have hrhs_real :
      (∫⁻ ω, diffusionPathTransitionKernel P t (ω s.toNNReal) A ∂P x).toReal =
        ∫ ω, (∫ ω', A.indicator (fun _ ↦ (1 : ℝ)) (ω' t.toNNReal) ∂P (ω s.toNNReal)) ∂P x := by
    have htoReal : ∫ ω, (diffusionPathTransitionKernel P t (ω s.toNNReal) A).toReal ∂P x =
        (∫⁻ ω, diffusionPathTransitionKernel P t (ω s.toNNReal) A ∂P x).toReal :=
      integral_toReal
        ((Kernel.measurable_coe _ hA).comp
          (continuous_eval_const s.toNNReal).measurable).aemeasurable
        (.of_forall fun ω ↦ by
          have := hP.isMarkovKernel_diffusionPathTransitionKernel t
          exact (prob_le_one.trans_lt ENNReal.one_lt_top))
    rw [← htoReal]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [diffusionPathTransitionKernel_apply hP.measurable ht,
      Measure.map_apply (continuous_eval_const t.toNNReal).measurable hA, heval_ind t.toNNReal]
  rw [heval_ind (s + t).toNNReal x, hrhs_real]
  have hmark := hP.2.2.2 s.toNNReal x (fun _ ↦ (1 : ℝ))
    (fun ω : C(ℝ≥0, ℝ) ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω t.toNNReal)) 1 1
    measurable_const
    ((measurable_const.indicator hA).comp (continuous_eval_const t.toNNReal).measurable)
    (fun _ ↦ by norm_num)
    (fun ω ↦ by by_cases hω : ω t.toNNReal ∈ A <;> simp [hω])
  have hst : t.toNNReal + s.toNNReal = (s + t).toNNReal := by
    rw [add_comm, ← Real.toNNReal_add hs ht]
  simpa only [one_mul, pathShift_apply, hst] using hmark

private lemma stieltjes_integral_eq_sub {w g : ℝ → ℝ} (hw : Continuous w)
    (hwnn : ∀ x, 0 ≤ w x) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn g (Ioc a b) (stieltjesOfContinuousNonneg w hw hwnn).measure ∧
      ∫ x in Ioc a b, g x ∂(stieltjesOfContinuousNonneg w hw hwnn).measure =
        ∫ x in a..b, w x * g x := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp hw.measurable
  have : IsFiniteMeasure ((stieltjesOfContinuousNonneg w hw hwnn).measure.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    refine Integrable.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC x (Ioc_subset_Icc_self hx)
  · rw [stieltjesOfContinuousNonneg_measure_eq_withDensity, restrict_withDensity measurableSet_Ioc,
      integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
        rw [ENNReal.toReal_ofReal (hwnn x), smul_eq_mul],
      ← intervalIntegral.integral_of_le hab]

/-- Every `C^2` function `f : ℝ → ℝ` satisfies `HasFellerGen` for `(ergodicScaleStieltjes h,
ergodicSpeedStieltjes h)` with generator image `diffusionGenerator b (fun y ↦ σ y ^ 2) f`. -/
theorem hasFellerGen_diffusionGenerator_ergodic {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    HasFellerGen (ergodicScaleStieltjes h) (ergodicSpeedStieltjes h) f
      (diffusionGenerator b (fun y ↦ σ y ^ 2) f) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let D : ℝ → ℝ := fun x ↦ deriv f x / scaleDeriv b a 0 x
  have hsd_cont : Continuous (scaleDeriv b a 0) :=
    continuous_scaleDeriv h.continuous_b h.continuous_a h.a_pos 0
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have hd2f_cont : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f from hf)).2.2
      |>.continuous_deriv le_rfl
  have hD_cont : Continuous D := hdf_cont.div hsd_cont (scaleDeriv_ne_zero b a 0)
  have hLf_cont : Continuous (diffusionGenerator b a f) := by
    rw [show diffusionGenerator b a f = fun x ↦ b x * deriv f x + (1 / 2 : ℝ) * a x *
        deriv (deriv f) x from funext (diffusionGenerator_apply b a f)]
    exact (h.continuous_b.mul hdf_cont).add ((continuous_const.mul h.continuous_a).mul hd2f_cont)
  refine ⟨D, fun x ↦ hD_cont.continuousWithinAt, fun l r hlr ↦ ?_, fun l r hlr ↦ ?_⟩
  · dsimp only [ergodicSpeedStieltjes]
    obtain ⟨hint, heq⟩ := stieltjes_integral_eq_sub _ _ hLf_cont hlr
    refine ⟨hint, ?_⟩
    rw [heq]
    have hibp := integral_speedDensity_diffusionGenerator_eq h.continuous_b h.continuous_a h.a_pos 0
      hf (contDiff_const (c := (1 : ℝ))) l r
    simp only [one_mul, deriv_const', zero_mul, zero_div, intervalIntegral.integral_zero,
      sub_zero] at hibp
    rw [← hibp]
    exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  · dsimp only [ergodicScaleStieltjes]
    obtain ⟨hint, heq⟩ := stieltjes_integral_eq_sub _ _ hD_cont hlr
    refine ⟨hint, ?_⟩
    rw [heq]
    have hcongr : ∫ x in l..r, scaleDeriv b a 0 x * D x = ∫ x in l..r, deriv f x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [D]; field_simp [scaleDeriv_ne_zero b a 0 x]
    rw [hcongr]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hf.differentiable two_ne_zero x).hasDerivAt)
      (hdf_cont.intervalIntegrable l r)).symm

private lemma linear_growth_b {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |b x| ≤ C * (1 + |x|) := by
  obtain ⟨L_b, _, hb_lip, _⟩ := h.lipschitz
  refine ⟨max |b 0| (L_b : ℝ), le_trans (abs_nonneg _) (le_max_left _ _), fun x ↦ ?_⟩
  have hdist : |b x - b 0| ≤ (L_b : ℝ) * |x| := by
    simpa [Real.dist_eq] using hb_lip.dist_le_mul x 0
  have h1 : |b x| ≤ |b 0| + (L_b : ℝ) * |x| := by
    have := abs_add_le (b x - b 0) (b 0); rw [sub_add_cancel] at this; linarith
  have h2 : |b 0| ≤ max |b 0| (L_b : ℝ) := le_max_left _ _
  have h3 : (L_b : ℝ) ≤ max |b 0| (L_b : ℝ) := le_max_right _ _
  nlinarith [abs_nonneg x]

/-- Smooth Lyapunov first-moment bound: under `ergodicDiffusionPathLaw b σ x`,
`E_x[√(1 + ω(t)^2)] ≤ √(1 + x^2) + C t` for a constant `C` independent of `x` and `t`. -/
private lemma lyapunov_first_moment_ergodic {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (t : ℝ≥0),
      Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.sqrt (1 + (ω t) ^ 2))
        (ergodicDiffusionPathLaw b σ x) ∧
      ∫ ω, Real.sqrt (1 + (ω t) ^ 2) ∂(ergodicDiffusionPathLaw b σ x) ≤
        Real.sqrt (1 + x ^ 2) + C * (t : ℝ) := by
  let P := ergodicDiffusionPathLaw b σ
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  obtain ⟨A, γ, hA, hγ, hdiss⟩ := h.drift_dissipative
  obtain ⟨m, M, hm, _, hσ_bd⟩ := h.vol_bounds
  obtain ⟨Cb, hCb0, hCb⟩ := linear_growth_b h
  obtain ⟨MbA_raw, hMbA_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuous_b.continuousOn (s := Icc (-A) A))
  set MbA := max MbA_raw 0
  have hMbA_nn : 0 ≤ MbA := le_max_right _ _
  have hMbA (y : ℝ) (hy : |y| ≤ A) : |b y| ≤ MbA :=
    (show |b y| ≤ MbA_raw by simpa [Real.norm_eq_abs] using hMbA_raw y (abs_le.mp hy)).trans
      (le_max_left _ _)
  set C : ℝ := MbA + (1 / 2 : ℝ) * M ^ 2
  have hC0 : 0 ≤ C := add_nonneg hMbA_nn (by positivity)
  refine ⟨C, hC0, fun x t ↦ ?_⟩
  have := hP.isProbabilityMeasure x
  let r : ℝ → ℝ := fun y ↦ Real.sqrt (1 + y ^ 2)
  have hr_pos (y : ℝ) : 0 < r y := Real.sqrt_pos.mpr (by positivity)
  have hr_ge_one (y : ℝ) : 1 ≤ r y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
  have hr_cont : Continuous r := (continuous_const.add (continuous_id.pow 2)).sqrt
  have hr_c2 : ContDiff ℝ 2 r :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun y ↦ by positivity
  have hr_d1 (y : ℝ) : HasDerivAt r (y / r y) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * y) y :=
      ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).pow 2)).congr_deriv (by
        simp [mul_comm])
    exact (h1.sqrt (by positivity : (1 + y ^ 2) ≠ 0)).congr_deriv (by
      dsimp [r]; field_simp [(hr_pos y).ne'])
  have hr_d2 (y : ℝ) : HasDerivAt (fun z ↦ z / r z) (1 / r y ^ 3) y := by
    have hq := (hasDerivAt_id y).div (hr_d1 y) (hr_pos y).ne'
    refine hq.congr_deriv ?_
    have hr2 : r y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hrne : r y ≠ 0 := (hr_pos y).ne'
    dsimp only [id]; field_simp [hrne]; nlinarith [hr2]
  let V : ℕ → ℝ → ℝ := fun n y ↦ ((n : ℝ) + 1) * (1 - Real.exp (-r y / ((n : ℝ) + 1)))
  have hV_exp_le (n : ℕ) : ∫ ω, V n (ω t) ∂P x ≤ r x + C * (t : ℝ) := by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hV_c2 : ContDiff ℝ 2 (V n) :=
      contDiff_const.mul (contDiff_const.sub ((hr_c2.neg.div_const R).exp))
    have hV_d1 (y : ℝ) : HasDerivAt (V n) (Real.exp (-r y / R) * (y / r y)) y := by
      have h1 : HasDerivAt (fun z ↦ -r z / R) (-(y / r y) / R) y := (hr_d1 y).neg.div_const R
      refine (((hasDerivAt_const y (1 : ℝ)).sub h1.exp).const_mul R).congr_deriv ?_
      field_simp [hR.ne']; ring
    have hV_d2 (y : ℝ) : HasDerivAt (fun z ↦ Real.exp (-r z / R) * (z / r z))
        (Real.exp (-r y / R) * (1 / r y ^ 3 - (y / r y) ^ 2 / R)) y :=
      ((((hr_d1 y).neg.div_const R).exp).mul (hr_d2 y)).congr_deriv (by
        dsimp only [Pi.neg_apply]; rw [neg_div]; ring)
    have hderiv1 : deriv (V n) = fun y ↦ Real.exp (-r y / R) * (y / r y) :=
      funext fun y ↦ (hV_d1 y).deriv
    have hderiv2 (y : ℝ) : deriv (deriv (V n)) y =
        Real.exp (-r y / R) * (1 / r y ^ 3 - (y / r y) ^ 2 / R) := by
      rw [hderiv1]; exact (hV_d2 y).deriv
    have hLV_eq (y : ℝ) : diffusionGenerator b a (V n) y =
        Real.exp (-r y / R) *
          (b y * (y / r y) + (1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R)) := by
      rw [diffusionGenerator_apply, hderiv2, hderiv1]; ring
    have hV_bdd (y : ℝ) : |V n y| ≤ R := by
      have h0 : 0 ≤ V n y := mul_nonneg hR.le (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos y).le)
          hR.le)))
      rw [abs_of_nonneg h0]; nlinarith [Real.exp_pos (-r y / R)]
    have hV_le_r (y : ℝ) : V n y ≤ r y := by
      dsimp [V]
      have h1 := Real.add_one_le_exp (-r y / R)
      have hneg : -r y / R = -(r y / R) := neg_div R (r y)
      calc R * (1 - Real.exp (-r y / R)) ≤ R * (r y / R) :=
            mul_le_mul_of_nonneg_left (by linarith [h1, hneg]) hR.le
        _ = r y := by field_simp [hR.ne']
    have ha_le (y : ℝ) : a y ≤ M ^ 2 := by
      dsimp [a]; rw [← sq_abs (σ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ_bd y).2 2
    have hy_r (y : ℝ) : |y| ≤ r y := by
      calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ r y := Real.sqrt_le_sqrt (by linarith)
    have hy_div_le (y : ℝ) : |y / r y| ≤ 1 := by
      rw [abs_div, abs_of_pos (hr_pos y), div_le_one (hr_pos y)]; exact hy_r y
    have hexp_le1 (y : ℝ) : Real.exp (-r y / R) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos y).le) hR.le)
    have hLV_le (y : ℝ) : diffusionGenerator b a (V n) y ≤ C := by
      rw [hLV_eq]
      have hterm1 : b y * (y / r y) ≤ MbA := by
        by_cases hy : |y| ≤ A
        · calc b y * (y / r y) ≤ |b y * (y / r y)| := le_abs_self _
            _ = |b y| * |y / r y| := abs_mul _ _
            _ ≤ MbA * 1 := mul_le_mul (hMbA y hy) (hy_div_le y) (abs_nonneg _) hMbA_nn
            _ = MbA := mul_one _
        · push Not at hy
          have hdz := hdiss y hy.le
          have hsign : y / r y = Real.sign y * (|y| / r y) := by
            rcases lt_trichotomy y 0 with hlt | rfl | hgt
            · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
            · simp
            · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
          have hba : b y * Real.sign y ≤ 0 := by
            have h1 : b y / a y * Real.sign y ≤ 0 := hdz.trans (by linarith)
            have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (h.a_pos y).le
            have h3 : b y / a y * Real.sign y * a y = b y * Real.sign y := by
              have hane : a y ≠ 0 := (h.a_pos y).ne'
              field_simp [hane]
            linarith
          rw [show b y * (y / r y) = (b y * Real.sign y) * (|y| / r y) by rw [hsign]; ring]
          exact (mul_nonpos_of_nonpos_of_nonneg hba (div_nonneg (abs_nonneg _) (hr_pos y).le)).trans
            hMbA_nn
      have hterm2 :
          (1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R) ≤ (1 / 2 : ℝ) * M ^ 2 := by
        have hbr : 1 / r y ^ 3 - (y / r y) ^ 2 / R ≤ 1 := by
          have h1 : 1 / r y ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (hr_ge_one y)) (by positivity)
          linarith [div_nonneg (sq_nonneg (y / r y)) hR.le]
        calc (1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R)
            ≤ (1 / 2 : ℝ) * a y * 1 := mul_le_mul_of_nonneg_left hbr (by positivity)
          _ ≤ (1 / 2 : ℝ) * M ^ 2 := by linarith [ha_le y]
      calc Real.exp (-r y / R) *
              (b y * (y / r y) + (1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R))
          ≤ Real.exp (-r y / R) * C :=
            mul_le_mul_of_nonneg_left (by dsimp [C]; linarith [hterm1, hterm2]) (Real.exp_pos _).le
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hexp_le1 y) hC0
        _ = C := one_mul C
    have hLV_bdd : ∃ ML, ∀ y, |diffusionGenerator b a (V n) y| ≤ ML := by
      refine ⟨Cb * (1 + R) + (1 / 2 : ℝ) * M ^ 2 * 2, fun y ↦ ?_⟩
      rw [hLV_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hr_exp : Real.exp (-r y / R) * r y ≤ R := by
        have h2 : r y / R ≤ Real.exp (r y / R) := by linarith [Real.add_one_le_exp (r y / R)]
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-r y / R)).le
        rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero] at h3
        rw [show Real.exp (-r y / R) * r y = R * (Real.exp (-(r y / R)) * (r y / R)) by
          rw [← neg_div]; field_simp [hR.ne']]
        nlinarith [h3, hR]
      have hb_term : Real.exp (-r y / R) * |b y * (y / r y)| ≤ Cb * (1 + R) := by
        rw [abs_mul]
        calc Real.exp (-r y / R) * (|b y| * |y / r y|)
            ≤ Real.exp (-r y / R) * (Cb * (1 + |y|) * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (hCb y) (hy_div_le y) (abs_nonneg _) (by positivity))
                (Real.exp_pos _).le
          _ ≤ Real.exp (-r y / R) * (Cb * (1 + r y)) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith [hy_r y]) hCb0) (Real.exp_pos _).le
          _ = Cb * (Real.exp (-r y / R) + Real.exp (-r y / R) * r y) := by ring
          _ ≤ Cb * (1 + R) := mul_le_mul_of_nonneg_left (by linarith [hexp_le1 y, hr_exp]) hCb0
      have hbr_abs : |1 / r y ^ 3 - (y / r y) ^ 2 / R| ≤ 2 := by
        have h1 : 0 ≤ 1 / r y ^ 3 := by positivity
        have h2 : 1 / r y ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (hr_ge_one y)) (by positivity)
        have h3 : 0 ≤ (y / r y) ^ 2 / R := div_nonneg (sq_nonneg _) hR.le
        have h4 : (y / r y) ^ 2 / R ≤ 1 :=
          div_le_one_of_le₀ ((by rw [← sq_abs]; nlinarith [hy_div_le y, abs_nonneg (y / r y)] :
            (y / r y) ^ 2 ≤ 1).trans hR1) hR.le
        rw [abs_le]; constructor <;> linarith
      have ha_term : Real.exp (-r y / R) *
          |(1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R)| ≤ (1 / 2 : ℝ) * M ^ 2 * 2 := by
        calc Real.exp (-r y / R) * |(1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R)|
            ≤ 1 * ((1 / 2 : ℝ) * a y * |1 / r y ^ 3 - (y / r y) ^ 2 / R|) := by
              refine mul_le_mul (hexp_le1 y) ?_ (abs_nonneg _) zero_le_one
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * a y)]
          _ ≤ (1 / 2 : ℝ) * M ^ 2 * 2 := by
              rw [one_mul]; exact mul_le_mul (by linarith [ha_le y]) hbr_abs (abs_nonneg _)
                (by positivity)
      calc Real.exp (-r y / R) *
              |b y * (y / r y) + (1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R)|
          ≤ Real.exp (-r y / R) * |b y * (y / r y)| +
              Real.exp (-r y / R) * |(1 / 2 : ℝ) * a y * (1 / r y ^ 3 - (y / r y) ^ 2 / R)| := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
        _ ≤ Cb * (1 + R) + (1 / 2 : ℝ) * M ^ 2 * 2 := add_le_add hb_term ha_term
    have hLV_cont : Continuous (diffusionGenerator b a (V n)) := by
      rw [funext hLV_eq]
      have h1 : Continuous (fun y ↦ Real.exp (-r y / R)) :=
        Real.continuous_exp.comp (hr_cont.neg.div_const R)
      have h2 : Continuous (fun y ↦ y / r y) := continuous_id.div hr_cont fun y ↦ (hr_pos y).ne'
      have h3 : Continuous (fun y ↦ 1 / r y ^ 3) :=
        continuous_const.div (hr_cont.pow 3) fun y ↦ pow_ne_zero 3 (hr_pos y).ne'
      exact h1.mul ((h.continuous_b.mul h2).add
        ((continuous_const.mul h.continuous_a).mul (h3.sub ((h2.pow 2).div_const R))))
    have hmart := hP.2 x (V n) (diffusionGenerator b a (V n))
      (hasFellerGen_diffusionGenerator_ergodic h hV_c2) hLV_cont ⟨R, hV_bdd⟩ hLV_bdd
    have hmean0 : ∫ ω, (V n (ω t) - V n (ω 0) -
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (V n) (ω s.toNNReal)) ∂P x = 0 := by
      have hset := hmart.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) (s := univ) MeasurableSet.univ
      simpa using hset.symm
    obtain ⟨ML, hML⟩ := hLV_bdd
    have hVt_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ V n (ω t)) (P x) :=
      Integrable.of_bound
        (hV_c2.continuous.comp (continuous_eval_const t)).measurable.aestronglyMeasurable
        R (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hV_bdd _))
    have hV0_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ V n (ω 0)) (P x) :=
      Integrable.of_bound
        (hV_c2.continuous.comp (continuous_eval_const 0)).measurable.aestronglyMeasurable
        R (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hV_bdd _))
    have hI_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (V n) (ω s.toNNReal)) :=
      measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg)
        (hLV_cont.measurable.comp (continuous_eval.measurable.comp
          (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))
    have hI_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (V n) (ω s.toNNReal)) (P x) :=
      Integrable.of_bound hI_meas.aestronglyMeasurable (ML * (t : ℝ)) (.of_forall fun ω ↦
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s ↦ diffusionGenerator b a (V n) (ω s.toNNReal))
          (a := (0 : ℝ)) (b := (t : ℝ)) (C := ML)
          (fun s _ ↦ (Real.norm_eq_abs _).trans_le (hML _))).trans_eq
          (by rw [sub_zero, abs_of_nonneg t.coe_nonneg]))
    have hVt0_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ V n (ω t) - V n (ω 0)) (P x) :=
      hVt_int.sub hV0_int
    rw [integral_sub hVt0_int hI_int, integral_sub hVt_int hV0_int] at hmean0
    have hE0 : ∫ ω, V n (ω 0) ∂P x = V n x := by
      rw [integral_congr_ae ((hP.ae_eval_zero_eq x).mono fun _ hω ↦ congrArg (V n) hω),
        integral_const, probReal_univ, one_smul]
    have hEI : ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (V n) (ω s.toNNReal)) ∂P x ≤
        C * (t : ℝ) := by
      have hpt (ω : C(ℝ≥0, ℝ)) :
          (∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (V n) (ω s.toNNReal)) ≤ C * (t : ℝ) := by
        rw [show C * (t : ℝ) = ∫ _ in (0 : ℝ)..(t : ℝ), C by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]]
        exact intervalIntegral.integral_mono_on t.coe_nonneg
          ((hLV_cont.comp (ω.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
          intervalIntegrable_const fun _ _ ↦ hLV_le _
      exact (integral_mono hI_int (integrable_const _) hpt).trans_eq (by simp)
    linarith [hV_le_r x]
  have hV_lim (y : ℝ) : Tendsto (fun n : ℕ ↦ V n y) atTop (𝓝 (r y)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-r y * s)) (r y) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -r y * s) (-r y) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-r y)
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp).congr_deriv (by simp)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        .of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    refine (hd.comp hinv).congr fun n ↦ ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero, div_inv_eq_mul]
    dsimp [V]; rw [mul_zero, Real.exp_zero, sub_self, sub_zero, mul_comm, div_eq_mul_inv]
  have hV_nn (n : ℕ) (y : ℝ) : 0 ≤ V n y :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr_pos y).le) (by positivity))))
  have hV_cont (n : ℕ) : Continuous (V n) :=
    continuous_const.mul (continuous_const.sub
      (Real.continuous_exp.comp (hr_cont.neg.div_const ((n : ℝ) + 1))))
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (r (ω t)) ∂P x ≤ ENNReal.ofReal (r x + C * (t : ℝ)) := by
    have hliminf : ∀ ω : C(ℝ≥0, ℝ),
        ENNReal.ofReal (r (ω t)) = liminf (fun n ↦ ENNReal.ofReal (V n (ω t))) atTop := fun ω ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp (hV_lim (ω t))).liminf_eq.symm
    simp_rw [hliminf]
    refine (lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
      ((hV_cont n).comp (continuous_eval_const t)).measurable).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    have hV_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ V n (ω t)) (P x) :=
      Integrable.of_bound
        ((hV_cont n).comp (continuous_eval_const t)).measurable.aestronglyMeasurable
        ((n : ℝ) + 1) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hV_nn n _)]
          dsimp [V]; nlinarith [Real.exp_pos (-r (ω t) / ((n : ℝ) + 1))])
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hV_int (.of_forall fun ω ↦ hV_nn n (ω t))]
    exact ENNReal.ofReal_le_ofReal (hV_exp_le n)
  have hr_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ r (ω t)) (P x) := by
    refine ⟨(hr_cont.comp (continuous_eval_const t)).measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    rw [show (fun ω : C(ℝ≥0, ℝ) ↦ ‖r (ω t)‖ₑ) = fun ω ↦ ENNReal.ofReal (r (ω t)) from
      funext fun ω ↦ Real.eNorm_eq_ofReal (hr_pos _).le]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hr_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hr_int (.of_forall fun ω ↦ (hr_pos _).le)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hr_pos x).le
    (mul_nonneg hC0 t.coe_nonneg))).mp hlint_le

/-- Smooth compactly supported cutoff approximation of any `f ∈ C^2_b(ℝ)` with uniform linear-growth
generator bounds and pointwise stabilization of `f_n` and `L f_n`. -/
private lemma exists_cutoff_approx_ergodic {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsContDiffTwoBounded f) :
    ∃ (fn : ℕ → ℝ → ℝ) (M₀ Kfn : ℝ), 0 ≤ M₀ ∧ 0 ≤ Kfn ∧
      (∀ y, |f y| ≤ M₀) ∧
      (∀ y, |diffusionGenerator b (fun z ↦ σ z ^ 2) f y| ≤ Kfn * Real.sqrt (1 + y ^ 2)) ∧
      Continuous (diffusionGenerator b (fun z ↦ σ z ^ 2) f) ∧
      (∀ n, ContDiff ℝ 2 (fn n) ∧ (∀ y, |fn n y| ≤ M₀) ∧
        Continuous (diffusionGenerator b (fun z ↦ σ z ^ 2) (fn n)) ∧
        (∃ K, ∀ y, |diffusionGenerator b (fun z ↦ σ z ^ 2) (fn n) y| ≤ K) ∧
        (∀ y, |diffusionGenerator b (fun z ↦ σ z ^ 2) (fn n) y| ≤
          Kfn * Real.sqrt (1 + y ^ 2))) ∧
      (∀ y, ∀ᶠ n : ℕ in atTop, fn n y = f y) ∧
      (∀ y, ∀ᶠ n : ℕ in atTop,
        diffusionGenerator b (fun z ↦ σ z ^ 2) (fn n) y =
          diffusionGenerator b (fun z ↦ σ z ^ 2) f y) := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  obtain ⟨m, M, hm, _, hσ_bd⟩ := h.vol_bounds
  obtain ⟨Cb, hCb0, hCb⟩ := linear_growth_b h
  have hha_le (y : ℝ) : a y ≤ M ^ 2 := by
    dsimp [a]; rw [← sq_abs (σ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ_bd y).2 2
  obtain ⟨hf_c2, ⟨M₀, hM₀⟩, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := isContDiffTwoBounded_iff.mp hf
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hdf_cont : Continuous (deriv f) := hf_c2.continuous_deriv one_le_two
  have hd2f_cont : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f from hf_c2)).2.2
      |>.continuous_deriv le_rfl
  have hLf_cont : Continuous (diffusionGenerator b a f) := by
    rw [show diffusionGenerator b a f = fun y ↦ b y * deriv f y + (1 / 2 : ℝ) * a y *
        deriv (deriv f) y from funext (diffusionGenerator_apply b a f)]
    exact (h.continuous_b.mul hdf_cont).add ((continuous_const.mul h.continuous_a).mul hd2f_cont)
  set KL : ℝ := 2 * Cb * M₁ + (1 / 2 : ℝ) * M ^ 2 * M₂
  have hKL0 : 0 ≤ KL := by positivity
  have hLf_growth (y : ℝ) : |diffusionGenerator b a f y| ≤ KL * Real.sqrt (1 + y ^ 2) := by
    rw [diffusionGenerator_apply]
    have hr1 : 1 ≤ Real.sqrt (1 + y ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hyr : |y| ≤ Real.sqrt (1 + y ^ 2) := by
      calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by linarith)
    calc |b y * deriv f y + (1 / 2 : ℝ) * a y * deriv (deriv f) y|
        ≤ |b y| * |deriv f y| + (1 / 2 : ℝ) * a y * |deriv (deriv f) y| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * a y)]
      _ ≤ Cb * (1 + |y|) * M₁ + (1 / 2 : ℝ) * M ^ 2 * M₂ :=
          add_le_add (mul_le_mul (hCb y) (hM₁ y) (abs_nonneg _) (by positivity))
            (mul_le_mul (by linarith [hha_le y]) (hM₂ y) (abs_nonneg _) (by positivity))
      _ ≤ KL * Real.sqrt (1 + y ^ 2) := by
          have hc1 : 0 ≤ Cb * M₁ := mul_nonneg hCb0 hM₁0
          have hc2 : 0 ≤ (1 / 2 : ℝ) * M ^ 2 * M₂ := by positivity
          dsimp [KL]; nlinarith [hc1, hc2, hr1, hyr]
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hχ_c2 : ContDiff ℝ 2 (bump : ℝ → ℝ) := bump.contDiff (n := 2)
  have hχ_bdd : ∀ y, |bump y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg bump.nonneg]; exact bump.le_one
  have hχ_d1_cont : Continuous (deriv (bump : ℝ → ℝ)) := hχ_c2.continuous_deriv one_le_two
  have hχ_d2_cont : Continuous (deriv (deriv (bump : ℝ → ℝ))) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (bump : ℝ → ℝ) from
      hχ_c2)).2.2.continuous_deriv le_rfl
  have hχ_supp (y : ℝ) (hy : 2 < |y|) : bump y = 0 :=
    bump.zero_of_le_dist (by simpa [Real.dist_eq] using hy.le)
  have hχ_d1_supp (y : ℝ) (hy : 2 < |y|) : deriv (bump : ℝ → ℝ) y = 0 := by
    have hEq : (bump : ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      exact hχ_supp z hz
    rw [hEq.deriv_eq]; simp
  have hχ_d2_supp (y : ℝ) (hy : 2 < |y|) : deriv (deriv (bump : ℝ → ℝ)) y = 0 := by
    have hEq : deriv (bump : ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      exact hχ_d1_supp z hz
    rw [hEq.deriv_eq]; simp
  obtain ⟨B₁_raw, hB₁_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ_d1_cont.continuousOn (s := Icc (-2) 2))
  obtain ⟨B₂_raw, hB₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ_d2_cont.continuousOn (s := Icc (-2) 2))
  set B₁ := max B₁_raw 0; set B₂ := max B₂_raw 0
  have hB₁0 : 0 ≤ B₁ := le_max_right _ _
  have hB₂0 : 0 ≤ B₂ := le_max_right _ _
  have hB₁ (y : ℝ) : |deriv (bump : ℝ → ℝ) y| ≤ B₁ := by
    by_cases hy : 2 < |y|
    · rw [hχ_d1_supp y hy, abs_zero]; exact hB₁0
    · push Not at hy
      exact (show |deriv (bump : ℝ → ℝ) y| ≤ B₁_raw by
        simpa [Real.norm_eq_abs] using hB₁_raw y (abs_le.mp hy)).trans (le_max_left _ _)
  have hB₂ (y : ℝ) : |deriv (deriv (bump : ℝ → ℝ)) y| ≤ B₂ := by
    by_cases hy : 2 < |y|
    · rw [hχ_d2_supp y hy, abs_zero]; exact hB₂0
    · push Not at hy
      exact (show |deriv (deriv (bump : ℝ → ℝ)) y| ≤ B₂_raw by
        simpa [Real.norm_eq_abs] using hB₂_raw y (abs_le.mp hy)).trans (le_max_left _ _)
  let fn : ℕ → ℝ → ℝ := fun n y ↦ f y * bump (y / ((n : ℝ) + 1))
  set Kfn : ℝ := KL + 2 * Cb * M₀ * B₁ + M ^ 2 * (M₁ * B₁ + (1 / 2 : ℝ) * M₀ * B₂)
  have hKfn0 : 0 ≤ Kfn := by positivity
  have hKL_le : KL ≤ Kfn := by
    dsimp [Kfn]
    have h1 : 0 ≤ 2 * Cb * M₀ * B₁ := by positivity
    have h2 : 0 ≤ M ^ 2 * (M₁ * B₁ + (1 / 2 : ℝ) * M₀ * B₂) := by positivity
    linarith
  refine ⟨fn, M₀, Kfn, hM₀0, hKfn0, hM₀,
    fun y ↦ (hLf_growth y).trans (mul_le_mul_of_nonneg_right hKL_le (Real.sqrt_nonneg _)),
    hLf_cont, fun n ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hR1 : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfn_c2 : ContDiff ℝ 2 (fn n) := hf_c2.mul (hχ_c2.comp (contDiff_id.div_const R))
    have hfn_supp (y : ℝ) (hy : 2 * R < |y|) : fn n y = 0 := by
      dsimp [fn]
      have hgt : 2 < |y / R| := by rw [abs_div, abs_of_pos hR]; exact (lt_div_iff₀ hR).mpr hy
      rw [hχ_supp _ hgt, mul_zero]
    have hLfn_supp (y : ℝ) (hy : 2 * R < |y|) : diffusionGenerator b a (fn n) y = 0 := by
      have hEq : fn n =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact hfn_supp z hz
      have hEq1 : deriv (fn n) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        have hz' : fn n =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz] with w hw
          exact hfn_supp w hw
        rw [hz'.deriv_eq]; simp
      rw [diffusionGenerator_apply, hEq.deriv_eq, hEq1.deriv_eq]; simp
    have hLfn_cont : Continuous (diffusionGenerator b a (fn n)) := by
      have hd1 : Continuous (deriv (fn n)) := hfn_c2.continuous_deriv one_le_two
      have hd2 : Continuous (deriv (deriv (fn n))) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fn n) from
          hfn_c2)).2.2.continuous_deriv le_rfl
      rw [show diffusionGenerator b a (fn n) = fun y ↦ b y * deriv (fn n) y +
          (1 / 2 : ℝ) * a y * deriv (deriv (fn n)) y from funext (diffusionGenerator_apply b a _)]
      exact (h.continuous_b.mul hd1).add ((continuous_const.mul h.continuous_a).mul hd2)
    have hfn_bdd (y : ℝ) : |fn n y| ≤ M₀ := by
      dsimp [fn]; rw [abs_mul]
      exact (mul_le_mul (hM₀ y) (hχ_bdd _) (abs_nonneg _) hM₀0).trans_eq (mul_one _)
    have hLfn_bdd : ∃ K, ∀ y, |diffusionGenerator b a (fn n) y| ≤ K := by
      obtain ⟨K_raw, hK_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hLfn_cont.continuousOn (s := Icc (-(2 * R)) (2 * R)))
      refine ⟨max K_raw 0, fun y ↦ ?_⟩
      by_cases hy : 2 * R < |y|
      · rw [hLfn_supp y hy, abs_zero]; exact le_max_right _ _
      · push Not at hy
        exact (show |diffusionGenerator b a (fn n) y| ≤ K_raw by
          simpa [Real.norm_eq_abs] using hK_raw y (abs_le.mp hy)).trans (le_max_left _ _)
    refine ⟨hfn_c2, hfn_bdd, hLfn_cont, hLfn_bdd, fun y ↦ ?_⟩
    have hr1 : 1 ≤ Real.sqrt (1 + y ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hyr : |y| ≤ Real.sqrt (1 + y ^ 2) := by
      calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ Real.sqrt (1 + y ^ 2) := Real.sqrt_le_sqrt (by linarith)
    let ψ : ℝ → ℝ := fun z ↦ bump (z / R)
    have hψ_d1 (z : ℝ) : HasDerivAt ψ (deriv (bump : ℝ → ℝ) (z / R) / R) z := by
      have h1 := (hχ_c2.differentiable two_ne_zero (z / R)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℝ ↦ w / R) (1 / R) z := (hasDerivAt_id z).div_const R
      have hc : HasDerivAt ψ
          (deriv (bump : ℝ → ℝ) (z / R) * (1 / R)) z :=
        HasDerivAt.comp (h₂ := (bump : ℝ → ℝ)) (h := fun w : ℝ ↦ w / R) z h1 h2
      exact hc.congr_deriv (mul_one_div _ _)
    have hψ_d2 (z : ℝ) : HasDerivAt (fun w ↦ deriv (bump : ℝ → ℝ) (w / R) / R)
        (deriv (deriv (bump : ℝ → ℝ)) (z / R) / R ^ 2) z := by
      have h1 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1)
        (bump : ℝ → ℝ) from hχ_c2)).2.2.differentiable one_ne_zero (z / R)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℝ ↦ w / R) (1 / R) z := (hasDerivAt_id z).div_const R
      have hc : HasDerivAt (fun w : ℝ ↦ deriv (bump : ℝ → ℝ) (w / R) / R)
          ((deriv (deriv (bump : ℝ → ℝ)) (z / R) * (1 / R)) / R) z :=
        (HasDerivAt.comp (h₂ := deriv (bump : ℝ → ℝ)) (h := fun w : ℝ ↦ w / R) z h1 h2).div_const R
      exact hc.congr_deriv (by rw [mul_one_div, div_div, sq])
    have hfn_d1 (z : ℝ) : HasDerivAt (fn n)
        (deriv f z * ψ z + f z * (deriv (bump : ℝ → ℝ) (z / R) / R)) z :=
      (hf_c2.differentiable two_ne_zero z).hasDerivAt.mul (hψ_d1 z)
    have hfn_deriv1 : deriv (fn n) = fun z ↦
        deriv f z * ψ z + f z * (deriv (bump : ℝ → ℝ) (z / R) / R) :=
      funext fun z ↦ (hfn_d1 z).deriv
    have hfn_d2 : HasDerivAt (deriv (fn n))
        ((deriv (deriv f) y * ψ y + deriv f y * (deriv (bump : ℝ → ℝ) (y / R) / R)) +
          (deriv f y * (deriv (bump : ℝ → ℝ) (y / R) / R) +
            f y * (deriv (deriv (bump : ℝ → ℝ)) (y / R) / R ^ 2))) y := by
      rw [hfn_deriv1]
      have hd2f : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
        ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f from
          hf_c2)).2.2.differentiable one_ne_zero y).hasDerivAt
      exact (hd2f.mul (hψ_d1 y)).add ((hf_c2.differentiable two_ne_zero y).hasDerivAt.mul (hψ_d2 y))
    have hL_eq : diffusionGenerator b a (fn n) y =
        diffusionGenerator b a f y * ψ y +
          b y * f y * (deriv (bump : ℝ → ℝ) (y / R) / R) +
          a y * deriv f y * (deriv (bump : ℝ → ℝ) (y / R) / R) +
          (1 / 2 : ℝ) * a y * f y * (deriv (deriv (bump : ℝ → ℝ)) (y / R) / R ^ 2) := by
      rw [diffusionGenerator_apply, diffusionGenerator_apply, hfn_d2.deriv, hfn_deriv1]; ring
    have hd1_le : |deriv (bump : ℝ → ℝ) (y / R) / R| ≤ B₁ := by
      rw [abs_div, abs_of_pos hR]; exact (div_le_self (abs_nonneg _) hR1).trans (hB₁ _)
    have hd2_le : |deriv (deriv (bump : ℝ → ℝ)) (y / R) / R ^ 2| ≤ B₂ := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hR)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ hR1)).trans (hB₂ _)
    have ht1 : |diffusionGenerator b a f y * ψ y| ≤ KL * Real.sqrt (1 + y ^ 2) := by
      rw [abs_mul]
      exact (mul_le_mul (hLf_growth y) (hχ_bdd _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have ht2 : |b y * f y * (deriv (bump : ℝ → ℝ) (y / R) / R)| ≤
        2 * Cb * M₀ * B₁ * Real.sqrt (1 + y ^ 2) := by
      rw [abs_mul, abs_mul]
      have hb_r : |b y| ≤ 2 * Cb * Real.sqrt (1 + y ^ 2) := by
        have := hCb y; nlinarith [hCb0, hr1, hyr]
      calc |b y| * |f y| * |deriv (bump : ℝ → ℝ) (y / R) / R|
          ≤ (2 * Cb * Real.sqrt (1 + y ^ 2)) * M₀ * B₁ :=
            mul_le_mul (mul_le_mul hb_r (hM₀ y) (abs_nonneg _) (by positivity))
              hd1_le (abs_nonneg _) (by positivity)
        _ = 2 * Cb * M₀ * B₁ * Real.sqrt (1 + y ^ 2) := by ring
    have ht3 : |a y * deriv f y * (deriv (bump : ℝ → ℝ) (y / R) / R)| ≤
        M ^ 2 * M₁ * B₁ * Real.sqrt (1 + y ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (h.a_pos y)]
      have hbase : a y * |deriv f y| * |deriv (bump : ℝ → ℝ) (y / R) / R| ≤ M ^ 2 * M₁ * B₁ :=
        mul_le_mul (mul_le_mul (hha_le y) (hM₁ y) (abs_nonneg _) (sq_nonneg M))
          hd1_le (abs_nonneg _) (by positivity)
      have hc : 0 ≤ M ^ 2 * M₁ * B₁ := by positivity
      nlinarith [hr1, hc]
    have ht4 : |(1 / 2 : ℝ) * a y * f y * (deriv (deriv (bump : ℝ → ℝ)) (y / R) / R ^ 2)| ≤
        (1 / 2 : ℝ) * M ^ 2 * M₀ * B₂ * Real.sqrt (1 + y ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * a y)]
      have hbase : (1 / 2 : ℝ) * a y * |f y| * |deriv (deriv (bump : ℝ → ℝ)) (y / R) / R ^ 2| ≤
          (1 / 2 : ℝ) * M ^ 2 * M₀ * B₂ :=
        mul_le_mul (mul_le_mul (by linarith [hha_le y]) (hM₀ y) (abs_nonneg _) (by positivity))
          hd2_le (abs_nonneg _) (by positivity)
      have hc : 0 ≤ (1 / 2 : ℝ) * M ^ 2 * M₀ * B₂ := by positivity
      nlinarith [hr1, hc]
    rw [hL_eq]
    have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
      fun x₁ x₂ x₃ x₄ ↦ by
        have h1 := abs_add_le (x₁ + x₂ + x₃) x₄
        have h2 := abs_add_le (x₁ + x₂) x₃
        have h3 := abs_add_le x₁ x₂
        linarith
    exact (htri _ _ _ _).trans (by dsimp only [Kfn]; linarith [ht1, ht2, ht3, ht4])
  · obtain ⟨N, hN⟩ := exists_nat_gt |y|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle1 : |y / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
        div_le_one (by positivity : 0 < (n : ℝ) + 1)]
      linarith [(Nat.cast_le (α := ℝ)).mpr hn]
    have hmem : y / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) bump.rIn := by
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact hle1
    dsimp [fn]; rw [bump.one_of_mem_closedBall hmem, mul_one]
  · obtain ⟨N, hN⟩ := exists_nat_gt |y|
    filter_upwards [eventually_ge_atTop N] with n hn
    set R : ℝ := (n : ℝ) + 1
    have hlt : |y| < R := by linarith [(Nat.cast_le (α := ℝ)).mpr hn]
    have hEq : fn n =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with z hz
      have hle1 : |z / R| ≤ 1 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < R), div_le_one (by positivity : 0 < R)]
        exact hz.le
      have hmem : z / R ∈ Metric.closedBall (0 : ℝ) bump.rIn := by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hle1
      dsimp [fn]; rw [bump.one_of_mem_closedBall hmem, mul_one]
    have hEq1 : deriv (fn n) =ᶠ[𝓝 y] deriv f := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with z hz
      have hz' : fn n =ᶠ[𝓝 z] f := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with w hw
        have hle1 : |w / R| ≤ 1 := by
          rw [abs_div, abs_of_pos (by positivity : 0 < R), div_le_one (by positivity : 0 < R)]
          exact hw.le
        have hmem : w / R ∈ Metric.closedBall (0 : ℝ) bump.rIn := by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          exact hle1
        dsimp [fn]; rw [bump.one_of_mem_closedBall hmem, mul_one]
      exact hz'.deriv_eq
    rw [diffusionGenerator_apply, diffusionGenerator_apply, hEq.deriv_eq, hEq1.deriv_eq]

/-- For every ergodic diffusion coefficient pair `(b, σ)` and starting point `x : ℝ`,
`ergodicDiffusionPathLaw b σ x` solves the `(diffusionGenerator b (σ^2), IsContDiffTwoBounded)`
martingale problem on `pathFiltration ℝ`. -/
theorem isMartingaleProblemSolution_ergodicDiffusionPathLaw {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) (x : ℝ) :
    IsMartingaleProblemSolution (diffusionGenerator b (fun y ↦ σ y ^ 2))
      {f | IsContDiffTwoBounded f} (pathFiltration ℝ) (fun t ω ↦ ω t)
      (ergodicDiffusionPathLaw b σ x) := by
  let P := ergodicDiffusionPathLaw b σ
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  have hP := isFellerDiffusion_ergodicDiffusionPathLaw h
  have := hP.isProbabilityMeasure x
  obtain ⟨Clyap, hClyap0, hlyap⟩ := lyapunov_first_moment_ergodic h
  intro f hf
  have hf_c2 : ContDiff ℝ 2 f := (isContDiffTwoBounded_iff.mp hf).1
  obtain ⟨fn, M₀, Kfn, hM₀0, hKfn0, hM₀, hLf_growth, hLf_cont, hfn_props, hfn_ev, hLfn_ev⟩ :=
    exists_cutoff_approx_ergodic h hf
  have hfn_mart (n : ℕ) : Martingale (fun (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦
      fn n (ω t) - fn n (ω 0) -
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (fn n) (ω s.toNNReal))
      (pathFiltration ℝ) (P x) :=
    hP.2 x (fn n) (diffusionGenerator b a (fn n))
      (hasFellerGen_diffusionGenerator_ergodic h (hfn_props n).1)
      (hfn_props n).2.2.1 ⟨M₀, (hfn_props n).2.1⟩ (hfn_props n).2.2.2.1
  let dom : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    2 * M₀ + Kfn * ∫ s in (0 : ℝ)..(t : ℝ), Real.sqrt (1 + (ω s.toNNReal) ^ 2)
  have hdom_int (t : ℝ≥0) : Integrable (dom t) (P x) := by
    let μI : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
    have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
    have hcont_r : Continuous (fun p : C(ℝ≥0, ℝ) × ℝ ↦ Real.sqrt (1 + (p.1 p.2.toNNReal) ^ 2)) :=
      (continuous_const.add ((continuous_eval.comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd))).pow 2)).sqrt
    have hmeas_2d : Measurable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        ENNReal.ofReal (Real.sqrt (1 + (ω s.toNNReal) ^ 2))) :=
      ENNReal.measurable_ofReal.comp hcont_r.measurable
    have hlint : ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
        ENNReal.ofReal (Real.sqrt (1 + (ω s.toNNReal) ^ 2))) ∂P x < ⊤ := by
      rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
      have hbound : ∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
          (∫⁻ ω, ENNReal.ofReal (Real.sqrt (1 + (ω s.toNNReal) ^ 2)) ∂P x) ≤
          ∫⁻ _ in Ioc (0 : ℝ) (t : ℝ),
            ENNReal.ofReal (Real.sqrt (1 + x ^ 2) + Clyap * (t : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        obtain ⟨hint_s, hle_s⟩ := hlyap x s.toNNReal
        rw [← ofReal_integral_eq_lintegral_ofReal hint_s
          (.of_forall fun _ ↦ Real.sqrt_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (hle_s.trans ?_)
        have hs_le : (s.toNNReal : ℝ) ≤ (t : ℝ) := by
          rw [Real.coe_toNNReal s hs.1.le]; exact hs.2
        nlinarith [hClyap0]
      exact hbound.trans_lt ((setLIntegral_const _ _).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top))
    have hI_meas : Measurable (fun ω : C(ℝ≥0, ℝ) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), Real.sqrt (1 + (ω s.toNNReal) ^ 2)) :=
      measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg) hcont_r.measurable
    have hI_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), Real.sqrt (1 + (ω s.toNNReal) ^ 2)) (P x) := by
      refine ⟨hI_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∀ ω : C(ℝ≥0, ℝ),
          ‖∫ s in (0 : ℝ)..(t : ℝ), Real.sqrt (1 + (ω s.toNNReal) ^ 2)‖ₑ =
            ∫⁻ s in Ioc (0 : ℝ) (t : ℝ),
              ENNReal.ofReal (Real.sqrt (1 + (ω s.toNNReal) ^ 2)) := fun ω ↦ by
        rw [intervalIntegral.integral_of_le t.coe_nonneg]
        have hnn : ∀ s : ℝ, 0 ≤ Real.sqrt (1 + (ω s.toNNReal) ^ 2) := fun _ ↦ Real.sqrt_nonneg _
        have hint_ω : IntegrableOn (fun s : ℝ ↦ Real.sqrt (1 + (ω s.toNNReal) ^ 2))
            (Ioc 0 (t : ℝ)) :=
          ((hcont_r.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_Icc
            |>.mono_set Ioc_subset_Icc_self
        rw [Real.eNorm_eq_ofReal (integral_nonneg hnn),
          ofReal_integral_eq_lintegral_ofReal hint_ω (.of_forall hnn)]
      simpa only [heq] using hlint
    exact (integrable_const _).add (hI_int.const_mul Kfn)
  let M_f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦
    f (ω t) - f (ω 0) - ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a f (ω s.toNNReal)
  let M_fn : ℕ → ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun n t ω ↦
    fn n (ω t) - fn n (ω 0) - ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a (fn n) (ω s.toNNReal)
  have hM_f_adapted : StronglyAdapted (pathFiltration ℝ) M_f := fun t ↦ by
    have h1 : Measurable[pathFiltration ℝ t] (fun ω : C(ℝ≥0, ℝ) ↦ f (ω t)) :=
      hf_c2.continuous.measurable.comp (measurable_eval_pathFiltration t)
    have h2 : Measurable[pathFiltration ℝ t] (fun ω : C(ℝ≥0, ℝ) ↦ f (ω 0)) :=
      hf_c2.continuous.measurable.comp
        ((measurable_eval_pathFiltration 0).mono ((pathFiltration ℝ).mono bot_le) le_rfl)
    have h3 : Measurable[pathFiltration ℝ t] (fun ω : C(ℝ≥0, ℝ) ↦
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a f (ω s.toNNReal)) := by
      have hstop : (fun ω : C(ℝ≥0, ℝ) ↦
          ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a f (ω s.toNNReal)) =
          (fun γ : C(ℝ≥0, ℝ) ↦
            ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b a f (γ s.toNNReal)) ∘ pathStop t := by
        ext ω; simp only [Function.comp_apply]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le t.coe_nonneg] at hs
        have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        rw [pathStop_apply, min_eq_left hle]
      rw [hstop]
      have hmeas_u : Measurable (Function.uncurry
          (fun (γ : C(ℝ≥0, ℝ)) (s : ℝ) ↦ diffusionGenerator b a f (γ s.toNNReal))) :=
        hLf_cont.measurable.comp (continuous_eval.measurable.comp
          (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
      exact (measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg)
        hmeas_u).comp (measurable_pathStop_pathFiltration (S := ℝ) t)
    exact ((h1.sub h2).sub h3).stronglyMeasurable
  have hM_bound (g : ℝ → ℝ) (hg_bd : ∀ y, |g y| ≤ M₀)
      (hLg_bd : ∀ y, |diffusionGenerator b a g y| ≤ Kfn * Real.sqrt (1 + y ^ 2))
      (r : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
      ‖g (ω r) - g (ω 0) -
        ∫ u in (0 : ℝ)..(r : ℝ), diffusionGenerator b a g (ω u.toNNReal)‖ ≤ dom r ω := by
    dsimp only [dom]
    have hI_le : |∫ u in (0 : ℝ)..(r : ℝ), diffusionGenerator b a g (ω u.toNNReal)| ≤
        Kfn * ∫ u in (0 : ℝ)..(r : ℝ), Real.sqrt (1 + (ω u.toNNReal) ^ 2) := by
      rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le r.coe_nonneg,
        intervalIntegral.integral_of_le r.coe_nonneg, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) ?_ (.of_forall fun u ↦ ?_))
      · have hcont_dom : Continuous (fun u : ℝ ↦ Kfn * Real.sqrt (1 + (ω u.toNNReal) ^ 2)) :=
          continuous_const.mul ((continuous_const.add
            ((ω.continuous.comp continuous_real_toNNReal).pow 2)).sqrt)
        exact hcont_dom.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · dsimp only; rw [Real.norm_eq_abs]; exact hLg_bd _
    rw [Real.norm_eq_abs]
    have h1 := abs_sub (g (ω r) - g (ω 0))
      (∫ u in (0 : ℝ)..(r : ℝ), diffusionGenerator b a g (ω u.toNNReal))
    have h2 := abs_sub (g (ω r)) (g (ω 0))
    linarith [h1, h2, hg_bd (ω r), hg_bd (ω 0), hI_le]
  have hM_f_int (t : ℝ≥0) : Integrable (M_f t) (P x) :=
    (hdom_int t).mono' ((hM_f_adapted t).mono ((pathFiltration ℝ).le t)).aestronglyMeasurable
      (.of_forall fun ω ↦ hM_bound f hM₀ hLf_growth t ω)
  refine ⟨fun t ↦ .of_forall fun ω ↦
      (hLf_cont.comp (ω.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t,
    hM_f_adapted, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration ℝ).le s)
    (hM_f_int t) (fun E _ _ ↦ (hM_f_int s).integrableOn) (fun E hE _ ↦ ?_)
    ((hM_f_adapted s).aestronglyMeasurable)).symm
  have hlim (r : ℝ≥0) : Tendsto (fun n : ℕ ↦ ∫ ω in E, M_fn n r ω ∂P x) atTop
      (𝓝 (∫ ω in E, M_f r ω ∂P x)) := by
    refine tendsto_integral_of_dominated_convergence (dom r)
      (fun n ↦ (((hfn_mart n).1 r).mono ((pathFiltration ℝ).le r)).aestronglyMeasurable)
      (hdom_int r).integrableOn
      (fun n ↦ .of_forall fun ω ↦ hM_bound (fn n) (hfn_props n).2.1 (hfn_props n).2.2.2.2 r ω)
      (.of_forall fun ω ↦ ?_)
    dsimp [M_fn, M_f]
    refine ((tendsto_const_nhds.congr' ((hfn_ev (ω r)).mono fun _ h ↦ h.symm)).sub
      (tendsto_const_nhds.congr' ((hfn_ev (ω 0)).mono fun _ h ↦ h.symm))).sub ?_
    simp_rw [intervalIntegral.integral_of_le r.coe_nonneg]
    have hcont_dom : Continuous (fun u : ℝ ↦ Kfn * Real.sqrt (1 + (ω u.toNNReal) ^ 2)) :=
      continuous_const.mul ((continuous_const.add
        ((ω.continuous.comp continuous_real_toNNReal).pow 2)).sqrt)
    refine tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ Kfn * Real.sqrt (1 + (ω u.toNNReal) ^ 2))
      (fun n ↦ ((hfn_props n).2.2.1.comp
        (ω.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable)
      (hcont_dom.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun n ↦ .of_forall fun u ↦ (Real.norm_eq_abs _).trans_le ((hfn_props n).2.2.2.2 _))
      (.of_forall fun u ↦ tendsto_const_nhds.congr' ((hLfn_ev (ω u.toNNReal)).mono
        fun _ h ↦ h.symm))
  exact tendsto_nhds_unique (hlim s)
    ((hlim t).congr fun n ↦ ((hfn_mart n).setIntegral_eq hst hE).symm)

end SemigroupAndMartingaleProblem

end PaperLib.ProbabilityTheory
