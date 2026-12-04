module

public import PaperLib.Probability.Diffusion.MuckenhouptPoincare
public import PaperLib.Probability.Diffusion.FellerDiffusion
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Ergodic Diffusion Path Laws, Transition Semigroups, and Time Averages

This module bridges one-dimensional ergodic diffusion coefficients (`IsErgodicDiffusionCoeff`),
continuous-path Markov law families (`IsMarkovPathLawFamily`), Stroock–Varadhan martingale
solutions (`IsMartingaleProblemSolution`), Markov transition semigroups (`IsMarkovSemigroup`), and
invariant/reversible transition kernels on `ℝ` under standard Lean axioms:

1. **Diffusion transition kernel and stationary path law** (`diffusionPathTransitionKernel`,
   `stationaryDiffusionPathLaw`): one-dimensional coordinate-evaluation Markov kernel
   $\kappa_t(x, \cdot) = (P_x)_*(\omega \mapsto \omega_t)$ and stationary continuous-path law
   $\mathbb{P}_\pi = \pi \circ P$, with marginal invariance under $\kappa_t$-invariance of $\pi$.
2. **Centered additive time average** (`diffusionTimeAvg`): normalized additive functional
   $Z_t(f)(\omega) = t^{-1/2} \int_0^t \overline{f}(\omega_s)\,\mathrm{d}s$ with algebraic,
   measurability, uniform $L^\infty$, $L^p$, and zero-mean stationarity API, plus nonnegativity of
   `diffusionAsympVarSq` for ergodic coefficients.
3. **Reversible ergodic diffusion path families and counterexamples**
   (`IsReversibleDiffusionPathFamily`): bundled Markov path-law, $C^2_b$ martingale-problem,
   semigroup, and $\pi$-reversibility predicate with projection API and under standard Lean axioms
   non-examples (`constPathLaw`, zero-drift Brownian coefficients, and the zero path-law family).

## Main declarations

* `ProbabilityTheory.diffusionPathTransitionKernel`,
  `ProbabilityTheory.diffusionPathTransitionKernel_def`,
  `ProbabilityTheory.diffusionPathTransitionKernel_apply`,
  `ProbabilityTheory.diffusionPathTransitionKernel_zero`,
  `ProbabilityTheory.isMarkovKernel_diffusionPathTransitionKernel`.
* `ProbabilityTheory.stationaryDiffusionPathLaw`,
  `ProbabilityTheory.stationaryDiffusionPathLaw_def`,
  `ProbabilityTheory.stationaryDiffusionPathLaw_apply`,
  `ProbabilityTheory.isProbabilityMeasure_stationaryDiffusionPathLaw`,
  `ProbabilityTheory.IsErgodicDiffusionCoeff.isProbabilityMeasure_stationaryDiffusionPathLaw`,
  `ProbabilityTheory.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure`.
* `ProbabilityTheory.diffusionTimeAvg`, `ProbabilityTheory.diffusionTimeAvg_def`,
  `ProbabilityTheory.diffusionTimeAvg_apply`, `ProbabilityTheory.diffusionTimeAvg_zero_obs`,
  `ProbabilityTheory.diffusionTimeAvg_zero_time`, `ProbabilityTheory.diffusionTimeAvg_const`,
  `ProbabilityTheory.diffusionTimeAvg_sub`, `ProbabilityTheory.diffusionTimeAvg_smul`,
  `ProbabilityTheory.measurable_diffusionTimeAvg`,
  `ProbabilityTheory.aemeasurable_diffusionTimeAvg`, `ProbabilityTheory.abs_diffusionTimeAvg_le`,
  `ProbabilityTheory.memLp_diffusionTimeAvg`, `ProbabilityTheory.integral_diffusionTimeAvg_eq_zero`,
  `ProbabilityTheory.IsErgodicDiffusionCoeff.diffusionAsympVarSq_nonneg`.
* `ProbabilityTheory.IsReversibleDiffusionPathFamily`,
  `ProbabilityTheory.isReversibleDiffusionPathFamily_def`,
  `ProbabilityTheory.isReversibleDiffusionPathFamily_iff`,
  `ProbabilityTheory.not_isReversibleDiffusionPathFamily_constPathLaw`,
  `ProbabilityTheory.not_exists_isErgodic_for_zero_drift`,
  `ProbabilityTheory.not_isReversibleDiffusionPathFamily_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Diffusion transition kernel and stationary path law -/

section TransitionKernelAndStationaryLaw

/-- One-dimensional coordinate-evaluation transition kernel at time `t` associated with a
continuous-path law family `P : ℝ → Measure C(ℝ≥0, ℝ)`. For `0 ≤ t` and measurable `P`,
`diffusionPathTransitionKernel P t x = (P x).map (fun ω ↦ ω t.toNNReal)`; outside that regime it
defaults to `Kernel.id`. -/
noncomputable def diffusionPathTransitionKernel (P : ℝ → Measure C(ℝ≥0, ℝ)) (t : ℝ) :
    Kernel ℝ ℝ :=
  @dite _ (0 ≤ t ∧ Measurable P) (Classical.propDecidable _)
    (fun h ↦ Kernel.map (⟨P, h.2⟩ : Kernel ℝ C(ℝ≥0, ℝ))
      (fun ω : C(ℝ≥0, ℝ) ↦ ω t.toNNReal))
    (fun _ ↦ Kernel.id)

/-- Definitional unfolding of `ProbabilityTheory.diffusionPathTransitionKernel`. -/
lemma diffusionPathTransitionKernel_def (P : ℝ → Measure C(ℝ≥0, ℝ)) (t : ℝ) :
    diffusionPathTransitionKernel P t =
      @dite _ (0 ≤ t ∧ Measurable P) (Classical.propDecidable _)
        (fun h ↦ Kernel.map (⟨P, h.2⟩ : Kernel ℝ C(ℝ≥0, ℝ))
          (fun ω : C(ℝ≥0, ℝ) ↦ ω t.toNNReal))
        (fun _ ↦ Kernel.id) := rfl

/-- When `0 ≤ t` and `P` is measurable, `diffusionPathTransitionKernel P t` is the kernel
pushforward of `⟨P, hP⟩` under coordinate evaluation at `t.toNNReal`. -/
theorem diffusionPathTransitionKernel_eq_map {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : Measurable P)
    {t : ℝ} (ht : 0 ≤ t) :
    diffusionPathTransitionKernel P t =
      Kernel.map (⟨P, hP⟩ : Kernel ℝ C(ℝ≥0, ℝ)) (fun ω : C(ℝ≥0, ℝ) ↦ ω t.toNNReal) := by
  rw [diffusionPathTransitionKernel_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨ht, hP⟩ h

/-- Pointwise evaluation of `ProbabilityTheory.diffusionPathTransitionKernel` for `0 ≤ t` and
measurable `P`. -/
@[simp, grind =]
theorem diffusionPathTransitionKernel_apply {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : Measurable P)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    diffusionPathTransitionKernel P t x = (P x).map (fun ω : C(ℝ≥0, ℝ) ↦ ω t.toNNReal) := by
  rw [diffusionPathTransitionKernel_eq_map hP ht,
    Kernel.map_apply _ (ContinuousMap.measurable_eval t.toNNReal)]
  rfl

/-- Outside `0 ≤ t ∧ Measurable P`, `diffusionPathTransitionKernel P t` equals `Kernel.id`. -/
theorem diffusionPathTransitionKernel_of_not {P : ℝ → Measure C(ℝ≥0, ℝ)} {t : ℝ}
    (h : ¬ (0 ≤ t ∧ Measurable P)) :
    diffusionPathTransitionKernel P t = Kernel.id := by
  rw [diffusionPathTransitionKernel_def]
  split_ifs
  rfl

/-- At time `t = 0`, any family of probability measures concentrated at the initial point `ω 0 = x`
yields `diffusionPathTransitionKernel P 0 = Kernel.id`. -/
theorem diffusionPathTransitionKernel_zero_of_ae {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hprob : ∀ x, IsProbabilityMeasure (P x)) (hzero : ∀ x, ∀ᵐ ω ∂P x, ω 0 = x) :
    diffusionPathTransitionKernel P 0 = Kernel.id := by
  classical
  by_cases hPm : Measurable P
  · ext x s hs
    have hconst : (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) =ᵐ[P x] fun _ ↦ x := hzero x
    have hmap : (P x).map (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) = Measure.dirac x := by
      rw [Measure.map_congr hconst, Measure.map_const, (hprob x).measure_univ, one_smul]
    rw [diffusionPathTransitionKernel_apply hPm le_rfl x, Real.toNNReal_zero, hmap, Kernel.id_apply]
  · exact diffusionPathTransitionKernel_of_not fun h ↦ hPm h.2

/-- At time `t = 0`, a Markov path law family induces
`diffusionPathTransitionKernel P 0 = Kernel.id`. -/
theorem diffusionPathTransitionKernel_zero {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hP : IsMarkovPathLawFamily P) :
    diffusionPathTransitionKernel P 0 = Kernel.id :=
  diffusionPathTransitionKernel_zero_of_ae hP.isProbabilityMeasure hP.ae_eval_zero_eq

/-- Every probability-valued continuous-path law family induces a Markov transition kernel
`diffusionPathTransitionKernel P t` for all `t : ℝ`. -/
theorem isMarkovKernel_diffusionPathTransitionKernel {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hprob : ∀ x, IsProbabilityMeasure (P x)) (t : ℝ) :
    IsMarkovKernel (diffusionPathTransitionKernel P t) := by
  classical
  by_cases h : 0 ≤ t ∧ Measurable P
  · rw [diffusionPathTransitionKernel_eq_map h.2 h.1]
    have : IsMarkovKernel (⟨P, h.2⟩ : Kernel ℝ C(ℝ≥0, ℝ)) := ⟨hprob⟩
    exact Kernel.IsMarkovKernel.map _ (ContinuousMap.measurable_eval t.toNNReal)
  · rw [diffusionPathTransitionKernel_of_not h]; infer_instance

/-- Every Markov path law family induces a Markov kernel `diffusionPathTransitionKernel P t` for
all `t : ℝ`. -/
theorem IsMarkovPathLawFamily.isMarkovKernel_diffusionPathTransitionKernel
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsMarkovPathLawFamily P) (t : ℝ) :
    IsMarkovKernel (diffusionPathTransitionKernel P t) :=
  ProbabilityTheory.isMarkovKernel_diffusionPathTransitionKernel hP.isProbabilityMeasure t

/-- Canonical stationary continuous-path law `(diffusionInvariantMeasure b a).bind P` on
`C(ℝ≥0, ℝ)`. -/
noncomputable def stationaryDiffusionPathLaw (b a : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    Measure C(ℝ≥0, ℝ) :=
  (diffusionInvariantMeasure b a).bind P

/-- Definitional unfolding of `ProbabilityTheory.stationaryDiffusionPathLaw`. -/
lemma stationaryDiffusionPathLaw_def (b a : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    stationaryDiffusionPathLaw b a P = (diffusionInvariantMeasure b a).bind P := rfl

/-- Evaluation of `ProbabilityTheory.stationaryDiffusionPathLaw` on a measurable path event. -/
@[simp, grind =]
theorem stationaryDiffusionPathLaw_apply {b a : ℝ → ℝ} {P : ℝ → Measure C(ℝ≥0, ℝ)}
    (hP : AEMeasurable P (diffusionInvariantMeasure b a)) {s : Set C(ℝ≥0, ℝ)}
    (hs : MeasurableSet s) :
    stationaryDiffusionPathLaw b a P s =
      ∫⁻ x, P x s ∂(diffusionInvariantMeasure b a) :=
  Measure.bind_apply hs hP

/-- When `diffusionInvariantMeasure b a` is a probability measure and `P x` is a probability
measure for every `x` with `P` measurable w.r.t. `diffusionInvariantMeasure b a`,
`stationaryDiffusionPathLaw b a P` is a probability measure. -/
theorem isProbabilityMeasure_stationaryDiffusionPathLaw (b a : ℝ → ℝ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure (diffusionInvariantMeasure b a)]
    (hP : AEMeasurable P (diffusionInvariantMeasure b a))
    (hprob : ∀ x, IsProbabilityMeasure (P x)) :
    IsProbabilityMeasure (stationaryDiffusionPathLaw b a P) := by
  refine ⟨?_⟩
  rw [stationaryDiffusionPathLaw_apply hP MeasurableSet.univ]
  simp only [fun x ↦ (hprob x).measure_univ, lintegral_one, measure_univ]

/-- Under ergodic diffusion coefficients and a Markov path law family, the stationary diffusion
path law is a probability measure. -/
theorem IsErgodicDiffusionCoeff.isProbabilityMeasure_stationaryDiffusionPathLaw
    {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsMarkovPathLawFamily P) :
    IsProbabilityMeasure (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) := by
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  exact ProbabilityTheory.isProbabilityMeasure_stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2)
    hP.measurable.aemeasurable hP.isProbabilityMeasure

/-- If every transition kernel `diffusionPathTransitionKernel P t` (`t ≥ 0`) leaves
`diffusionInvariantMeasure b a` invariant, then every `t : ℝ≥0`-coordinate marginal of
`stationaryDiffusionPathLaw b a P` equals `diffusionInvariantMeasure b a`. -/
theorem stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure
    {b a : ℝ → ℝ} {P : ℝ → Measure C(ℝ≥0, ℝ)} (hPm : Measurable P)
    (hinv : ∀ t ≥ 0,
      (diffusionPathTransitionKernel P t).Invariant (diffusionInvariantMeasure b a))
    (t : ℝ≥0) :
    (stationaryDiffusionPathLaw b a P).map (fun ω : C(ℝ≥0, ℝ) ↦ ω t) =
      diffusionInvariantMeasure b a := by
  rw [stationaryDiffusionPathLaw_def, Measure.map_bind hPm.aemeasurable
    (ContinuousMap.measurable_eval t).aemeasurable]
  have hker : (fun x ↦ (P x).map (fun ω : C(ℝ≥0, ℝ) ↦ ω t)) =
      diffusionPathTransitionKernel P (t : ℝ) := by
    ext x s hs
    rw [diffusionPathTransitionKernel_apply hPm t.coe_nonneg x, Real.toNNReal_coe]
  rw [hker]
  exact (hinv (t : ℝ) t.coe_nonneg).def

/-- Real-time coordinate marginal invariance of `stationaryDiffusionPathLaw b a P` for all
`t : ℝ` (via `t.toNNReal`). -/
theorem stationaryDiffusionPathLaw_eval_real_eq_diffusionInvariantMeasure
    {b a : ℝ → ℝ} {P : ℝ → Measure C(ℝ≥0, ℝ)} (hPm : Measurable P)
    (hinv : ∀ t ≥ 0,
      (diffusionPathTransitionKernel P t).Invariant (diffusionInvariantMeasure b a))
    (t : ℝ) :
    (stationaryDiffusionPathLaw b a P).map (fun ω : C(ℝ≥0, ℝ) ↦ ω t.toNNReal) =
      diffusionInvariantMeasure b a :=
  stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure hPm hinv t.toNNReal

end TransitionKernelAndStationaryLaw

/-! ### 2. Normalized additive time averages and asymptotic variance -/

section DiffusionTimeAverage

/-- Normalized centered additive time average
$Z_t(f)(\omega) = t^{-1/2} \int_0^t \overline{f}(\omega_s)\,\mathrm{d}s$ on `C(ℝ≥0, ℝ)`. -/
noncomputable def diffusionTimeAvg (b a f : ℝ → ℝ) (t : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, diffusionCenteredObs b a f (ω s.toNNReal)

/-- Definitional unfolding of `ProbabilityTheory.diffusionTimeAvg`. -/
lemma diffusionTimeAvg_def (b a f : ℝ → ℝ) (t : ℝ) :
    diffusionTimeAvg b a f t = fun ω : C(ℝ≥0, ℝ) ↦
      (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, diffusionCenteredObs b a f (ω s.toNNReal) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionTimeAvg`. -/
@[grind =]
lemma diffusionTimeAvg_apply (b a f : ℝ → ℝ) (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    diffusionTimeAvg b a f t ω =
      (Real.sqrt t)⁻¹ * ∫ s in (0 : ℝ)..t, diffusionCenteredObs b a f (ω s.toNNReal) := rfl

/-- For the zero observable, `diffusionTimeAvg` vanishes identically. -/
@[simp]
lemma diffusionTimeAvg_zero_obs (b a : ℝ → ℝ) (t : ℝ) :
    diffusionTimeAvg b a 0 t = 0 := by
  ext ω; simp [diffusionTimeAvg_apply]

/-- For nonpositive time horizons `t ≤ 0`, `diffusionTimeAvg` vanishes identically. -/
lemma diffusionTimeAvg_of_nonpos (b a f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    diffusionTimeAvg b a f t = 0 := by
  ext ω; simp [diffusionTimeAvg_apply, Real.sqrt_eq_zero_of_nonpos ht]

/-- At horizon `t = 0`, `diffusionTimeAvg` vanishes identically. -/
@[simp]
lemma diffusionTimeAvg_zero_time (b a f : ℝ → ℝ) :
    diffusionTimeAvg b a f 0 = 0 :=
  diffusionTimeAvg_of_nonpos b a f le_rfl

/-- For any constant observable `fun _ ↦ c` under a probability invariant measure,
`diffusionCenteredObs` vanishes identically. -/
lemma diffusionCenteredObs_const (b a : ℝ → ℝ)
    [IsProbabilityMeasure (diffusionInvariantMeasure b a)] (c : ℝ) :
    diffusionCenteredObs b a (fun _ ↦ c) = 0 := by
  ext x; simp [diffusionCenteredObs_apply]

/-- For any constant observable under a probability invariant measure, `diffusionTimeAvg` vanishes
identically. -/
lemma diffusionTimeAvg_const (b a : ℝ → ℝ)
    [IsProbabilityMeasure (diffusionInvariantMeasure b a)] (c t : ℝ) :
    diffusionTimeAvg b a (fun _ ↦ c) t = 0 := by
  ext ω; simp [diffusionTimeAvg_apply, diffusionCenteredObs_const b a]

/-- Scalar homogeneity of `diffusionTimeAvg` in the observable `f`. -/
lemma diffusionTimeAvg_smul (b a : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    diffusionTimeAvg b a (c • f) t = c • diffusionTimeAvg b a f t := by
  ext ω
  have hcent : ∀ x, diffusionCenteredObs b a (c • f) x = c * diffusionCenteredObs b a f x := by
    intro x
    simp only [diffusionCenteredObs_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (fun y ↦ c * f y) = fun y ↦ c • f y from rfl, integral_smul, smul_eq_mul]
    ring
  simp only [diffusionTimeAvg_apply, hcent, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegrable_diffusionCenteredObs_eval {b a f : ℝ → ℝ}
    (hf : IsBoundedMeasurable f) (ω : C(ℝ≥0, ℝ)) (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ diffusionCenteredObs b a f (ω s.toNNReal)) volume 0 t := by
  have hbm := isBoundedMeasurable_diffusionCenteredObs b a hf
  obtain ⟨M, hM⟩ := hbm.exists_abs_le
  have hmeas : Measurable (fun s : ℝ ↦ diffusionCenteredObs b a f (ω s.toNNReal)) :=
    hbm.measurable.comp (ω.continuous.comp continuous_real_toNNReal).measurable
  have : Fact (volume (uIoc (0 : ℝ) t) < ∞) :=
    ⟨by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  exact intervalIntegrable_iff.mpr <| Integrable.of_bound
    hmeas.aestronglyMeasurable.restrict M (.of_forall fun s ↦ by
      simpa [Real.norm_eq_abs] using hM _)

/-- Subtracting two bounded measurable observables commutes with `diffusionTimeAvg` whenever
`diffusionInvariantMeasure b a` is a finite measure. -/
lemma diffusionTimeAvg_sub (b a : ℝ → ℝ) [IsFiniteMeasure (diffusionInvariantMeasure b a)]
    {f g : ℝ → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) (t : ℝ) :
    diffusionTimeAvg b a (f - g) t =
      diffusionTimeAvg b a f t - diffusionTimeAvg b a g t := by
  ext ω
  have hint_sub : ∀ x, diffusionCenteredObs b a (f - g) x =
      diffusionCenteredObs b a f x - diffusionCenteredObs b a g x := by
    intro x
    simp only [diffusionCenteredObs_apply, Pi.sub_apply]
    rw [integral_sub hf.integrable_finite hg.integrable_finite]
    ring
  simp only [diffusionTimeAvg_apply, hint_sub, Pi.sub_apply]
  rw [intervalIntegral.integral_sub (intervalIntegrable_diffusionCenteredObs_eval hf ω t)
    (intervalIntegrable_diffusionCenteredObs_eval hg ω t)]
  ring

/-- Borel measurability of `diffusionTimeAvg b a f t` on `C(ℝ≥0, ℝ)` for every measurable
`f : ℝ → ℝ` and `t : ℝ`. -/
theorem measurable_diffusionTimeAvg (b a : ℝ → ℝ) {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (diffusionTimeAvg b a f t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [diffusionTimeAvg_of_nonpos b a f ht]
    exact measurable_const
  · have hH : Measurable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        diffusionCenteredObs b a f (ω s.toNNReal)) := by
      refine (hf.sub measurable_const).comp ?_
      exact (continuous_eval.comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd))).measurable
    exact measurable_const.mul (measurable_intervalIntegral_zero measurable_const
      (fun _ ↦ ht.le) hH)

/-- Almost-everywhere measurability of `diffusionTimeAvg b a f t` with respect to any path
measure. -/
theorem aemeasurable_diffusionTimeAvg (b a : ℝ → ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (t : ℝ) (μ : Measure C(ℝ≥0, ℝ)) :
    AEMeasurable (diffusionTimeAvg b a f t) μ :=
  (measurable_diffusionTimeAvg b a hf t).aemeasurable

/-- Pointwise uniform bound on `|diffusionTimeAvg b a f t ω|` from a uniform bound `M` on the
centered observable `diffusionCenteredObs b a f`. -/
theorem abs_diffusionTimeAvg_le_of_centered_le {b a f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x, |diffusionCenteredObs b a f x| ≤ M) (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    |diffusionTimeAvg b a f t ω| ≤ Real.sqrt t * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases le_or_gt t 0 with ht | ht
  · rw [diffusionTimeAvg_of_nonpos b a f ht, Real.sqrt_eq_zero_of_nonpos ht]
    simp
  · rw [diffusionTimeAvg_apply, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr ht)]
    have hi : |∫ s in (0 : ℝ)..t, diffusionCenteredObs b a f (ω s.toNNReal)| ≤ M * t := by
      simpa [Real.norm_eq_abs, abs_of_pos ht] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (C := M)
          (f := fun s ↦ diffusionCenteredObs b a f (ω s.toNNReal)) fun s _ ↦ by
            simpa [Real.norm_eq_abs] using hM _
    have hinv_le :
        (Real.sqrt t)⁻¹ * |∫ s in (0 : ℝ)..t, diffusionCenteredObs b a f (ω s.toNNReal)| ≤
          (Real.sqrt t)⁻¹ * (M * t) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (Real.sqrt_nonneg t))
    refine hinv_le.trans_eq ?_
    have hsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
    have hsr : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    calc (Real.sqrt t)⁻¹ * (M * t)
        = (Real.sqrt t)⁻¹ * (M * (Real.sqrt t * Real.sqrt t)) := by rw [← hsq]
      _ = Real.sqrt t * M := by field_simp [hsr]

/-- Pointwise uniform bound on `|diffusionTimeAvg b a f t ω|` in terms of a uniform bound `M`
on `f` when `diffusionInvariantMeasure b a` is a probability measure. -/
theorem abs_diffusionTimeAvg_le_of_abs_le (b a : ℝ → ℝ)
    [IsProbabilityMeasure (diffusionInvariantMeasure b a)] {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    |diffusionTimeAvg b a f t ω| ≤ Real.sqrt t * (2 * M) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hint_f : Integrable f (diffusionInvariantMeasure b a) :=
    IsBoundedMeasurable.integrable_finite ⟨hf, M, hM⟩
  have hmean : |∫ y, f y ∂(diffusionInvariantMeasure b a)| ≤ M := by
    simpa [Real.norm_eq_abs, probReal_univ, one_mul] using
      norm_integral_le_of_norm_le_const (μ := diffusionInvariantMeasure b a) (f := f) (C := M)
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
  refine abs_diffusionTimeAvg_le_of_centered_le (fun x ↦ ?_) t ω
  rw [diffusionCenteredObs_apply]
  exact (abs_sub _ _).trans (by linarith [hM x, hmean])

/-- For any bounded measurable observable `f`, `|diffusionTimeAvg b a f t ω|` is uniformly
bounded by `√t * M` for an observable-dependent constant `M ≥ 0`. -/
theorem abs_diffusionTimeAvg_le {b a f : ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (ω : C(ℝ≥0, ℝ)),
      |diffusionTimeAvg b a f t ω| ≤ Real.sqrt t * M := by
  obtain ⟨M, hM⟩ := (isBoundedMeasurable_diffusionCenteredObs b a hf).exists_abs_le
  exact ⟨M, (abs_nonneg _).trans (hM 0), fun t ω ↦ abs_diffusionTimeAvg_le_of_centered_le hM t ω⟩

/-- For any bounded measurable observable `f` and any finite measure `μ` on `C(ℝ≥0, ℝ)`,
`diffusionTimeAvg b a f t` belongs to `Lp μ p` for every `p : ℝ≥0∞`. -/
theorem memLp_diffusionTimeAvg {b a f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (t : ℝ)
    {μ : Measure C(ℝ≥0, ℝ)} [IsFiniteMeasure μ] (p : ℝ≥0∞) :
    MemLp (diffusionTimeAvg b a f t) p μ := by
  obtain ⟨M, _, hM⟩ := abs_diffusionTimeAvg_le (b := b) (a := a) hf
  exact memLp_of_bounded (.of_forall fun ω ↦ Set.mem_Icc.mpr (abs_le.mp (hM t ω)))
    (measurable_diffusionTimeAvg b a hf.measurable t).aestronglyMeasurable p

/-- Mean-zero property of `diffusionTimeAvg` under a stationary Markov path law family preserving
`diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)`. -/
theorem integral_diffusionTimeAvg_eq_zero {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {P : ℝ → Measure C(ℝ≥0, ℝ)} (hP : IsMarkovPathLawFamily P)
    (hinv : ∀ t ≥ 0, (diffusionPathTransitionKernel P t).Invariant
      (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)))
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (t : ℝ) :
    ∫ ω, diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t ω
        ∂(stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) = 0 := by
  let a : ℝ → ℝ := fun y ↦ σ y ^ 2
  let π : Measure ℝ := diffusionInvariantMeasure b a
  let Q : Measure C(ℝ≥0, ℝ) := stationaryDiffusionPathLaw b a P
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  have := h.isProbabilityMeasure_stationaryDiffusionPathLaw hP
  rcases le_or_gt t 0 with ht | ht
  · rw [diffusionTimeAvg_of_nonpos b a f ht]; simp
  · let fbar := diffusionCenteredObs b a f
    have hfbar_bm := isBoundedMeasurable_diffusionCenteredObs b a hf
    obtain ⟨M, hM⟩ := hfbar_bm.exists_abs_le
    have hinner_eq : ∀ s : ℝ, 0 ≤ s → ∫ ω, fbar (ω s.toNNReal) ∂Q = 0 := fun s hs ↦ by
      have hint_Q : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ fbar (ω s.toNNReal)) Q :=
        Integrable.of_bound
          (hfbar_bm.measurable.comp (ContinuousMap.measurable_eval s.toNNReal)).aestronglyMeasurable
          M (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM _)
      have hint_bind : Integrable fbar (π.bind (diffusionPathTransitionKernel P s)) := by
        rw [(hinv s hs).def]
        exact hfbar_bm.integrable_finite
      calc ∫ ω, fbar (ω s.toNNReal) ∂Q
          = ∫ x, ∫ ω, fbar (ω s.toNNReal) ∂P x ∂π :=
            Measure.integral_bind hP.measurable.aemeasurable hint_Q
        _ = ∫ x, ∫ y, fbar y ∂(diffusionPathTransitionKernel P s x) ∂π := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only
            rw [diffusionPathTransitionKernel_apply hP.measurable hs x,
              integral_map (ContinuousMap.measurable_eval s.toNNReal).aemeasurable
                hfbar_bm.measurable.aestronglyMeasurable]
        _ = ∫ y, fbar y ∂(π.bind (diffusionPathTransitionKernel P s)) :=
            (Measure.integral_bind
              (Kernel.measurable (diffusionPathTransitionKernel P s)).aemeasurable
              hint_bind).symm
        _ = ∫ y, fbar y ∂π := by rw [(hinv s hs).def]
        _ = ∫ y, fbar y * diffusionInvariantDensity b a y :=
            integral_diffusionInvariantMeasure_eq h fbar
        _ = 0 := integral_diffusionCenteredObs_eq_zero h hf
    let μI : Measure ℝ := volume.restrict (Ioc 0 t)
    have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
    have hprod_meas : Measurable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        fbar (ω s.toNNReal)) :=
      hfbar_bm.measurable.comp (continuous_eval.comp (continuous_fst.prodMk
        (continuous_real_toNNReal.comp continuous_snd))).measurable
    have hprod_int : Integrable (Function.uncurry fun (ω : C(ℝ≥0, ℝ)) (s : ℝ) ↦
        fbar (ω s.toNNReal)) (Q.prod μI) :=
      Integrable.of_bound hprod_meas.aestronglyMeasurable M
        (.of_forall fun p ↦ by simpa [Function.uncurry, Real.norm_eq_abs] using hM _)
    have hswap : ∫ ω, (∫ s in (0 : ℝ)..t, fbar (ω s.toNNReal)) ∂Q =
        ∫ s in Ioc 0 t, (∫ ω, fbar (ω s.toNNReal) ∂Q) := by
      simp_rw [intervalIntegral.integral_of_le ht.le]
      exact integral_integral_swap hprod_int
    rw [show diffusionTimeAvg b a f t = fun ω ↦ (Real.sqrt t)⁻¹ *
        ∫ s in (0 : ℝ)..t, fbar (ω s.toNNReal) from rfl, integral_const_mul, hswap]
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hinner_eq s hs.1.le,
      integral_zero, mul_zero]

/-- For ergodic diffusion coefficients, the squared asymptotic variance `diffusionAsympVarSq` is
always nonnegative. -/
theorem IsErgodicDiffusionCoeff.diffusionAsympVarSq_nonneg {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) (f : ℝ → ℝ) :
    0 ≤ diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f := by
  rw [diffusionAsympVarSq_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x ↦
    div_nonneg (sq_nonneg _) (diffusionFlux_pos h x).le)

end DiffusionTimeAverage

/-! ### 3. Reversible diffusion path families and separating non-examples -/

section ReversibleDiffusionPathFamily

/-- A continuous-path law family `P : ℝ → Measure C(ℝ≥0, ℝ)` is a reversible diffusion path
family for `(b, σ)` if `P` is a Markov path law family, each `P x` solves the Stroock–Varadhan
martingale problem for `diffusionGenerator b (fun y ↦ σ y ^ 2)` on `C^2_b(ℝ)` relative to
`pathFiltration ℝ`, the induced coordinate-evaluation transition kernels form a continuous-time
Markov semigroup, and each transition kernel is reversible with respect to
`diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)`. -/
def IsReversibleDiffusionPathFamily (b σ : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) : Prop :=
  IsMarkovPathLawFamily P ∧
    (∀ x : ℝ, IsMartingaleProblemSolution (diffusionGenerator b (fun y ↦ σ y ^ 2))
      {f | IsContDiffTwoBounded f} (pathFiltration ℝ) (fun t ω ↦ ω t) (P x)) ∧
    IsMarkovSemigroup (diffusionPathTransitionKernel P) ∧
    ∀ t ≥ 0, (diffusionPathTransitionKernel P t).IsReversible
      (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.IsReversibleDiffusionPathFamily`. -/
lemma isReversibleDiffusionPathFamily_def (b σ : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    IsReversibleDiffusionPathFamily b σ P =
      (IsMarkovPathLawFamily P ∧
        (∀ x : ℝ, IsMartingaleProblemSolution (diffusionGenerator b (fun y ↦ σ y ^ 2))
          {f | IsContDiffTwoBounded f} (pathFiltration ℝ) (fun t ω ↦ ω t) (P x)) ∧
        IsMarkovSemigroup (diffusionPathTransitionKernel P) ∧
        ∀ t ≥ 0, (diffusionPathTransitionKernel P t).IsReversible
          (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2))) := rfl

/-- Defining characterization of `ProbabilityTheory.IsReversibleDiffusionPathFamily`. -/
@[simp, grind =]
theorem isReversibleDiffusionPathFamily_iff (b σ : ℝ → ℝ) (P : ℝ → Measure C(ℝ≥0, ℝ)) :
    IsReversibleDiffusionPathFamily b σ P ↔
      IsMarkovPathLawFamily P ∧
        (∀ x : ℝ, IsMartingaleProblemSolution (diffusionGenerator b (fun y ↦ σ y ^ 2))
          {f | IsContDiffTwoBounded f} (pathFiltration ℝ) (fun t ω ↦ ω t) (P x)) ∧
        IsMarkovSemigroup (diffusionPathTransitionKernel P) ∧
        ∀ t ≥ 0, (diffusionPathTransitionKernel P t).IsReversible
          (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := Iff.rfl

namespace IsReversibleDiffusionPathFamily

variable {b σ : ℝ → ℝ} {P : ℝ → Measure C(ℝ≥0, ℝ)}

/-- A reversible diffusion path family is a Markov path law family. -/
theorem isMarkovPathLawFamily (hP : IsReversibleDiffusionPathFamily b σ P) :
    IsMarkovPathLawFamily P := hP.1

/-- Under a reversible diffusion path family, each `P x` solves the `(L, C^2_b)` martingale
problem on `pathFiltration ℝ`. -/
theorem isMartingaleProblemSolution (hP : IsReversibleDiffusionPathFamily b σ P) (x : ℝ) :
    IsMartingaleProblemSolution (diffusionGenerator b (fun y ↦ σ y ^ 2))
      {f | IsContDiffTwoBounded f} (pathFiltration ℝ) (fun t ω ↦ ω t) (P x) :=
  hP.2.1 x

/-- The coordinate-evaluation transition kernels of a reversible diffusion path family form a
continuous-time Markov semigroup. -/
theorem isMarkovSemigroup (hP : IsReversibleDiffusionPathFamily b σ P) :
    IsMarkovSemigroup (diffusionPathTransitionKernel P) := hP.2.2.1

/-- For every `t ≥ 0`, `diffusionPathTransitionKernel P t` is reversible with respect to
`diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)`. -/
theorem isReversible (hP : IsReversibleDiffusionPathFamily b σ P) {t : ℝ} (ht : 0 ≤ t) :
    (diffusionPathTransitionKernel P t).IsReversible
      (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
  hP.2.2.2 t ht

/-- For every `t ≥ 0`, `diffusionPathTransitionKernel P t` leaves
`diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)` invariant. -/
theorem invariant (hP : IsReversibleDiffusionPathFamily b σ P) {t : ℝ} (ht : 0 ≤ t) :
    (diffusionPathTransitionKernel P t).Invariant
      (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) := by
  have := hP.isMarkovSemigroup.isMarkovKernel ht
  exact (hP.isReversible ht).invariant

/-- The stationary continuous-path law of a reversible diffusion path family under ergodic
coefficients is a probability measure. -/
theorem isProbabilityMeasure_stationaryDiffusionPathLaw
    (hP : IsReversibleDiffusionPathFamily b σ P) (h : IsErgodicDiffusionCoeff b σ) :
    IsProbabilityMeasure (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) :=
  h.isProbabilityMeasure_stationaryDiffusionPathLaw hP.isMarkovPathLawFamily

/-- Coordinate-evaluation marginal invariance of `stationaryDiffusionPathLaw` for a reversible
diffusion path family. -/
theorem stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure
    (hP : IsReversibleDiffusionPathFamily b σ P) (t : ℝ≥0) :
    (stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P).map (fun ω : C(ℝ≥0, ℝ) ↦ ω t) =
      diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) :=
  ProbabilityTheory.stationaryDiffusionPathLaw_eval_eq_diffusionInvariantMeasure
    hP.isMarkovPathLawFamily.measurable (fun _ ht ↦ hP.invariant ht) t

/-- Under ergodic coefficients and a reversible diffusion path family, the normalized centered time
average `diffusionTimeAvg` has zero expectation under `stationaryDiffusionPathLaw`. -/
theorem integral_diffusionTimeAvg_eq_zero (hP : IsReversibleDiffusionPathFamily b σ P)
    (h : IsErgodicDiffusionCoeff b σ) {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (t : ℝ) :
    ∫ ω, diffusionTimeAvg b (fun y ↦ σ y ^ 2) f t ω
        ∂(stationaryDiffusionPathLaw b (fun y ↦ σ y ^ 2) P) = 0 :=
  ProbabilityTheory.integral_diffusionTimeAvg_eq_zero h hP.isMarkovPathLawFamily
    (fun _ ht ↦ hP.invariant ht) hf t

end IsReversibleDiffusionPathFamily

end ReversibleDiffusionPathFamily

section Counterexamples

/-- **Counterexample 1 (standard Lean axioms)**: for any ergodic diffusion coefficients `(b, σ)`,
the deterministic constant-path family `constPathLaw` fails `IsReversibleDiffusionPathFamily b σ`,
because the martingale problem at `x = 0` fails on `Real.cos ∈ C^2_b(ℝ)`. -/
theorem not_isReversibleDiffusionPathFamily_constPathLaw {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) :
    ¬ IsReversibleDiffusionPathFamily b σ (constPathLaw (S := ℝ)) := by
  intro hP
  have hsol := hP.isMartingaleProblemSolution 0
  have hzero := hsol.integral_dynkinProcess_eq_zero isContDiffTwoBounded_cos 1
  have hdcos : deriv Real.cos = -Real.sin := funext fun _ ↦ Real.deriv_cos
  have hL0 : diffusionGenerator b (fun y ↦ σ y ^ 2) Real.cos 0 = -(1 / 2 : ℝ) * σ 0 ^ 2 := by
    rw [diffusionGenerator_apply, hdcos, deriv.neg, Real.deriv_sin]
    simp
  have hdyn : dynkinProcess (diffusionGenerator b (fun y ↦ σ y ^ 2))
      (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) ↦ w t) Real.cos 1 (ContinuousMap.const ℝ≥0 0) =
      (1 / 2 : ℝ) * σ 0 ^ 2 := by
    rw [dynkinProcess_apply]
    simp only [ContinuousMap.coe_const, Function.const_apply, sub_self, zero_sub,
      hL0, intervalIntegral.integral_const, smul_eq_mul, NNReal.coe_one, sub_zero]
    ring
  have hsm : StronglyMeasurable
      (dynkinProcess (diffusionGenerator b (fun y ↦ σ y ^ 2))
        (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) ↦ w t) Real.cos 1) :=
    ((hsol.martingale_dynkinProcess isContDiffTwoBounded_cos).stronglyMeasurable 1).mono
      ((pathFiltration ℝ).le 1)
  rw [constPathLaw_def, integral_dirac' _ _ hsm, hdyn] at hzero
  linarith [h.a_pos 0]

/-- **Counterexample 2 (standard Lean axioms)**: zero-drift unit-volatility Brownian coefficients
`(0, 1)` cannot simultaneously satisfy `IsErgodicDiffusionCoeff` and
`IsReversibleDiffusionPathFamily`. -/
theorem not_exists_isErgodic_for_zero_drift :
    ¬ ∃ P : ℝ → Measure C(ℝ≥0, ℝ),
      IsErgodicDiffusionCoeff (0 : ℝ → ℝ) (fun _ ↦ 1) ∧
        IsReversibleDiffusionPathFamily (0 : ℝ → ℝ) (fun _ ↦ 1) P := by
  rintro ⟨_, h, _⟩
  exact not_isErgodicDiffusionCoeff_zero_drift h

/-- **Counterexample 3 (standard Lean axioms)**: the identically zero path-measure family
`fun _ ↦ 0` is never a reversible diffusion path family for any coefficients `(b, σ)`. -/
theorem not_isReversibleDiffusionPathFamily_zero (b σ : ℝ → ℝ) :
    ¬ IsReversibleDiffusionPathFamily b σ (fun _ ↦ 0) := by
  intro hP
  have hprob := hP.isMarkovPathLawFamily.isProbabilityMeasure 0
  have h0 : (0 : Measure C(ℝ≥0, ℝ)) univ = 1 := hprob.measure_univ
  simp at h0

end Counterexamples

end ProbabilityTheory
