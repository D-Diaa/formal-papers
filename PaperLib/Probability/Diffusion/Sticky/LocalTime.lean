module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Probability.Process.StochasticInterval

/-!
# Semimartingale Local Time, Tanaka's Formula, and Diffeomorphism Scaling

This module develops one-dimensional semimartingale local time and Tanaka's formula under standard
Lean axioms
for continuous Brownian Itô processes (`ProbabilityTheory.IsItoProcess`), together with the `C²`
monotone diffeomorphism scaling law for local time, deterministic Skorokhod reflection, and
domain-authentic `[Nontrivial]` witnesses on Wiener space.

## Main declarations

* `PaperLib.ProbabilityTheory.symmSign`, `PaperLib.ProbabilityTheory.symmSign_def`,
  `PaperLib.ProbabilityTheory.symmSign_zero`, `PaperLib.ProbabilityTheory.mul_symmSign_eq_abs`.
* `PaperLib.ProbabilityTheory.smoothAbs`, `PaperLib.ProbabilityTheory.smoothAbs_def`,
  `PaperLib.ProbabilityTheory.smoothAbs_apply`, `PaperLib.ProbabilityTheory.contDiff_smoothAbs`,
  `PaperLib.ProbabilityTheory.deriv_smoothAbs`, `PaperLib.ProbabilityTheory.deriv_deriv_smoothAbs`,
  `PaperLib.ProbabilityTheory.tendsto_deriv_smoothAbs`.
* `PaperLib.ProbabilityTheory.IsItoProcess.localTime`,
  `PaperLib.ProbabilityTheory.IsItoProcess.localTime_def`,
  `PaperLib.ProbabilityTheory.IsItoProcess.localTime_apply`,
  `PaperLib.ProbabilityTheory.IsItoProcess.abs_sub_eq_add_localTime`,
  `PaperLib.ProbabilityTheory.IsItoProcess.ae_monotone_localTime`,
  `PaperLib.ProbabilityTheory.IsItoProcess.ae_localTime_nonneg`,
  `PaperLib.ProbabilityTheory.IsItoProcess.ae_localTime_eq_of_forall_ne`,
  `PaperLib.ProbabilityTheory.IsItoProcess.posPart_sub_eq_add_localTime_indist`,
  `PaperLib.ProbabilityTheory.IsItoProcess.posPart_const_sub_eq_add_localTime_indist`,
  `PaperLib.ProbabilityTheory.IsItoProcess.call_integral_eq_indicator_Ici_and_Ioi_indist`,
  `PaperLib.ProbabilityTheory.IsItoProcess.localTime_comp_contDiffOn`,
  `PaperLib.ProbabilityTheory.IsItoProcess.localTime_log_eq_inv_mul`.
* `PaperLib.ProbabilityTheory.skorokhod_reflection_eq_sSup`.
* `PaperLib.ProbabilityTheory.exists_wiener_localTime_tanaka`,
  `PaperLib.ProbabilityTheory.exists_wiener_not_indist_abs_without_localTime`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Symmetric sign function and smooth square-root mollifier -/

section SymmSignAndMollifier

/-- Symmetric sign function on `ℝ`, equal to `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def symmSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding lemma for `PaperLib.ProbabilityTheory.symmSign`. -/
theorem symmSign_def (x : ℝ) :
    symmSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp, grind =]
theorem symmSign_zero : symmSign 0 = 0 := by simp [symmSign_def]

/-- `symmSign x = 1` for strictly positive `x`. -/
theorem symmSign_of_pos {x : ℝ} (hx : 0 < x) : symmSign x = 1 := by
  rw [symmSign_def, ite_eq_left hx]

/-- `symmSign x = -1` for strictly negative `x`. -/
theorem symmSign_of_neg {x : ℝ} (hx : x < 0) : symmSign x = -1 := by
  rw [symmSign_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx]

@[simp, grind =]
theorem symmSign_neg (x : ℝ) : symmSign (-x) = -symmSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [symmSign_of_neg hx, symmSign_of_pos (neg_pos.mpr hx), neg_neg]
  · simp
  · rw [symmSign_of_pos hx, symmSign_of_neg (neg_lt_zero.mpr hx)]

/-- `|symmSign x| ≤ 1` for all `x : ℝ`. -/
theorem abs_symmSign_le_one (x : ℝ) : |symmSign x| ≤ 1 := by
  rw [symmSign_def]; split_ifs <;> norm_num

/-- Borel measurability of `PaperLib.ProbabilityTheory.symmSign`. -/
theorem measurable_symmSign : Measurable symmSign :=
  measurable_const.ite measurableSet_Ioi (measurable_const.ite measurableSet_Iio measurable_const)

@[simp, grind =]
theorem mul_symmSign_eq_abs (x : ℝ) : x * symmSign x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [symmSign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [symmSign_of_pos hx, abs_of_pos hx, mul_one]

@[simp, grind =]
theorem symmSign_mul_eq_abs (x : ℝ) : symmSign x * x = |x| := by
  rw [mul_comm, mul_symmSign_eq_abs]

/-- Smooth symmetric mollifier `√((x - a)² + ε²)` approximating `x ↦ |x - a|`. -/
def smoothAbs (ε a x : ℝ) : ℝ :=
  Real.sqrt ((x - a) ^ 2 + ε ^ 2)

/-- Definitional unfolding lemma for `PaperLib.ProbabilityTheory.smoothAbs`. -/
theorem smoothAbs_def (ε a : ℝ) :
    smoothAbs ε a = fun x ↦ Real.sqrt ((x - a) ^ 2 + ε ^ 2) := by rfl

@[simp, grind =]
theorem smoothAbs_apply (ε a x : ℝ) :
    smoothAbs ε a x = Real.sqrt ((x - a) ^ 2 + ε ^ 2) := by rfl

/-- For `0 < ε`, `smoothAbs ε a` is `C^n` (including `C²` and `C^∞`) on `ℝ`. -/
theorem contDiff_smoothAbs {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ContDiff ℝ n (smoothAbs ε a) := by
  rw [smoothAbs_def]
  have hp : ContDiff ℝ n (fun x : ℝ ↦ (x - a) ^ 2 + ε ^ 2) :=
    (((contDiff_id (𝕜 := ℝ) (E := ℝ)).sub contDiff_const).pow 2).add contDiff_const
  exact hp.sqrt fun _ ↦ by positivity

private lemma hasDerivAt_smoothAbs {ε : ℝ} (hε : 0 < ε) (a x : ℝ) :
    HasDerivAt (smoothAbs ε a) ((x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2)) x := by
  rw [smoothAbs_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2 + ε ^ 2) (2 * (x - a)) x := by
    simpa using (((hasDerivAt_id' x).sub_const a).pow 2).add_const (ε ^ 2)
  convert HasDerivAt.sqrt h1 (by positivity) using 1
  field_simp

/-- First derivative of `smoothAbs ε a` for `0 < ε`. -/
theorem deriv_smoothAbs {ε : ℝ} (hε : 0 < ε) (a x : ℝ) :
    deriv (smoothAbs ε a) x = (x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2) :=
  (hasDerivAt_smoothAbs hε a x).deriv

/-- Second derivative of `smoothAbs ε a` for `0 < ε`. -/
theorem deriv_deriv_smoothAbs {ε : ℝ} (hε : 0 < ε) (a x : ℝ) :
    deriv (deriv (smoothAbs ε a)) x = ε ^ 2 / (Real.sqrt ((x - a) ^ 2 + ε ^ 2)) ^ 3 := by
  rw [funext (deriv_smoothAbs hε a)]
  have hs_pos : 0 < Real.sqrt ((x - a) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt ((x - a) ^ 2 + ε ^ 2) ^ 2 = (x - a) ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd : HasDerivAt (fun y : ℝ ↦ (y - a) / Real.sqrt ((y - a) ^ 2 + ε ^ 2))
      ((1 * Real.sqrt ((x - a) ^ 2 + ε ^ 2) -
          (x - a) * ((x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2))) /
        Real.sqrt ((x - a) ^ 2 + ε ^ 2) ^ 2) x :=
    ((hasDerivAt_id' x).sub_const a).div (hasDerivAt_smoothAbs hε a x) hs_pos.ne'
  rw [hd.deriv]
  have hne : Real.sqrt ((x - a) ^ 2 + ε ^ 2) ≠ 0 := hs_pos.ne'
  field_simp
  nlinarith [hs_sq]

/-- Convexity of `smoothAbs ε a`: its second derivative is nonnegative everywhere for `0 < ε`. -/
theorem deriv_deriv_smoothAbs_nonneg {ε : ℝ} (hε : 0 < ε) (a x : ℝ) :
    0 ≤ deriv (deriv (smoothAbs ε a)) x := by
  rw [deriv_deriv_smoothAbs hε]; positivity

/-- Uniform `ε`-approximation of `|x - a|` by `smoothAbs ε a x` for `0 ≤ ε`. -/
theorem abs_smoothAbs_sub_abs_le {ε : ℝ} (hε : 0 ≤ ε) (a x : ℝ) :
    |smoothAbs ε a x - (|x - a|)| ≤ ε := by
  rw [smoothAbs_apply]
  have hlo : |x - a| ≤ Real.sqrt ((x - a) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hhi : Real.sqrt ((x - a) ^ 2 + ε ^ 2) ≤ |x - a| + ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs (x - a), abs_nonneg (x - a)]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

/-- Uniform gradient bound `|deriv (smoothAbs ε a) x| ≤ 1` for `0 < ε`. -/
theorem abs_deriv_smoothAbs_le_one {ε : ℝ} (hε : 0 < ε) (a x : ℝ) :
    |deriv (smoothAbs ε a) x| ≤ 1 := by
  rw [deriv_smoothAbs hε, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

/-- Pointwise everywhere convergence `deriv (smoothAbs ε a) x → symmSign (x - a)` as `ε → 0⁺`,
holding at `x = a` as well as for `x ≠ a`. -/
theorem tendsto_deriv_smoothAbs (a x : ℝ) :
    Tendsto (fun ε ↦ deriv (smoothAbs ε a) x) (𝓝[>] 0) (𝓝 (symmSign (x - a))) := by
  have heq : (fun ε ↦ deriv (smoothAbs ε a) x) =ᶠ[𝓝[>] 0]
      fun ε ↦ (x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2) :=
    eventually_nhdsWithin_of_forall fun _ hε ↦ deriv_smoothAbs hε a x
  refine Tendsto.congr' heq.symm ?_
  by_cases h0 : x - a = 0
  · rw [h0, symmSign_zero]; simp only [zero_div]; exact tendsto_const_nhds
  · have hcont : ContinuousAt (fun ε : ℝ ↦ (x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2)) 0 :=
      continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add (continuous_pow 2).continuousAt))
        (by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]; exact abs_ne_zero.mpr h0)
    have hval : (x - a) / Real.sqrt ((x - a) ^ 2 + (0 : ℝ) ^ 2) = symmSign (x - a) := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · rw [symmSign_of_neg hlt, abs_of_neg hlt, div_neg_eq_neg_div, div_self h0]
      · rw [symmSign_of_pos hgt, abs_of_pos hgt, div_self h0]
    exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

end SymmSignAndMollifier

/-! ### 2. Semimartingale local time and Tanaka's formulas on `IsItoProcess` -/

section LocalTimeAndTanaka

private lemma locallyBrownianIntegrable_mul_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) {C : ℝ} (hC : 0 ≤ C) (hg_bdd : ∀ t ω, |g t ω| ≤ C)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ g t ω * σ t ω) := by
  have hp := hg_pred.mul hσ.isStronglyPredictable
  refine ⟨hp, hσ.ae_memLp.mono fun ω hm T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm T
  refine (hm'.const_mul C).mono
    (((hp.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hg_bdd s ω) (abs_nonneg _))

private lemma ae_integrableOn_mul_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g μ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hμ_pred : IsStronglyPredictable ℱ μ)
    {C : ℝ} (hg_bdd : ∀ t ω, |g t ω| ≤ C)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ g s ω * μ s ω) (Ioc 0 T) nnvolume := by
  have hp := hg_pred.mul hμ_pred
  filter_upwards [hμ_int] with ω hμi T
  refine ((hμi T).norm.const_mul (max C 0)).mono'
    (((hp.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hg_bdd s ω).trans (le_max_left _ _)) (abs_nonneg _))

private lemma integrableOn_continuous_mul {f w : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : Continuous f) (hw : IntegrableOn w (Ioc 0 t) nnvolume) (hw_nn : ∀ s, 0 ≤ w s) :
    IntegrableOn (fun s ↦ f s * w s) (Ioc 0 t) nnvolume := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (hw.const_mul (max M 0)).mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      have hMs : |f s| ≤ M := by simpa [Real.norm_eq_abs] using hM s ⟨zero_le, hs.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s)]
      exact mul_le_mul_of_nonneg_right (hMs.trans (le_max_left _ _)) (hw_nn s))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

private lemma IsItoProcess.isStronglyPredictable_symmSign_sub (hX : IsItoProcess ℱ W P X μ σ)
    (a : ℝ) : IsStronglyPredictable ℱ (fun t ω ↦ symmSign (X t ω - a)) :=
  (measurable_symmSign.comp
    (hX.isStronglyPredictable_X.sub stronglyMeasurable_const).measurable).stronglyMeasurable

/-- For any continuous Brownian Itô process `X` and level `a : ℝ`, `symmSign (X - a) * σ` belongs
to `LocallyBrownianIntegrable ℱ P`. -/
theorem IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff
    (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ symmSign (X t ω - a) * σ t ω) :=
  locallyBrownianIntegrable_mul_of_bdd
    (IsItoProcess.isStronglyPredictable_symmSign_sub hX a) zero_le_one
    (fun t ω ↦ abs_symmSign_le_one (X t ω - a)) hX.locallyBrownianIntegrable_diff

/-- For any continuous Brownian Itô process `X` and level `a : ℝ`, `symmSign (X - a) * μ` is
pathwise Lebesgue integrable on `(0, T]` for all `T : ℝ≥0`, `P`-almost surely. -/
theorem IsItoProcess.ae_integrableOn_symmSign_mul_drift
    (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ symmSign (X s ω - a) * μ s ω) (Ioc 0 T) nnvolume :=
  ae_integrableOn_mul_of_bdd (IsItoProcess.isStronglyPredictable_symmSign_sub hX a)
    hX.stronglyPredictable_drift (fun t ω ↦ abs_symmSign_le_one (X t ω - a))
    hX.ae_integrableOn_drift

/-- **Symmetric semimartingale local time** `L^a_t(X)` of a continuous Brownian Itô process `X` at
level `a : ℝ`, defined via Tanaka's decomposition. -/
def IsItoProcess.localTime (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  |X t ω - a| - |X 0 ω - a| -
    (∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) -
    hX.isFilteredPreBrownian.localItoIntegral
      (fun s ω' ↦ symmSign (X s ω' - a) * σ s ω') t ω

/-- Definitional unfolding lemma for `IsItoProcess.localTime`. -/
theorem IsItoProcess.localTime_def (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    IsItoProcess.localTime hX a = fun t ω ↦
      |X t ω - a| - |X 0 ω - a| -
        (∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) -
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ symmSign (X s ω' - a) * σ s ω') t ω := by rfl

@[simp, grind =]
theorem IsItoProcess.localTime_apply (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    IsItoProcess.localTime hX a t ω =
      |X t ω - a| - |X 0 ω - a| -
        (∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) -
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ symmSign (X s ω' - a) * σ s ω') t ω := by rfl

/-- `hX.localTime a` vanishes `P`-almost surely at time `0`. -/
theorem IsItoProcess.localTime_zero (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    IsItoProcess.localTime hX a 0 =ᵐ[P] 0 := by
  filter_upwards [hX.isFilteredPreBrownian.localItoIntegral_zero_time_ae_eq hX.ae_continuous_W
    (IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX a)] with ω h0
  dsimp only [Pi.zero_apply] at h0 ⊢
  rw [IsItoProcess.localTime_apply hX, h0]; simp

/-- `hX.localTime a` is strongly predictable with respect to the raw filtration `ℱ`. -/
theorem IsItoProcess.isStronglyPredictable_localTime (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    IsStronglyPredictable ℱ (IsItoProcess.localTime hX a) := by
  have h1 : IsStronglyPredictable ℱ (fun t ω ↦ |X t ω - a|) :=
    (hX.isStronglyPredictable_X.sub (stronglyMeasurable_const (b := a))).norm
  have h2 : IsStronglyPredictable ℱ (fun _ ω ↦ |X 0 ω - a|) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr
      ((hX.stronglyAdapted_X 0).sub (stronglyMeasurable_const (b := a))).norm).isStronglyPredictable
  have hprod : IsStronglyPredictable ℱ (fun s ω ↦ symmSign (X s ω - a) * μ s ω) :=
    (IsItoProcess.isStronglyPredictable_symmSign_sub hX a).mul hX.stronglyPredictable_drift
  have h3 := isStronglyPredictable_integral_Ioc hprod
  exact ((h1.sub h2).sub h3).sub (hX.isFilteredPreBrownian.isStronglyPredictable_localItoIntegral _)

/-- Sample paths of `hX.localTime a` are `P`-almost surely continuous on `ℝ≥0`. -/
theorem IsItoProcess.ae_continuous_localTime (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ IsItoProcess.localTime hX a t ω) := by
  filter_upwards [hX.ae_continuous_X, IsItoProcess.ae_integrableOn_symmSign_mul_drift hX a,
    hX.isFilteredPreBrownian.ae_continuous_localItoIntegral hX.ae_continuous_W
      (IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX a)] with ω hcX hd hcI
  exact (((hcX.sub continuous_const).abs.sub continuous_const).sub
    (continuous_integral_Ioc_of_forall_integrable hd)).sub hcI

/-- **Symmetric Tanaka's formula**: for every `t : ℝ≥0` and `ω : Ω`,
`|X_t - a| = |X_0 - a| + ∫₀ᵗ symmSign(X_s - a) μ_s ds + ∫₀ᵗ symmSign(X_s - a) σ_s dW_s + L^a_t(X)`.
-/
theorem IsItoProcess.abs_sub_eq_add_localTime (hX : IsItoProcess ℱ W P X μ σ)
    (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    |X t ω - a| = |X 0 ω - a| +
      (∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) +
      hX.isFilteredPreBrownian.localItoIntegral
        (fun s ω' ↦ symmSign (X s ω' - a) * σ s ω') t ω +
      IsItoProcess.localTime hX a t ω := by
  rw [IsItoProcess.localTime_apply hX]; ring

/-- Indistinguishability congruence of `IsItoProcess.localTime` for indistinguishable processes
with pathwise-a.e. agreeing drifts and diffusions. -/
theorem IsItoProcess.localTime_congr_indist {X' μ' σ' : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (hX' : IsItoProcess ℱ W P X' μ' σ') (a : ℝ)
    (hXX' : X ≡ᵐ[P] X')
    (hμ : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (fun s ↦ μ s ω) =ᵐ[nnvolume.restrict (Ioc 0 T)] (fun s ↦ μ' s ω))
    (hσ : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (fun s ↦ σ s ω) =ᵐ[nnvolume.restrict (Ioc 0 T)] (fun s ↦ σ' s ω)) :
    IsItoProcess.localTime hX a ≡ᵐ[P] IsItoProcess.localTime hX' a := by
  have hW := hX.isFilteredPreBrownian
  have hIto := hW.localItoIntegral_congr_indist hX.ae_continuous_W
    (IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX a)
    (IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX' a).isStronglyPredictable
      fun T ↦ by
      filter_upwards [hXX', hσ] with ω hXω hσω
      exact (hσω T).mono fun s hs ↦ by dsimp only at hs ⊢; rw [hXω s, hs]
  filter_upwards [hXX', hμ, hIto] with ω hXω hμω hIω t
  have hd : (∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) =
      ∫ s in Ioc 0 t, symmSign (X' s ω - a) * μ' s ω ∂nnvolume :=
    integral_congr_ae ((hμω t).mono fun s hs ↦ by dsimp only at hs ⊢; rw [hXω s, hs])
  have hI_eq : hX'.isFilteredPreBrownian.localItoIntegral
      (fun s ω' ↦ symmSign (X' s ω' - a) * σ' s ω') t ω =
      hW.localItoIntegral (fun s ω' ↦ symmSign (X' s ω' - a) * σ' s ω') t ω := rfl
  rw [IsItoProcess.localTime_apply hX, IsItoProcess.localTime_apply hX', hXω t, hXω 0, hd, hI_eq,
    hIω t]

private lemma tendstoInMeasure_sub_real {fn gn : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (hf : TendstoInMeasure P fn atTop f) (hg : TendstoInMeasure P gn atTop g) :
    TendstoInMeasure P (fun n ω ↦ fn n ω - gn n ω) atTop (fun ω ↦ f ω - g ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hsum := ((hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ (measure_mono
      (s := {ω | ε ≤ ‖(fn n ω - gn n ω) - (f ω - g ω)‖}) fun ω hω ↦ ?_).trans
      (measure_union_le _ _)
  change ε ≤ ‖(fn n ω - gn n ω) - (f ω - g ω)‖ at hω
  by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  have htri : ‖(fn n ω - gn n ω) - (f ω - g ω)‖ ≤ ‖fn n ω - f ω‖ + ‖gn n ω - g ω‖ := by
    rw [show (fn n ω - gn n ω) - (f ω - g ω) = (fn n ω - f ω) - (gn n ω - g ω) by ring]
    exact norm_sub_le _ _
  linarith [hnot.1, hnot.2]

/-! #### Mollifier convergence, pathwise monotonicity, and flatness off `{X = a}` -/

private lemma tendstoInMeasure_mollifier_localTime (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) (t : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω ↦ ∫ s in Ioc 0 t,
        (1 / 2) * deriv (deriv (smoothAbs (ε n) a)) (X s ω) * (σ s ω) ^ 2 ∂nnvolume)
      atTop (IsItoProcess.localTime hX a t) := by
  classical
  have hW := hX.isFilteredPreBrownian
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, .of_forall hε_pos⟩
  let g (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := deriv (smoothAbs (ε n) a) (X s ω)
  let g0 (s : ℝ≥0) (ω : Ω) : ℝ := symmSign (X s ω - a)
  have hg_pred (n : ℕ) : IsStronglyPredictable ℱ (g n) :=
    ((contDiff_smoothAbs (n := 2) (hε_pos n) a).continuous_deriv
      (by norm_num)).comp_stronglyMeasurable hX.isStronglyPredictable_X
  have hg_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ g n s ω * σ s ω) :=
    locallyBrownianIntegrable_mul_of_bdd (hg_pred n) zero_le_one
      (fun s ω ↦ abs_deriv_smoothAbs_le_one (hε_pos n) a (X s ω)) hX.locallyBrownianIntegrable_diff
  have hg0_loc := IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX a
  have hIto_prob : TendstoInMeasure P
      (fun n ↦ hW.localItoIntegral (fun s ω ↦ g n s ω * σ s ω) t) atTop
      (hW.localItoIntegral (fun s ω ↦ g0 s ω * σ s ω) t) := by
    obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ :=
      hX.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
    let Hn (m n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ τ m ω then g n s ω * σ s ω else 0
    let H0 (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ τ m ω then g0 s ω * σ s ω else 0
    have hbi_cut {h : ℝ≥0 → Ω → ℝ} (hh_p : IsStronglyPredictable ℱ h)
        (hh_bd : ∀ s ω, |h s ω| ≤ 1) (m : ℕ) : BrownianIntegrable ℱ P
          (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ m ω then h s ω * σ s ω else 0) := by
      have hp_mul : IsStronglyPredictable ℱ (fun s ω ↦ h s ω * σ s ω) :=
        hh_p.mul hX.locallyBrownianIntegrable_diff.isStronglyPredictable
      have hp := hp_mul.ite_le (hτ_loc.isStoppingTime m)
      refine ⟨hp, fun S' ↦ ((hτ_bi m).memLp S').mono
        (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
      change ‖if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then h p.1 p.2 * σ p.1 p.2 else 0‖ ≤
        ‖if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then σ p.1 p.2 else 0‖
      by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ m p.2
      · rw [ite_eq_left hle, ite_eq_left hle, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hh_bd _ _) (abs_nonneg _)).trans_eq (one_mul _)
      · rw [ite_eq_right hle, ite_eq_right hle]
    have hHn_bi (m n : ℕ) : BrownianIntegrable ℱ P (Hn m n) :=
      hbi_cut (hg_pred n) (fun s ω ↦ abs_deriv_smoothAbs_le_one (hε_pos n) a (X s ω)) m
    have hH0_bi (m : ℕ) : BrownianIntegrable ℱ P (H0 m) :=
      hbi_cut (IsItoProcess.isStronglyPredictable_symmSign_sub hX a)
        (fun s ω ↦ abs_symmSign_le_one _) m
    have hstage_prob (m : ℕ) : TendstoInMeasure P (fun n ↦ hW.itoIntegral (Hn m n) t) atTop
        (hW.itoIntegral (H0 m) t) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
        (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
          (fun n ↦ (hW.memLp_itoIntegral hX.ae_continuous_W (hHn_bi m n) t).sub
            (hW.memLp_itoIntegral hX.ae_continuous_W (hH0_bi m) t)) ?_)
      have hiso (n : ℕ) : ∫ ω, (hW.itoIntegral (Hn m n) t ω - hW.itoIntegral (H0 m) t ω) ^ 2 ∂P =
          ∫ p, (Hn m n p.1 p.2 - H0 m p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
        change _ = ∫ p, ((Hn m n - H0 m) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)
        rw [← hW.integral_sq_itoIntegral hX.ae_continuous_W ((hHn_bi m n).sub (hH0_bi m)) t]
        exact integral_congr_ae <| ((hW.itoIntegral_sub_indist hX.ae_continuous_W (hHn_bi m n)
          (hH0_bi m)).ae_eq_eval t).symm.mono fun ω hω ↦ by
            dsimp only [Pi.sub_apply] at hω ⊢; rw [hω]
      refine (?_ : Tendsto (fun n ↦ ∫ p, (Hn m n p.1 p.2 - H0 m p.1 p.2) ^ 2
          ∂((timeMeasure t).prod P)) atTop (𝓝 0)).congr fun n ↦ (hiso n).symm
      rw [show (0 : ℝ) = ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod P) from
        (integral_zero _ _).symm]
      refine tendsto_integral_of_dominated_convergence
        (fun p : ℝ≥0 × Ω ↦ 4 * (if (p.1 : WithTop ℝ≥0) ≤ τ m p.2 then σ p.1 p.2 else 0) ^ 2)
        (fun n ↦ (((hHn_bi m n).sub (hH0_bi m)).memLp_timeMeasure
          t).integrable_sq.aestronglyMeasurable)
        (((hτ_bi m).memLp_timeMeasure t).integrable_sq.const_mul 4)
        (fun n ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Hn, H0]
        by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ m p.2
        · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle, ← sub_mul, mul_pow]
          have hbd : |g n p.1 p.2 - g0 p.1 p.2| ≤ 2 := (abs_sub _ _).trans (by
            linarith [abs_deriv_smoothAbs_le_one (hε_pos n) a (X p.1 p.2),
              abs_symmSign_le_one (X p.1 p.2 - a)])
          have hsq : (g n p.1 p.2 - g0 p.1 p.2) ^ 2 ≤ 4 := by
            nlinarith [sq_abs (g n p.1 p.2 - g0 p.1 p.2), abs_nonneg (g n p.1 p.2 - g0 p.1 p.2)]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle, sub_self, zero_pow two_ne_zero]
          positivity
      · dsimp only [Hn, H0]
        by_cases hle : (p.1 : WithTop ℝ≥0) ≤ τ m p.2
        · simp_rw [ite_eq_left hle]
          simpa [g, g0] using ((((tendsto_deriv_smoothAbs a (X p.1 p.2)).comp hε_gt).mul_const
            (σ p.1 p.2)).sub_const (g0 p.1 p.2 * σ p.1 p.2)).pow 2
        · simp_rw [ite_eq_right hle, sub_self, zero_pow two_ne_zero]; exact tendsto_const_nhds
    rw [tendstoInMeasure_iff_norm]; intro r hr
    rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
    let A (m : ℕ) : Set Ω := {ω | τ m ω ≤ (t : WithTop ℝ≥0)}
    have hA_inter : P (⋂ m : ℕ, A m) = 0 :=
      measure_mono_null (t := {ω | ¬ Tendsto (fun m ↦ τ m ω) atTop (𝓝 ⊤)})
        (fun ω hω htop ↦ by
          obtain ⟨m, hm⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
          exact hm.not_ge (mem_iInter.mp hω m)) hτ_loc.tendsto_top
    have hA_lim : Tendsto (fun m ↦ P (A m)) atTop (𝓝 0) := hA_inter ▸ tendsto_measure_iInter_atTop
      (fun m ↦ (ℱ.le t _ (hτ_loc.isStoppingTime m t)).nullMeasurableSet)
      (fun _ _ hij _ hω ↦ (hτ_mono hij _).trans hω) ⟨0, measure_ne_top P _⟩
    obtain ⟨m, hm⟩ := (hA_lim.eventually (Iio_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp
      ((tendstoInMeasure_iff_norm.mp (hstage_prob m)) r hr)) (δ / 2)
      (ENNReal.half_pos hδ.ne')] with n hn
    have hae_sub : {ω | r ≤ ‖hW.localItoIntegral (fun s ω' ↦ g n s ω' * σ s ω') t ω -
          hW.localItoIntegral (fun s ω' ↦ g0 s ω' * σ s ω') t ω‖} ≤ᵐ[P]
        (A m ∪ {ω | r ≤ ‖hW.itoIntegral (Hn m n) t ω - hW.itoIntegral (H0 m) t ω‖} : Set Ω) := by
      filter_upwards [(hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W
          (hg_loc n) (hτ_loc.isStoppingTime m) (hHn_bi m n)).ae_eq_eval t,
        (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W
          hg0_loc (hτ_loc.isStoppingTime m) (hH0_bi m)).ae_eq_eval t] with ω hnw h0w hmem
      by_cases hωA : ω ∈ A m
      · exact Or.inl hωA
      · have hlt : (t : WithTop ℝ≥0) ≤ τ m ω :=
          (lt_of_not_ge (show ¬ τ m ω ≤ (t : WithTop ℝ≥0) from hωA)).le
        rw [stoppedProcess_eq_of_le hlt] at hnw h0w
        refine Or.inr ?_
        change r ≤ ‖hW.itoIntegral (Hn m n) t ω - hW.itoIntegral (H0 m) t ω‖
        dsimp only [Hn, H0]; rwa [← hnw, ← h0w]
    exact (measure_mono_ae hae_sub).trans
      ((measure_union_le _ _).trans ((add_le_add hm.le hn).trans_eq (ENNReal.add_halves δ)))
  have hrem_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦
        smoothAbs (ε n) a (X t ω) - smoothAbs (ε n) a (X 0 ω) -
          ∫ s in Ioc 0 t, g n s ω * μ s ω ∂nnvolume) atTop
      (𝓝 (|X t ω - a| - |X 0 ω - a| - ∫ s in Ioc 0 t, g0 s ω * μ s ω ∂nnvolume)) := by
    filter_upwards [hX.ae_integrableOn_drift] with ω hμω
    have ht_pt (x : ℝ) : Tendsto (fun n ↦ smoothAbs (ε n) a x) atTop (𝓝 |x - a|) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [Real.norm_eq_abs]; exact abs_smoothAbs_sub_abs_le (hε_pos n).le a x)
        hε_lim)
    have ht_drift : Tendsto (fun n ↦ ∫ s in Ioc 0 t, g n s ω * μ s ω ∂nnvolume) atTop
        (𝓝 (∫ s in Ioc 0 t, g0 s ω * μ s ω ∂nnvolume)) :=
      tendsto_integral_of_dominated_convergence (fun s ↦ |μ s ω|)
        (fun n ↦ ((((hg_pred n).mul hX.stronglyPredictable_drift).mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        ((hμω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
        (fun n ↦ .of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_right (abs_deriv_smoothAbs_le_one (hε_pos n) a _)
            (abs_nonneg _)).trans_eq (one_mul _))
        (.of_forall fun s ↦ ((tendsto_deriv_smoothAbs a (X s ω)).comp hε_gt).mul_const (μ s ω))
    exact ((ht_pt (X t ω)).sub (ht_pt (X 0 ω))).sub ht_drift
  have hrem_meas (n : ℕ) : AEStronglyMeasurable (fun ω ↦
      smoothAbs (ε n) a (X t ω) - smoothAbs (ε n) a (X 0 ω) -
        ∫ s in Ioc 0 t, g n s ω * μ s ω ∂nnvolume) P := by
    have hp1 := ((contDiff_smoothAbs (n := 2) (hε_pos n) a).continuous.comp_stronglyMeasurable
      (hX.stronglyAdapted_X t)).mono (ℱ.le t)
    have hp0 := ((contDiff_smoothAbs (n := 2) (hε_pos n) a).continuous.comp_stronglyMeasurable
      (hX.stronglyAdapted_X 0)).mono (ℱ.le 0)
    have hgm_p : IsStronglyPredictable ℱ (fun s ω ↦ g n s ω * μ s ω) :=
      (hg_pred n).mul hX.stronglyPredictable_drift
    have hp_int := ((isStronglyPredictable_integral_Ioc hgm_p).stronglyAdapted t).mono (ℱ.le t)
    exact ((hp1.sub hp0).sub hp_int).aestronglyMeasurable
  refine (tendstoInMeasure_sub_real (tendstoInMeasure_of_tendsto_ae hrem_meas hrem_ae)
    hIto_prob).congr' (.of_forall fun n ↦ ?_) .rfl
  filter_upwards [(hX.comp_contDiff (contDiff_smoothAbs (hε_pos n) a)).eq_indist.ae_eq_eval t,
    hX.ae_integrableOn_drift, hX.ae_continuous_X,
    hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with ω hω hμω hcX hσsqω
  have hi1 : IntegrableOn (fun s ↦ g n s ω * μ s ω) (Ioc 0 t) nnvolume :=
    ((hμω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).mono'
      ((((hg_pred n).mul hX.stronglyPredictable_drift).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_deriv_smoothAbs_le_one (hε_pos n) a _)
          (abs_nonneg _)).trans_eq (one_mul _))
  have hG''_cont : Continuous (deriv (deriv (smoothAbs (ε n) a))) :=
    ((contDiff_smoothAbs (n := 2) (hε_pos n) a).deriv' (n := 1)).continuous_deriv_one
  have hi2 : IntegrableOn
      (fun s ↦ (1 / 2) * deriv (deriv (smoothAbs (ε n) a)) (X s ω) * (σ s ω) ^ 2)
      (Ioc 0 t) nnvolume :=
    (integrableOn_continuous_mul (continuous_const (y := (1 / 2 : ℝ)).mul (hG''_cont.comp hcX))
      (hσsqω t) fun _ ↦ sq_nonneg _).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]) measurableSet_Ioc
  change smoothAbs (ε n) a (X t ω) = smoothAbs (ε n) a (X 0 ω) +
    (∫ s in Ioc 0 t, (g n s ω * μ s ω +
      (1 / 2) * deriv (deriv (smoothAbs (ε n) a)) (X s ω) * (σ s ω) ^ 2) ∂nnvolume) +
    hW.localItoIntegral (fun s ω' ↦ g n s ω' * σ s ω') t ω at hω
  rw [integral_add hi1 hi2] at hω; linarith

private lemma ae_rational_localTime_props (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ q₁ q₂ : ℚ, (q₁ : ℝ).toNNReal ≤ (q₂ : ℝ).toNNReal →
      IsItoProcess.localTime hX a (q₁ : ℝ).toNNReal ω ≤
        IsItoProcess.localTime hX a (q₂ : ℝ).toNNReal ω ∧
      ((∀ u ∈ Icc (q₁ : ℝ).toNNReal (q₂ : ℝ).toNNReal, X u ω ≠ a) →
        IsItoProcess.localTime hX a (q₂ : ℝ).toNNReal ω =
          IsItoProcess.localTime hX a (q₁ : ℝ).toNNReal ω) := by
  let ε (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hε_eq (n : ℕ) : ε n = (1 / 2 : ℝ) ^ n := by
    dsimp [ε]; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hε_pos (n : ℕ) : 0 < ε n := by rw [hε_eq]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).congr
      fun n ↦ (hε_eq n).symm
  let J (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := ∫ s in Ioc 0 t,
    (1 / 2) * deriv (deriv (smoothAbs (ε n) a)) (X s ω) * (σ s ω) ^ 2 ∂nnvolume
  have hpair (p : ℚ × ℚ) : ∀ᵐ ω ∂P, (p.1 : ℝ).toNNReal ≤ (p.2 : ℝ).toNNReal →
      IsItoProcess.localTime hX a (p.1 : ℝ).toNNReal ω ≤
        IsItoProcess.localTime hX a (p.2 : ℝ).toNNReal ω ∧
      ((∀ u ∈ Icc (p.1 : ℝ).toNNReal (p.2 : ℝ).toNNReal, X u ω ≠ a) →
        IsItoProcess.localTime hX a (p.2 : ℝ).toNNReal ω =
          IsItoProcess.localTime hX a (p.1 : ℝ).toNNReal ω) := by
    let u : ℝ≥0 := (p.1 : ℝ).toNNReal
    let v : ℝ≥0 := (p.2 : ℝ).toNNReal
    by_cases huv : u ≤ v
    · obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_sub_real
        (tendstoInMeasure_mollifier_localTime hX a hε_pos hε_lim v)
        (tendstoInMeasure_mollifier_localTime hX a hε_pos hε_lim u)).exists_seq_tendsto_ae
      filter_upwards [hae, hX.ae_continuous_X,
        hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with ω hlim hcX hσsq _
      have hint_J (n : ℕ) : IntegrableOn
          (fun s ↦ (1 / 2) * deriv (deriv (smoothAbs (ε n) a)) (X s ω) * (σ s ω) ^ 2)
          (Ioc 0 v) nnvolume :=
        integrableOn_continuous_mul (continuous_const.mul
          (((contDiff_smoothAbs (n := 2) (hε_pos n) a).deriv' (n := 1)).continuous_deriv_one.comp
            hcX)) (hσsq v) fun _ ↦ sq_nonneg _
      have hdiff_J (n : ℕ) : J n v ω - J n u ω = ∫ s in Ioc u v,
          (1 / 2) * deriv (deriv (smoothAbs (ε n) a)) (X s ω) * (σ s ω) ^ 2 ∂nnvolume := by
        dsimp [J]; rw [← Ioc_union_Ioc_eq_Ioc zero_le huv, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hint_J n).mono_set (Ioc_subset_Ioc_right huv))
          ((hint_J n).mono_set (Ioc_subset_Ioc_left zero_le))]; ring
      have hnn (k : ℕ) : 0 ≤ J (φ k) v ω - J (φ k) u ω := by
        rw [hdiff_J]; exact integral_nonneg fun _ ↦ mul_nonneg
          (mul_nonneg (by norm_num) (deriv_deriv_smoothAbs_nonneg (hε_pos _) a _)) (sq_nonneg _)
      refine ⟨sub_nonneg.mp (ge_of_tendsto hlim (.of_forall hnn)), fun hne ↦ ?_⟩
      rcases eq_or_lt_of_le huv with h_eq | hlt
      · change IsItoProcess.localTime hX a v ω = IsItoProcess.localTime hX a u ω; rw [h_eq]
      · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
          (nonempty_Icc.mpr huv) (hcX.sub continuous_const).abs.continuousOn
        let δ : ℝ := |X s₀ ω - a|
        have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hne s₀ hs₀_mem))
        have hJ_zero : Tendsto (fun k ↦ J (φ k) v ω - J (φ k) u ω) atTop (𝓝 0) := by
          refine squeeze_zero hnn (fun k ↦ ?_)
            (by simpa using (((hε_lim.comp hφ.tendsto_atTop).pow 2).div_const
              (2 * δ ^ 3)).mul_const (∫ s in Ioc u v, (σ s ω) ^ 2 ∂nnvolume))
          rw [hdiff_J]
          have hσ_uv : IntegrableOn (fun s ↦ (σ s ω) ^ 2) (Ioc u v) nnvolume :=
            (hσsq v).mono_set (Ioc_subset_Ioc_left zero_le)
          refine (setIntegral_mono_on ((hint_J (φ k)).mono_set (Ioc_subset_Ioc_left zero_le))
            (hσ_uv.const_mul ((ε (φ k)) ^ 2 / (2 * δ ^ 3))) measurableSet_Ioc
            fun s hs ↦ ?_).trans_eq (integral_const_mul _ _)
          have hδ_le : δ ≤ |X s ω - a| := hs₀_min ⟨hs.1.le, hs.2⟩
          have hsqrt_le : δ ≤ Real.sqrt ((X s ω - a) ^ 2 + (ε (φ k)) ^ 2) := by
            refine hδ_le.trans ?_
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε (φ k))])
          rw [deriv_deriv_smoothAbs (hε_pos (φ k))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [one_div_mul_eq_div, div_div, mul_comm _ (2 : ℝ)]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hsqrt_le 3) (by norm_num))
        linarith [tendsto_nhds_unique hlim hJ_zero]
    · exact .of_forall fun _ h ↦ absurd h huv
  exact (ae_all_iff.mpr hpair).mono fun ω hω q₁ q₂ hle ↦ hω (q₁, q₂) hle

private lemma exists_rat_pair_close {f : ℝ≥0 → ℝ} (hf : Continuous f) {s t : ℝ≥0} (hlt : s < t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₁ q₂ : ℚ, s ≤ (q₁ : ℝ).toNNReal ∧ (q₁ : ℝ).toNNReal ≤ (q₂ : ℝ).toNNReal ∧
      (q₂ : ℝ).toNNReal ≤ t ∧ |f (q₁ : ℝ).toNNReal - f s| < δ / 2 ∧
      |f (q₂ : ℝ).toNNReal - f t| < δ / 2 := by
  obtain ⟨r₁, hr₁_gt, hr₁_close⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := s)) (δ / 2) (half_pos hδ)
  obtain ⟨r₂, hr₂_gt, hr₂_close⟩ :=
    Metric.continuousAt_iff.mp (hf.continuousAt (x := t)) (δ / 2) (half_pos hδ)
  have hst_r : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
  let d₁ : ℝ := min (r₁ / 2) (((t : ℝ) - s) / 3)
  let d₂ : ℝ := min (r₂ / 2) (((t : ℝ) - s) / 3)
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hr₁_gt) (by linarith)
  have hd₂_pos : 0 < d₂ := lt_min (half_pos hr₂_gt) (by linarith)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + d₁ by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show (t : ℝ) - d₂ < (t : ℝ) by linarith)
  have hq₁_nn : 0 ≤ (q₁ : ℝ) := s.coe_nonneg.trans hq₁_lo.le
  have hq₂_nn : 0 ≤ (q₂ : ℝ) := by
    have : d₂ ≤ ((t : ℝ) - s) / 3 := min_le_right _ _
    linarith [s.coe_nonneg]
  have hq₁_s : dist ((q₁ : ℝ).toNNReal) s < r₁ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq₁_nn, abs_of_pos (sub_pos.mpr hq₁_lo)]
    linarith [min_le_left (r₁ / 2) (((t : ℝ) - s) / 3)]
  have hq₂_t : dist ((q₂ : ℝ).toNNReal) t < r₂ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hq₂_nn, abs_sub_comm, abs_of_pos (sub_pos.mpr hq₂_hi)]
    linarith [min_le_left (r₂ / 2) (((t : ℝ) - s) / 3)]
  refine ⟨q₁, q₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq₁_nn]; exact hq₁_lo.le
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq₁_nn, Real.coe_toNNReal _ hq₂_nn]
    linarith [min_le_right (r₁ / 2) (((t : ℝ) - s) / 3), min_le_right (r₂ / 2) (((t : ℝ) - s) / 3)]
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq₂_nn]; exact hq₂_hi.le
  · simpa only [Real.dist_eq] using hr₁_close hq₁_s
  · simpa only [Real.dist_eq] using hr₂_close hq₂_t

/-- **Pathwise monotonicity of local time**: `t ↦ hX.localTime a t ω` is monotone nondecreasing on
`ℝ≥0` for `P`-almost every `ω`. -/
theorem IsItoProcess.ae_monotone_localTime (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ IsItoProcess.localTime hX a t ω) := by
  filter_upwards [ae_rational_localTime_props hX a,
    IsItoProcess.ae_continuous_localTime hX a] with ω hrat hcont
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨q₁, q₂, -, hq_le, -, hc1, hc2⟩ := exists_rat_pair_close hcont hlt hδ
    linarith [(hrat q₁ q₂ hq_le).1, (abs_lt.mp hc1).1, (abs_lt.mp hc1).2,
      (abs_lt.mp hc2).1, (abs_lt.mp hc2).2]

/-- **Nonnegativity of local time**: `0 ≤ hX.localTime a t ω` for all `t : ℝ≥0`, `P`-a.s. -/
theorem IsItoProcess.ae_localTime_nonneg (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ IsItoProcess.localTime hX a t ω := by
  filter_upwards [IsItoProcess.localTime_zero hX a,
    IsItoProcess.ae_monotone_localTime hX a] with ω h0 hmono t
  dsimp only [Pi.zero_apply] at h0; exact h0 ▸ hmono (zero_le : 0 ≤ t)

/-- **Flatness of local time off `{X = a}`**: outside one `P`-null set, for every interval `[s, t]`
on which `X u ω ≠ a` for all `u ∈ [s, t]`, `hX.localTime a t ω = hX.localTime a s ω`. -/
theorem IsItoProcess.ae_localTime_eq_of_forall_ne (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → (∀ u ∈ Icc s t, X u ω ≠ a) →
      IsItoProcess.localTime hX a t ω = IsItoProcess.localTime hX a s ω := by
  filter_upwards [ae_rational_localTime_props hX a, IsItoProcess.ae_continuous_localTime hX a,
    IsItoProcess.ae_monotone_localTime hX a] with ω hrat hcont hmono s t hst hne
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rfl
  · apply le_antisymm _ (hmono hst)
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨q₁, q₂, hs_q₁, hq_le, hq₂_t, hc1, hc2⟩ := exists_rat_pair_close hcont hlt hδ
    have hflat_q := (hrat q₁ q₂ hq_le).2 fun u hu ↦ hne u ⟨hs_q₁.trans hu.1, hu.2.trans hq₂_t⟩
    linarith [(abs_lt.mp hc1).1, (abs_lt.mp hc1).2, (abs_lt.mp hc2).1, (abs_lt.mp hc2).2]

/-! #### Call `(X - a)_+` and Put `(a - X)_+` Tanaka formulas and sticky-boundary indicators -/

/-- **Call `(X - a)_+` Tanaka formula**: up to `P`-indistinguishability,
`max (X_t - a) 0 = max (X_0 - a) 0 + ∫₀ᵗ ½(1 + symmSign(X_s - a)) dX_s + ½ L^a_t(X)`. -/
theorem IsItoProcess.posPart_sub_eq_add_localTime_indist
    (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    (fun t ω ↦ max (X t ω - a) 0) ≡ᵐ[P] fun t ω ↦
      max (X 0 ω - a) 0 +
        (∫ s in Ioc 0 t, (1 / 2) * (1 + symmSign (X s ω - a)) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (1 / 2) * (1 + symmSign (X s ω' - a)) * σ s ω') t ω +
        (1 / 2) * IsItoProcess.localTime hX a t ω := by
  have hW := hX.isFilteredPreBrownian
  have hsgn_loc := IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX a
  have hsum_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ σ s ω + symmSign (X s ω - a) * σ s ω) :=
    hX.locallyBrownianIntegrable_diff.add hsgn_loc
  have hlin1 := hX.isFilteredPreBrownian.localItoIntegral_const_mul_indist
    hX.ae_continuous_W (1 / 2) hsum_loc
  have hlin2 := hX.isFilteredPreBrownian.localItoIntegral_add_indist hX.ae_continuous_W
    hX.locallyBrownianIntegrable_diff hsgn_loc
  rw [show (fun s ω ↦ (1 / 2) * (1 + symmSign (X s ω - a)) * σ s ω) =
    fun s ω ↦ (1 / 2) * (σ s ω + symmSign (X s ω - a) * σ s ω) by ext s ω; ring]
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift,
    IsItoProcess.ae_integrableOn_symmSign_mul_drift hX a, hlin1, hlin2] with ω hXω hd1 hd2 hl1 hl2 t
  have hmax (y : ℝ) : max y 0 = (1 / 2) * (|y| + y) := by
    rcases le_total 0 y with hy | hy <;>
      [rw [max_eq_left hy, abs_of_nonneg hy]; rw [max_eq_right hy, abs_of_nonpos hy]] <;> ring
  have hint_eq : (∫ s in Ioc 0 t, (1 / 2) * (1 + symmSign (X s ω - a)) * μ s ω ∂nnvolume) =
      (1 / 2) * ((∫ s in Ioc 0 t, μ s ω ∂nnvolume) +
        ∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) := by
    rw [← integral_add (hd1 t) (hd2 t), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hl2t : hX.isFilteredPreBrownian.localItoIntegral
      (fun s ω' ↦ σ s ω' + symmSign (X s ω' - a) * σ s ω') t ω =
      hX.isFilteredPreBrownian.localItoIntegral σ t ω +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ symmSign (X s ω' - a) * σ s ω') t ω := hl2 t
  have hl1t := hl1 t
  rw [hmax (X t ω - a), hmax (X 0 ω - a), IsItoProcess.abs_sub_eq_add_localTime hX a t ω, hXω t,
    hint_eq, hl1t, hl2t]
  ring

/-- **Put `(a - X)_+` Tanaka formula**: up to `P`-indistinguishability,
`max (a - X_t) 0 = max (a - X_0) 0 - ∫₀ᵗ ½(1 - symmSign(X_s - a)) dX_s + ½ L^a_t(X)`. -/
theorem IsItoProcess.posPart_const_sub_eq_add_localTime_indist
    (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ) :
    (fun t ω ↦ max (a - X t ω) 0) ≡ᵐ[P] fun t ω ↦
      max (a - X 0 ω) 0 -
        (∫ s in Ioc 0 t, (1 / 2) * (1 - symmSign (X s ω - a)) * μ s ω ∂nnvolume) -
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (1 / 2) * (1 - symmSign (X s ω' - a)) * σ s ω') t ω +
        (1 / 2) * IsItoProcess.localTime hX a t ω := by
  have hsgn_loc := IsItoProcess.locallyBrownianIntegrable_symmSign_mul_diff hX a
  have hsub_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ σ s ω - symmSign (X s ω - a) * σ s ω) :=
    hX.locallyBrownianIntegrable_diff.sub hsgn_loc
  have hlin1 := hX.isFilteredPreBrownian.localItoIntegral_const_mul_indist
    hX.ae_continuous_W (1 / 2) hsub_loc
  have hlin2 := hX.isFilteredPreBrownian.localItoIntegral_sub_indist hX.ae_continuous_W
    hX.locallyBrownianIntegrable_diff hsgn_loc
  rw [show (fun s ω ↦ (1 / 2) * (1 - symmSign (X s ω - a)) * σ s ω) =
    fun s ω ↦ (1 / 2) * (σ s ω - symmSign (X s ω - a) * σ s ω) by ext s ω; ring]
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift,
    IsItoProcess.ae_integrableOn_symmSign_mul_drift hX a, hlin1, hlin2] with ω hXω hd1 hd2 hl1 hl2 t
  have hmax (y : ℝ) : max (-y) 0 = (1 / 2) * (|y| - y) := by
    rcases le_total 0 y with hy | hy <;>
      [rw [max_eq_right (neg_nonpos.mpr hy), abs_of_nonneg hy];
       rw [max_eq_left (neg_nonneg.mpr hy), abs_of_nonpos hy]] <;> ring
  have hint_eq : (∫ s in Ioc 0 t, (1 / 2) * (1 - symmSign (X s ω - a)) * μ s ω ∂nnvolume) =
      (1 / 2) * ((∫ s in Ioc 0 t, μ s ω ∂nnvolume) -
        ∫ s in Ioc 0 t, symmSign (X s ω - a) * μ s ω ∂nnvolume) := by
    rw [← integral_sub (hd1 t) (hd2 t), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hl2t : hX.isFilteredPreBrownian.localItoIntegral
      (fun s ω' ↦ σ s ω' - symmSign (X s ω' - a) * σ s ω') t ω =
      hX.isFilteredPreBrownian.localItoIntegral σ t ω -
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ symmSign (X s ω' - a) * σ s ω') t ω := hl2 t
  have hl1t := hl1 t
  rw [show a - X t ω = -(X t ω - a) by ring, show a - X 0 ω = -(X 0 ω - a) by ring,
    hmax (X t ω - a), hmax (X 0 ω - a), IsItoProcess.abs_sub_eq_add_localTime hX a t ω, hXω t,
    hint_eq, hl1t, hl2t]
  ring

/-- **Sticky-boundary Call-integral equivalence**: whenever `X_s = a → μ_s = 0 ∧ σ_s = 0` holds
pathwise `P`-almost surely (even if `{s | X_s = a}` has positive Lebesgue measure), the symmetric
Call subgradient integral agrees up to `P`-indistinguishability with BOTH the right-derivative
`(Ici a).indicator 1` integral AND the `(Ioi a).indicator 1` integral, yielding both asymmetric
Tanaka decompositions for `max (X_t - a) 0`. -/
theorem IsItoProcess.call_integral_eq_indicator_Ici_and_Ioi_indist
    (hX : IsItoProcess ℱ W P X μ σ) (a : ℝ)
    (hvanish : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, X s ω = a → μ s ω = 0 ∧ σ s ω = 0) :
    ((fun t ω ↦
        (∫ s in Ioc 0 t, (1 / 2) * (1 + symmSign (X s ω - a)) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (1 / 2) * (1 + symmSign (X s ω' - a)) * σ s ω') t ω) ≡ᵐ[P]
      fun t ω ↦
        (∫ s in Ioc 0 t, (Ici a).indicator (1 : ℝ → ℝ) (X s ω) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (Ici a).indicator (1 : ℝ → ℝ) (X s ω') * σ s ω') t ω) ∧
    ((fun t ω ↦
        (∫ s in Ioc 0 t, (1 / 2) * (1 + symmSign (X s ω - a)) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (1 / 2) * (1 + symmSign (X s ω' - a)) * σ s ω') t ω) ≡ᵐ[P]
      fun t ω ↦
        (∫ s in Ioc 0 t, (Ioi a).indicator (1 : ℝ → ℝ) (X s ω) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (Ioi a).indicator (1 : ℝ → ℝ) (X s ω') * σ s ω') t ω) ∧
    ((fun t ω ↦ max (X t ω - a) 0) ≡ᵐ[P] fun t ω ↦
      max (X 0 ω - a) 0 +
        (∫ s in Ioc 0 t, (Ici a).indicator (1 : ℝ → ℝ) (X s ω) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (Ici a).indicator (1 : ℝ → ℝ) (X s ω') * σ s ω') t ω +
        (1 / 2) * IsItoProcess.localTime hX a t ω) ∧
    ((fun t ω ↦ max (X t ω - a) 0) ≡ᵐ[P] fun t ω ↦
      max (X 0 ω - a) 0 +
        (∫ s in Ioc 0 t, (Ioi a).indicator (1 : ℝ → ℝ) (X s ω) * μ s ω ∂nnvolume) +
        hX.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ (Ioi a).indicator (1 : ℝ → ℝ) (X s ω') * σ s ω') t ω +
        (1 / 2) * IsItoProcess.localTime hX a t ω) := by
  have hW := hX.isFilteredPreBrownian
  have hsym_p : IsStronglyPredictable ℱ (fun s ω ↦ (1 / 2) * (1 + symmSign (X s ω - a))) :=
    ((stronglyMeasurable_const (b := (1 : ℝ))).add
      (IsItoProcess.isStronglyPredictable_symmSign_sub hX a)).const_mul (1 / 2)
  have hsym_loc := locallyBrownianIntegrable_mul_of_bdd hsym_p zero_le_one (fun s ω ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hb := abs_symmSign_le_one (X s ω - a)
      have htri := abs_add_le (1 : ℝ) (symmSign (X s ω - a))
      rw [abs_one] at htri
      linarith [(abs_le.mp hb).1, (abs_le.mp hb).2])
    hX.locallyBrownianIntegrable_diff
  have hind_pred {S : Set ℝ} (hS : MeasurableSet S) :
      IsStronglyPredictable ℱ (fun s ω ↦ S.indicator (1 : ℝ → ℝ) (X s ω) * σ s ω) :=
    ((((measurable_const (a := (1 : ℝ))).indicator hS).comp
      hX.isStronglyPredictable_X.measurable).stronglyMeasurable).mul
      hX.locallyBrownianIntegrable_diff.isStronglyPredictable
  have hpt_eq {x m v : ℝ} (h0 : x = a → m = 0 ∧ v = 0) :
      ((1 / 2) * (1 + symmSign (x - a)) * m = (Ici a).indicator (1 : ℝ → ℝ) x * m ∧
        (1 / 2) * (1 + symmSign (x - a)) * v = (Ici a).indicator (1 : ℝ → ℝ) x * v) ∧
      ((1 / 2) * (1 + symmSign (x - a)) * m = (Ioi a).indicator (1 : ℝ → ℝ) x * m ∧
        (1 / 2) * (1 + symmSign (x - a)) * v = (Ioi a).indicator (1 : ℝ → ℝ) x * v) := by
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [symmSign_of_neg (sub_lt_zero.mpr hlt), indicator_of_notMem (notMem_Ici.mpr hlt),
        indicator_of_notMem (notMem_Ioi.mpr hlt.le)]; norm_num
    · obtain ⟨rfl, rfl⟩ := h0 rfl; simp
    · rw [symmSign_of_pos (sub_pos.mpr hgt), indicator_of_mem (mem_Ici.mpr hgt.le),
        indicator_of_mem (mem_Ioi.mpr hgt)]; norm_num
  have hIto_Ici := hW.localItoIntegral_congr_indist hX.ae_continuous_W hsym_loc
    (hind_pred measurableSet_Ici) fun _ ↦
      hvanish.mono fun ω hω ↦ .of_forall fun s ↦ (hpt_eq (hω s)).1.2
  have hIto_Ioi := hW.localItoIntegral_congr_indist hX.ae_continuous_W hsym_loc
    (hind_pred measurableSet_Ioi) fun _ ↦
      hvanish.mono fun ω hω ↦ .of_forall fun s ↦ (hpt_eq (hω s)).2.2
  have h1 : (fun t ω ↦
        (∫ s in Ioc 0 t, (1 / 2) * (1 + symmSign (X s ω - a)) * μ s ω ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ (1 / 2) * (1 + symmSign (X s ω' - a)) * σ s ω') t ω)
      ≡ᵐ[P] fun t ω ↦
        (∫ s in Ioc 0 t, (Ici a).indicator (1 : ℝ → ℝ) (X s ω) * μ s ω ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ (Ici a).indicator (1 : ℝ → ℝ) (X s ω') * σ s ω') t ω := by
    filter_upwards [hvanish, hIto_Ici] with ω hω hIw t
    rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (hpt_eq (hω s)).1.1, hIw t]
  have h2 : (fun t ω ↦
        (∫ s in Ioc 0 t, (1 / 2) * (1 + symmSign (X s ω - a)) * μ s ω ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ (1 / 2) * (1 + symmSign (X s ω' - a)) * σ s ω') t ω)
      ≡ᵐ[P] fun t ω ↦
        (∫ s in Ioc 0 t, (Ioi a).indicator (1 : ℝ → ℝ) (X s ω) * μ s ω ∂nnvolume) +
        hW.localItoIntegral (fun s ω' ↦ (Ioi a).indicator (1 : ℝ → ℝ) (X s ω') * σ s ω') t ω := by
    filter_upwards [hvanish, hIto_Ioi] with ω hω hIw t
    rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (hpt_eq (hω s)).2.1, hIw t]
  refine ⟨h1, h2, ?_, ?_⟩
  · filter_upwards [IsItoProcess.posPart_sub_eq_add_localTime_indist hX a, h1] with ω hcall heq t
    linarith [hcall t, heq t]
  · filter_upwards [IsItoProcess.posPart_sub_eq_add_localTime_indist hX a, h2] with ω hcall heq t
    linarith [hcall t, heq t]

end LocalTimeAndTanaka

/-! ### 3. `C²` monotone diffeomorphism scaling of local time & Skorokhod reflection -/

section DiffeomorphismAndSkorokhod

private lemma c2_taylor_on_Icc {U : Set ℝ} (hU : IsOpen U) {a r M₂ : ℝ} (hr : 0 < r)
    (hM₂_pos : 0 < M₂) (hsub : Icc (a - r) (a + r) ⊆ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hb_d2 : ∀ y ∈ Icc (a - r) (a + r), |deriv (deriv f) y| ≤ M₂) {x : ℝ} (hx : |x - a| ≤ r) :
    |deriv f x - deriv f a| ≤ M₂ * |x - a| ∧
      |f x - f a - deriv f a * (x - a)| ≤ M₂ * (x - a) ^ 2 := by
  have hf'_cd : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hconv : Convex ℝ (Icc (a - r) (a + r)) := convex_Icc _ _
  have ha_mem : a ∈ Icc (a - r) (a + r) := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ Icc (a - r) (a + r) :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have hlip_on {y : ℝ} (hy : y ∈ Icc (a - r) (a + r)) : |deriv f y - deriv f a| ≤ M₂ * |y - a| := by
    simpa only [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hf'_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hz)))
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hb_d2 z hz) ha_mem hy
  refine ⟨hlip_on hx_mem, ?_⟩
  let g : ℝ → ℝ := fun y ↦ f y - f a - deriv f a * (y - a)
  have hsub_xa : Icc (min x a) (max x a) ⊆ Icc (a - r) (a + r) :=
    Icc_subset_Icc (le_min hx_mem.1 ha_mem.1) (max_le hx_mem.2 ha_mem.2)
  have hg_diff (y : ℝ) (hy : y ∈ Icc (min x a) (max x a)) :
      HasDerivAt g (deriv f y - deriv f a) y := by
    have hf_da := ((hf.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
      (hU.mem_nhds (hsub (hsub_xa hy)))).hasDerivAt
    have hlin : HasDerivAt (fun z : ℝ ↦ deriv f a * (z - a)) (deriv f a) y := by
      simpa using ((hasDerivAt_id' y).sub_const a).const_mul (deriv f a)
    exact (hf_da.sub_const (f a)).sub hlin
  have hbd := (convex_Icc (min x a) (max x a)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (hg_diff y hy).differentiableAt)
    (fun y hy ↦ by
      rw [(hg_diff y hy).deriv, Real.norm_eq_abs]
      have hy_le : |y - a| ≤ |x - a| := by
        rcases le_total x a with hxa | hax
        · rw [min_eq_left hxa, max_eq_right hxa] at hy
          rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hxa)]
          linarith [hy.1]
        · rw [min_eq_right hax, max_eq_left hax] at hy
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hax)]
          linarith [hy.2]
      exact (hlip_on (hsub_xa hy)).trans (mul_le_mul_of_nonneg_left hy_le hM₂_pos.le))
    ⟨min_le_right x a, le_max_right x a⟩ ⟨min_le_left x a, le_max_left x a⟩
  have hga : g a = 0 := by simp [g]
  rw [hga, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hbd
  exact hbd.trans_eq (by rw [← sq_abs]; ring)

private lemma kernel_diff_near {a r M₁ M₂ : ℝ} {f : ℝ → ℝ}
    (hf'_pos : 0 < deriv f a) (hM₁_pos : 0 < M₁) (hM₂_pos : 0 < M₂)
    (hr_bd : r ≤ deriv f a / (2 * M₂)) {x δ : ℝ} (hx : |x - a| ≤ r) (hδ : 0 < δ)
    (hf'x_bd : |deriv f x| ≤ M₁) (hf'a_bd : deriv f a ≤ M₁)
    (hf'_lip : |deriv f x - deriv f a| ≤ M₂ * |x - a|)
    (hg_lip : |f x - f a - deriv f a * (x - a)| ≤ M₂ * (x - a) ^ 2) :
    |deriv (deriv (smoothAbs (deriv f a * δ) (f a))) (f x) * (deriv f x) ^ 2 -
      deriv f a * deriv (deriv (smoothAbs δ a)) x| ≤
      16 * M₁ * M₂ / deriv f a + 100 * M₂ := by
  let u : ℝ := (f x - f a) / deriv f a
  have hu_err : |u - (x - a)| ≤ (M₂ / deriv f a) * (x - a) ^ 2 := by
    have heq : u - (x - a) = (f x - f a - deriv f a * (x - a)) / deriv f a := by
      dsimp [u]; have := hf'_pos.ne'; field_simp
    rw [heq, abs_div, abs_of_pos hf'_pos, div_le_iff₀ hf'_pos]
    exact hg_lip.trans_eq (by have := hf'_pos.ne'; field_simp)
  have hhalf_bd : (M₂ / deriv f a) * |x - a| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hx.trans hr_bd) (by positivity)).trans_eq
      (by have := hf'_pos.ne'; have := hM₂_pos.ne'; field_simp)
  have hu_diff_half : |u - (x - a)| ≤ (1 / 2) * |x - a| := by
    calc |u - (x - a)| ≤ (M₂ / deriv f a) * |x - a| ^ 2 := by rw [← sq_abs] at hu_err; exact hu_err
      _ = ((M₂ / deriv f a) * |x - a|) * |x - a| := by ring
      _ ≤ (1 / 2) * |x - a| := mul_le_mul_of_nonneg_right hhalf_bd (abs_nonneg _)
  have hu_lo : (1 / 2) * |x - a| ≤ |u| := by
    have h1 := abs_sub_abs_le_abs_sub (x - a) u
    rw [abs_sub_comm (x - a) u] at h1; linarith
  have hu_hi : |u| ≤ (3 / 2) * |x - a| := by
    have := abs_add_le (x - a) (u - (x - a)); rw [add_sub_cancel] at this; linarith
  let p : ℝ := Real.sqrt (u ^ 2 + δ ^ 2)
  let q : ℝ := Real.sqrt ((x - a) ^ 2 + δ ^ 2)
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hp_lo : (1 / 2) * q ≤ p := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hu_lo 2
    rw [sq_abs] at this; nlinarith [sq_abs (x - a)]
  have hp_hi : p ≤ (3 / 2) * q := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := pow_le_pow_left₀ (abs_nonneg _) hu_hi 2
    rw [sq_abs] at this; nlinarith [sq_abs (x - a)]
  have hkerY : deriv (deriv (smoothAbs (deriv f a * δ) (f a))) (f x) * (deriv f x) ^ 2 =
      ((deriv f x) ^ 2 / deriv f a) * (δ ^ 2 / p ^ 3) := by
    rw [deriv_deriv_smoothAbs (mul_pos hf'_pos hδ)]
    have hs : Real.sqrt ((f x - f a) ^ 2 + (deriv f a * δ) ^ 2) = deriv f a * p := by
      rw [show (f x - f a) ^ 2 + (deriv f a * δ) ^ 2 = (deriv f a) ^ 2 * (u ^ 2 + δ ^ 2) by
        dsimp [u]; have := hf'_pos.ne'; field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf'_pos.le]
    rw [hs]; have := hf'_pos.ne'; have := hp_pos.ne'; field_simp
  rw [hkerY, deriv_deriv_smoothAbs hδ]
  change |((deriv f x) ^ 2 / deriv f a) * (δ ^ 2 / p ^ 3) - deriv f a * (δ ^ 2 / q ^ 3)| ≤ _
  rw [show ((deriv f x) ^ 2 / deriv f a) * (δ ^ 2 / p ^ 3) - deriv f a * (δ ^ 2 / q ^ 3) =
    (((deriv f x) ^ 2 - (deriv f a) ^ 2) / deriv f a) * (δ ^ 2 / p ^ 3) +
      deriv f a * δ ^ 2 * (1 / p ^ 3 - 1 / q ^ 3) by have := hf'_pos.ne'; field_simp; ring]
  have hp3 : (1 / 8) * q ^ 3 ≤ p ^ 3 :=
    (by ring : (1 / 8 : ℝ) * q ^ 3 = ((1 / 2) * q) ^ 3) ▸
      pow_le_pow_left₀ (by positivity) hp_lo 3
  have hxa_le_q : |x - a| ≤ q := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hδ2_le_q2 : δ ^ 2 ≤ q ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (x - a)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hnum : |(deriv f x) ^ 2 - (deriv f a) ^ 2| ≤ 2 * M₁ * M₂ * |x - a| := by
      rw [show (deriv f x) ^ 2 - (deriv f a) ^ 2 =
        (deriv f x + deriv f a) * (deriv f x - deriv f a) by ring, abs_mul]
      have hsum : |deriv f x + deriv f a| ≤ 2 * M₁ :=
        (abs_add_le _ _).trans (by rw [abs_of_pos hf'_pos]; linarith)
      exact (mul_le_mul hsum hf'_lip (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hxa_q : |x - a| * δ ^ 2 ≤ q ^ 3 :=
      (mul_le_mul hxa_le_q hδ2_le_q2 (sq_nonneg _) hq_pos.le).trans_eq (by ring)
    rw [abs_mul, abs_div, abs_of_pos hf'_pos, abs_div, abs_of_pos (sq_pos_of_pos hδ),
      abs_of_pos (pow_pos hp_pos 3)]
    calc |(deriv f x) ^ 2 - (deriv f a) ^ 2| / deriv f a * (δ ^ 2 / p ^ 3)
        ≤ (2 * M₁ * M₂ * |x - a| / deriv f a) * (δ ^ 2 / ((1 / 8) * q ^ 3)) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum hf'_pos.le)
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hp3)
            (by positivity) (by positivity)
      _ = (16 * M₁ * M₂ / deriv f a) * ((|x - a| * δ ^ 2) / q ^ 3) := by ring
      _ ≤ 16 * M₁ * M₂ / deriv f a := by
          simpa using mul_le_mul_of_nonneg_left
            ((div_le_one (pow_pos hq_pos 3)).mpr hxa_q) (by positivity)
  · have halg : 1 / p ^ 3 - 1 / q ^ 3 =
        ((x - a - u) * (x - a + u)) * (q ^ 2 + p * q + p ^ 2) /
          (p ^ 3 * q ^ 3 * (q + p)) := by
      have hp2 : p ^ 2 = u ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
      have hq2 : q ^ 2 = (x - a) ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
      have hnum : (q ^ 3 - p ^ 3) * (q + p) =
          (x - a - u) * (x - a + u) * (q ^ 2 + p * q + p ^ 2) := by
        calc (q ^ 3 - p ^ 3) * (q + p)
            = (q ^ 2 - p ^ 2) * (q ^ 2 + p * q + p ^ 2) := by ring
          _ = (x - a - u) * (x - a + u) * (q ^ 2 + p * q + p ^ 2) := by rw [hq2, hp2]; ring
      have := hp_pos.ne'; have := hq_pos.ne'; have : q + p ≠ 0 := by positivity
      field_simp; linear_combination hnum
    rw [halg, abs_mul, abs_of_pos (mul_pos hf'_pos (sq_pos_of_pos hδ)), abs_div,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < q ^ 2 + p * q + p ^ 2),
      abs_of_pos (by positivity : 0 < p ^ 3 * q ^ 3 * (q + p))]
    have hq2_top : q ^ 2 + p * q + p ^ 2 ≤ 5 * q ^ 2 := by nlinarith [hp_hi, hq_pos]
    have hpq_bot : (1 / 8) * q ^ 7 ≤ p ^ 3 * q ^ 3 * (q + p) := by
      calc (1 / 8 : ℝ) * q ^ 7 = ((1 / 8) * q ^ 3) * q ^ 3 * q := by ring
        _ ≤ p ^ 3 * q ^ 3 * (q + p) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hp3 (by positivity))
            (by linarith [hp_pos]) hq_pos.le (by positivity)
    have hsum_ux : |x - a + u| ≤ (5 / 2) * |x - a| :=
      (abs_add_le _ _).trans (by linarith [hu_hi])
    have hprod_ux : |x - a - u| * |x - a + u| ≤ (5 / 2) * (M₂ / deriv f a) * |x - a| ^ 3 := by
      rw [abs_sub_comm]
      exact (mul_le_mul hu_err hsum_ux (abs_nonneg _) (by positivity)).trans_eq
        (by rw [← sq_abs]; ring)
    have hxa3_q5 : δ ^ 2 * |x - a| ^ 3 ≤ q ^ 5 :=
      (mul_le_mul hδ2_le_q2 (pow_le_pow_left₀ (abs_nonneg _) hxa_le_q 3)
        (by positivity) (sq_nonneg _)).trans_eq (by ring)
    calc deriv f a * δ ^ 2 * (|x - a - u| * |x - a + u| * (q ^ 2 + p * q + p ^ 2) /
            (p ^ 3 * q ^ 3 * (q + p)))
        ≤ deriv f a * δ ^ 2 * (((5 / 2) * (M₂ / deriv f a) * |x - a| ^ 3) * (5 * q ^ 2) /
            ((1 / 8) * q ^ 7)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (mul_le_mul hprod_ux hq2_top (by positivity) (by positivity))
            (by positivity) hpq_bot) (by positivity)
      _ = 100 * M₂ * ((δ ^ 2 * |x - a| ^ 3) / q ^ 5) := by
          have := hf'_pos.ne'; have := hq_pos.ne'; field_simp; ring
      _ ≤ 100 * M₂ := by
          simpa using mul_le_mul_of_nonneg_left
            ((div_le_one (pow_pos hq_pos 5)).mpr hxa3_q5) (by positivity)

private lemma kernel_diff_bdd_and_tendsto {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) (hf_mono : StrictMonoOn f U)
    (hf'_pos : 0 < deriv f a) {K : Set ℝ} (hK_cpt : IsCompact K) (hKU : K ⊆ U) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x ∈ K,
      |deriv (deriv (smoothAbs (deriv f a * δ) (f a))) (f x) * (deriv f x) ^ 2 -
        deriv f a * deriv (deriv (smoothAbs δ a)) x| ≤ C) ∧
    (∀ x ∈ U, Tendsto (fun δ : ℝ ↦
      deriv (deriv (smoothAbs (deriv f a * δ) (f a))) (f x) * (deriv f x) ^ 2 -
        deriv f a * deriv (deriv (smoothAbs δ a)) x) (𝓝[>] 0) (𝓝 0)) := by
  have hf'_cd : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hf''_cont : ContinuousOn (deriv (deriv f)) U :=
    (hf'_cd.deriv_of_isOpen hU (m := 0) le_rfl).continuousOn
  have hf'_cont : ContinuousOn (deriv f) U := hf'_cd.continuousOn
  refine ⟨?_, fun x hxU ↦ ?_⟩
  · obtain ⟨r₀, hr₀_pos, hball_U⟩ := Metric.isOpen_iff.mp hU a ha
    let r₁ : ℝ := r₀ / 2
    have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
    have hr₁_lt : r₁ < r₀ := half_lt_self hr₀_pos
    have hIcc_U : Icc (a - r₁) (a + r₁) ⊆ U := fun y hy ↦ hball_U <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨M₁_raw, hM₁_raw⟩ :=
      (isCompact_Icc (a := a - r₁) (b := a + r₁)).exists_bound_of_continuousOn
        (hf'_cont.mono hIcc_U)
    obtain ⟨M₂_raw, hM₂_raw⟩ :=
      (isCompact_Icc (a := a - r₁) (b := a + r₁)).exists_bound_of_continuousOn
        (hf''_cont.mono hIcc_U)
    let M₁ : ℝ := max M₁_raw (deriv f a) + 1
    let M₂ : ℝ := max M₂_raw 0 + 1
    have hM₁_pos : 0 < M₁ := by positivity
    have hM₂_pos : 0 < M₂ := by positivity
    let r : ℝ := min r₁ (deriv f a / (2 * M₂))
    have hr_pos : 0 < r := lt_min hr₁_pos (by positivity)
    have hIcc_sub : Icc (a - r) (a + r) ⊆ Icc (a - r₁) (a + r₁) :=
      Icc_subset_Icc (by linarith [min_le_left r₁ (deriv f a / (2 * M₂))])
        (by linarith [min_le_left r₁ (deriv f a / (2 * M₂))])
    have hnear {x : ℝ} (hx : |x - a| ≤ r) {δ : ℝ} (hδ : 0 < δ) :
        |deriv (deriv (smoothAbs (deriv f a * δ) (f a))) (f x) * (deriv f x) ^ 2 -
          deriv f a * deriv (deriv (smoothAbs δ a)) x| ≤
          16 * M₁ * M₂ / deriv f a + 100 * M₂ := by
      have hx_mem : x ∈ Icc (a - r) (a + r) :=
        ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
      obtain ⟨hf'_lip, hg_lip⟩ := c2_taylor_on_Icc hU hr_pos hM₂_pos (hIcc_sub.trans hIcc_U) hf
        (fun y hy ↦ by
          have hb := hM₂_raw y (hIcc_sub hy); dsimp [M₂]; rw [Real.norm_eq_abs] at hb
          exact hb.trans ((le_max_left _ _).trans (by linarith))) hx
      exact kernel_diff_near hf'_pos hM₁_pos hM₂_pos (min_le_right _ _) hx hδ
        (by have hb := hM₁_raw x (hIcc_sub hx_mem); dsimp [M₁]; rw [Real.norm_eq_abs] at hb
            exact hb.trans ((le_max_left _ _).trans (by linarith)))
        (by dsimp [M₁]; linarith [le_max_right M₁_raw (deriv f a)]) hf'_lip hg_lip
    let Kfar : Set ℝ := K ∩ {x : ℝ | r ≤ |x - a|}
    have hKfar_cpt : IsCompact Kfar :=
      hK_cpt.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    by_cases hne_far : Kfar.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hKfar_cpt.exists_isMinOn hne_far
        (((hf.continuousOn.sub continuousOn_const).abs).mono (inter_subset_left.trans hKU))
      let c₀ : ℝ := |f x₀ - f a|
      have hc₀_pos : 0 < c₀ := abs_pos.mpr (sub_ne_zero.mpr fun heq_f ↦ by
        have hne_xa : x₀ ≠ a := fun h ↦ by
          have hr_le : r ≤ |x₀ - a| := hx₀_mem.2
          rw [h, sub_self, abs_zero] at hr_le; linarith
        exact hne_xa (hf_mono.injOn (hKU hx₀_mem.1) ha heq_f))
      obtain ⟨Mf_raw, hMf_raw⟩ := hK_cpt.exists_bound_of_continuousOn (hf'_cont.mono hKU)
      let Cfar : ℝ := (deriv f a) ^ 2 * (max Mf_raw 0) ^ 2 / c₀ ^ 3 + deriv f a / r ^ 3
      let Cnear : ℝ := 16 * M₁ * M₂ / deriv f a + 100 * M₂
      refine ⟨max Cnear Cfar, le_max_of_le_left (by positivity), fun δ hδ hδ1 x hxK ↦ ?_⟩
      by_cases hxr : |x - a| ≤ r
      · exact (hnear hxr hδ).trans (le_max_left _ _)
      · have hc₀_le : c₀ ≤ |f x - f a| := hx₀_min ⟨hxK, le_of_not_ge hxr⟩
        have hsqrt1 : c₀ ≤ Real.sqrt ((f x - f a) ^ 2 + (deriv f a * δ) ^ 2) := by
          refine hc₀_le.trans ?_
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (deriv f a * δ)])
        have hsqrt2 : r ≤ Real.sqrt ((x - a) ^ 2 + δ ^ 2) := by
          refine (le_of_not_ge hxr).trans ?_
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
        have hMf : |deriv f x| ≤ max Mf_raw 0 :=
          (by simpa [Real.norm_eq_abs] using hMf_raw x hxK : |deriv f x| ≤ Mf_raw).trans
            (le_max_left _ _)
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
        refine ((abs_sub _ _).trans ?_).trans (le_max_right _ _)
        rw [deriv_deriv_smoothAbs (mul_pos hf'_pos hδ), deriv_deriv_smoothAbs hδ,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        refine add_le_add ?_ ?_
        · have hdf2 : (deriv f x) ^ 2 ≤ (max Mf_raw 0) ^ 2 := by
            rw [← sq_abs (deriv f x)]; exact pow_le_pow_left₀ (abs_nonneg _) hMf 2
          calc (deriv f a * δ) ^ 2 /
                (Real.sqrt ((f x - f a) ^ 2 + (deriv f a * δ) ^ 2)) ^ 3 * (deriv f x) ^ 2
              ≤ (deriv f a) ^ 2 * 1 / c₀ ^ 3 * (max Mf_raw 0) ^ 2 :=
                mul_le_mul (div_le_div₀ (by positivity)
                  (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hδ2 (sq_nonneg _))
                  (pow_pos hc₀_pos 3) (pow_le_pow_left₀ hc₀_pos.le hsqrt1 3))
                  hdf2 (sq_nonneg _) (by positivity)
            _ = (deriv f a) ^ 2 * (max Mf_raw 0) ^ 2 / c₀ ^ 3 := by ring
        · exact (mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hδ2 (pow_pos hr_pos 3)
            (pow_le_pow_left₀ hr_pos.le hsqrt2 3)) hf'_pos.le).trans_eq (mul_one_div _ _)
    · exact ⟨16 * M₁ * M₂ / deriv f a + 100 * M₂, by positivity, fun δ hδ _ x hxK ↦
        hnear (by by_contra hnot; exact hne_far ⟨x, hxK, (lt_of_not_ge hnot).le⟩) hδ⟩
  · by_cases hxa : x = a
    · subst hxa
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
      dsimp only
      rw [deriv_deriv_smoothAbs (mul_pos hf'_pos hδ), deriv_deriv_smoothAbs hδ]
      simp only [sub_self, zero_pow two_ne_zero, zero_add]
      rw [Real.sqrt_sq (mul_pos hf'_pos hδ).le, Real.sqrt_sq hδ.le]
      have := hf'_pos.ne'; have := hδ.ne'; field_simp; ring
    · have hfx_ne : f x ≠ f a := fun heq ↦ hxa (hf_mono.injOn hxU ha heq)
      have hev : (fun δ : ℝ ↦
            deriv (deriv (smoothAbs (deriv f a * δ) (f a))) (f x) * (deriv f x) ^ 2 -
              deriv f a * deriv (deriv (smoothAbs δ a)) x) =ᶠ[𝓝[>] 0]
          fun δ : ℝ ↦
            (deriv f a * δ) ^ 2 /
                (Real.sqrt ((f x - f a) ^ 2 + (deriv f a * δ) ^ 2)) ^ 3 * (deriv f x) ^ 2 -
              deriv f a * (δ ^ 2 / (Real.sqrt ((x - a) ^ 2 + δ ^ 2)) ^ 3) :=
        eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by
          dsimp only
          rw [deriv_deriv_smoothAbs (mul_pos hf'_pos hδ), deriv_deriv_smoothAbs hδ]
      refine Tendsto.congr' hev.symm ?_
      have hc1 : ContinuousAt (fun δ : ℝ ↦ (deriv f a * δ) ^ 2 /
          (Real.sqrt ((f x - f a) ^ 2 + (deriv f a * δ) ^ 2)) ^ 3 * (deriv f x) ^ 2) 0 := by
        refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) continuousAt_const
        · exact ((continuous_const.mul continuous_id).pow 2).continuousAt
        · exact ((Real.continuous_sqrt.comp (continuous_const.add
            ((continuous_const.mul continuous_id).pow 2))).pow 3).continuousAt
        · rw [mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
          exact pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr hfx_ne))
      have hc2 : ContinuousAt (fun δ : ℝ ↦
          deriv f a * (δ ^ 2 / (Real.sqrt ((x - a) ^ 2 + δ ^ 2)) ^ 3)) 0 := by
        refine continuousAt_const.mul (ContinuousAt.div (continuous_pow 2).continuousAt ?_ ?_)
        · exact ((Real.continuous_sqrt.comp
            (continuous_const.add (continuous_pow 2))).pow 3).continuousAt
        · rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
          exact pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr hxa))
      have h0 : (deriv f a * (0 : ℝ)) ^ 2 /
            (Real.sqrt ((f x - f a) ^ 2 + (deriv f a * 0) ^ 2)) ^ 3 * (deriv f x) ^ 2 -
          deriv f a * ((0 : ℝ) ^ 2 / (Real.sqrt ((x - a) ^ 2 + 0 ^ 2)) ^ 3) = 0 := by simp
      have hlim0 := (hc1.sub hc2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      dsimp only [Pi.sub_apply] at hlim0
      rwa [h0] at hlim0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}

/-- **`C²` monotone diffeomorphism scaling of local time**: if `X` takes values in an open set
`U ⊆ ℝ` almost surely, `a ∈ U`, and `f : ℝ → ℝ` is `C²` and strictly increasing on `U` with
`0 < deriv f a`, then for the transformed Itô process `Y = f ∘ X` (`hX.comp_contDiffOn`),
`L^{f(a)}_t(Y) = f'(a) L^a_t(X)` up to `P`-indistinguishability. -/
theorem IsItoProcess.localTime_comp_contDiffOn (hX : IsItoProcess ℱ W P X μ σ)
    {U : Set ℝ} (hU : IsOpen U) {a : ℝ} (ha : a ∈ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) (hf_mono : StrictMonoOn f U)
    (hf'_pos : 0 < deriv f a) (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ U)
    (hY : IsItoProcess ℱ W P (fun t ω ↦ f (X t ω))
      (fun t ω ↦ deriv f (X t ω) * μ t ω +
        (1 / 2) * deriv (deriv f) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv f (X t ω) * σ t ω)) :
    IsItoProcess.localTime hY (f a) ≡ᵐ[P]
      fun t ω ↦ deriv f a * IsItoProcess.localTime hX a t ω := by
  have : IsProbabilityMeasure P := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  rw [indist_iff_forall_ae_eq (IsItoProcess.ae_continuous_localTime hY (f a))
    ((IsItoProcess.ae_continuous_localTime hX a).mono fun _ hc ↦ hc.const_mul (deriv f a))]
  intro t
  let δ (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  have hδ_le (n : ℕ) : δ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ_gt : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ_lim, .of_forall hδ_pos⟩
  let εY (n : ℕ) : ℝ := deriv f a * δ n
  have hεY_pos (n : ℕ) : 0 < εY n := mul_pos hf'_pos (hδ_pos n)
  have hεY_lim : Tendsto εY atTop (𝓝 0) := by simpa [εY] using hδ_lim.const_mul (deriv f a)
  have hprobY := tendstoInMeasure_mollifier_localTime hY (f a) hεY_pos hεY_lim t
  have hprobX := tendstoInMeasure_mollifier_localTime hX a hδ_pos hδ_lim t
  have hdiff_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (∫ s in Ioc 0 t, (1 / 2) * deriv (deriv (smoothAbs (εY n) (f a))) (f (X s ω)) *
        (deriv f (X s ω) * σ s ω) ^ 2 ∂nnvolume) -
      deriv f a * ∫ s in Ioc 0 t, (1 / 2) * deriv (deriv (smoothAbs (δ n) a)) (X s ω) *
        (σ s ω) ^ 2 ∂nnvolume) atTop (𝓝 0) := by
    filter_upwards [hX.ae_continuous_X, hXU,
      hX.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with ω hcX hUω hσsq
    obtain ⟨⟨C, hC0, hC_bd⟩, hpt_lim⟩ := kernel_diff_bdd_and_tendsto hU ha hf hf_mono hf'_pos
      (isCompact_Icc.image hcX) (by rintro _ ⟨s, -, rfl⟩; exact hUω s)
    have hf'_cont : ContinuousOn (deriv f) U :=
      (hf.deriv_of_isOpen hU (m := 1) (by norm_num)).continuousOn
    have hintY (n : ℕ) : IntegrableOn (fun s ↦
        (1 / 2) * deriv (deriv (smoothAbs (εY n) (f a))) (f (X s ω)) *
          (deriv f (X s ω) * σ s ω) ^ 2) (Ioc 0 t) nnvolume :=
      (integrableOn_continuous_mul
        ((continuous_const (y := (1 / 2 : ℝ)).mul
          (((contDiff_smoothAbs (n := 2) (hεY_pos n) (f a)).deriv'
            (n := 1)).continuous_deriv_one.comp (hf.continuousOn.comp_continuous hcX hUω))).mul
          ((hf'_cont.comp_continuous hcX hUω).pow 2))
        (hσsq t) fun _ ↦ sq_nonneg _).congr_fun
          (fun _ _ ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]; ring)
          measurableSet_Ioc
    have hintX (n : ℕ) : IntegrableOn (fun s ↦
        deriv f a * ((1 / 2) * deriv (deriv (smoothAbs (δ n) a)) (X s ω) * (σ s ω) ^ 2))
        (Ioc 0 t) nnvolume :=
      (integrableOn_continuous_mul
        (continuous_const (y := deriv f a).mul (continuous_const (y := (1 / 2 : ℝ)).mul
          (((contDiff_smoothAbs (n := 2) (hδ_pos n) a).deriv' (n := 1)).continuous_deriv_one.comp
            hcX)))
        (hσsq t) fun _ ↦ sq_nonneg _).congr_fun
          (fun _ _ ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; ring)
          measurableSet_Ioc
    have hcomb (n : ℕ) :
        (∫ s in Ioc 0 t, (1 / 2) * deriv (deriv (smoothAbs (εY n) (f a))) (f (X s ω)) *
          (deriv f (X s ω) * σ s ω) ^ 2 ∂nnvolume) -
        deriv f a * ∫ s in Ioc 0 t, (1 / 2) * deriv (deriv (smoothAbs (δ n) a)) (X s ω) *
          (σ s ω) ^ 2 ∂nnvolume =
        ∫ s in Ioc 0 t, (1 / 2) *
          (deriv (deriv (smoothAbs (εY n) (f a))) (f (X s ω)) * (deriv f (X s ω)) ^ 2 -
            deriv f a * deriv (deriv (smoothAbs (δ n) a)) (X s ω)) * (σ s ω) ^ 2 ∂nnvolume := by
      rw [← integral_const_mul, ← integral_sub (hintY n) (hintX n)]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    simp_rw [hcomb]; rw [show (0 : ℝ) = ∫ _ in Ioc 0 t, (0 : ℝ) ∂nnvolume by simp]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ (1 / 2) * C * (σ s ω) ^ 2)
      (fun n ↦ ((hintY n).sub (hintX n)).aestronglyMeasurable.congr
        (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring))
      ((hσsq t).const_mul ((1 / 2) * C))
      (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (σ s ω))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hC_bd (δ n) (hδ_pos n) (hδ_le n) (X s ω) ⟨s, ⟨zero_le, hs.2⟩, rfl⟩) (by norm_num))
        (sq_nonneg _)
    · have hlim := (((hpt_lim (X s ω) (hUω s)).comp hδ_gt).const_mul (1 / 2)).mul_const
        ((σ s ω) ^ 2)
      dsimp only [εY]
      simpa only [zero_mul, mul_zero, Function.comp_apply] using hlim
  obtain ⟨φ₁, hφ₁, haeY⟩ := hprobY.exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, haeX⟩ := (hprobX.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [haeY, haeX, hdiff_ae] with ω hYw hXw hdw
  linarith [tendsto_nhds_unique
    ((hYw.comp hφ₂.tendsto_atTop).sub (hXw.const_mul (deriv f a)))
    (hdw.comp (hφ₁.comp hφ₂).tendsto_atTop)]

/-- **Logarithmic local-time scaling (`f = Real.log` on `(0, ∞)`)**: for a strictly positive
continuous Brownian Itô process `S` and threshold `ζ > 0`, the local time of `log S` at `log ζ`
equals `ζ⁻¹ * L^ζ(S)` up to `P`-indistinguishability. -/
theorem IsItoProcess.localTime_log_eq_inv_mul (hS : IsItoProcess ℱ W P X μ σ)
    {ζ : ℝ} (hζ : 0 < ζ) (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < X t ω)
    (hlogS : IsItoProcess ℱ W P (fun t ω ↦ Real.log (X t ω))
      (fun t ω ↦ deriv Real.log (X t ω) * μ t ω +
        (1 / 2) * deriv (deriv Real.log) (X t ω) * (σ t ω) ^ 2)
      (fun t ω ↦ deriv Real.log (X t ω) * σ t ω) :=
        hS.comp_contDiffOn isOpen_Ioi
          ((Real.contDiffOn_log.mono
            (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
              fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))).of_le le_top)
          Real.measurable_log hS_pos) :
    IsItoProcess.localTime hlogS (Real.log ζ) ≡ᵐ[P]
      fun t ω ↦ ζ⁻¹ * IsItoProcess.localTime hS ζ t ω := by
  have hd_ζ : deriv Real.log ζ = ζ⁻¹ := Real.deriv_log ζ
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    (Real.contDiffOn_log.mono
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
        fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))).of_le le_top
  simpa only [hd_ζ] using IsItoProcess.localTime_comp_contDiffOn hS isOpen_Ioi hζ hlog_cd
    Real.strictMonoOn_log (by rw [hd_ζ]; positivity) hS_pos hlogS

/-- **Deterministic Skorokhod Reflection Lemma**: if `β : ℝ≥0 → ℝ` is continuous with `β 0 = 0` and
`ℓ : ℝ≥0 → ℝ` is continuous and monotone with `ℓ 0 = 0`, `0 ≤ -β t + ℓ t` for all `t`, and `ℓ` is
constant across every interval `[s, t]` where `-β + ℓ ≠ 0`, then `ℓ t = sSup (β '' Icc 0 t)` for
all `t : ℝ≥0`. -/
theorem skorokhod_reflection_eq_sSup {β ℓ : ℝ≥0 → ℝ}
    (hβ_cont : Continuous β) (hβ0 : β 0 = 0)
    (hℓ_cont : Continuous ℓ) (hℓ_mono : Monotone ℓ) (hℓ0 : ℓ 0 = 0)
    (hnonneg : ∀ t, 0 ≤ -β t + ℓ t)
    (hflat : ∀ s t, s ≤ t → (∀ u ∈ Icc s t, -β u + ℓ u ≠ 0) → ℓ t = ℓ s)
    (t : ℝ≥0) :
    ℓ t = sSup (β '' Icc 0 t) := by
  have hbdd : BddAbove (β '' Icc 0 t) := (isCompact_Icc.image hβ_cont).bddAbove
  have hge : sSup (β '' Icc 0 t) ≤ ℓ t := csSup_le ⟨β 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ <| by
    rintro _ ⟨u, hu, rfl⟩; linarith [hnonneg u, hℓ_mono hu.2]
  apply le_antisymm _ hge
  let Z : Set ℝ≥0 := {u ∈ Icc 0 t | -β u + ℓ u = 0}
  have hZ_bdd : BddAbove Z := ⟨t, fun _ hu ↦ hu.1.2⟩
  let s₀ : ℝ≥0 := sSup Z
  have hs₀_mem : s₀ ∈ Z :=
    (isClosed_Icc.inter (isClosed_eq (hβ_cont.neg.add hℓ_cont) continuous_const)).csSup_mem
      ⟨0, ⟨le_rfl, zero_le⟩, by simp [hβ0, hℓ0]⟩ hZ_bdd
  have hℓ_eq : ℓ t = ℓ s₀ := by
    rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt
    · rw [heq]
    · let sn (n : ℕ) : ℝ≥0 := s₀ + (t - s₀) / (n + 2)
      have hsn_mem (n : ℕ) : sn n ∈ Ioo s₀ t := by
        have hd_pos : 0 < t - s₀ := tsub_pos_iff_lt.mpr hlt
        refine ⟨?_, ?_⟩
        · dsimp [sn]; exact lt_add_of_pos_right s₀ (div_pos hd_pos (by positivity))
        · dsimp [sn]; rw [← NNReal.coe_lt_coe]; push_cast; rw [NNReal.coe_sub hlt.le]
          have hdiv : ((t : ℝ) - s₀) / ((n : ℝ) + 2) < (t : ℝ) - s₀ :=
            div_lt_self (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt))
              (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
      have hsn_lim : Tendsto sn atTop (𝓝 s₀) := by
        rw [← NNReal.tendsto_coe]
        have h0 : Tendsto (fun n : ℕ ↦ (((t - s₀ : ℝ≥0) : ℝ)) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [sn] using tendsto_const_nhds.add h0
      have hconst (n : ℕ) : ℓ (sn n) = ℓ t :=
        (hflat (sn n) t (hsn_mem n).2.le fun u hu hzero ↦
          ((hsn_mem n).1.trans_le hu.1).not_ge (le_csSup hZ_bdd ⟨⟨zero_le, hu.2⟩, hzero⟩)).symm
      exact (tendsto_nhds_unique ((hℓ_cont.tendsto s₀).comp hsn_lim)
        (tendsto_const_nhds.congr fun n ↦ (hconst n).symm)).symm
  rw [hℓ_eq, show ℓ s₀ = β s₀ by linarith [hs₀_mem.2]]
  exact le_csSup hbdd ⟨s₀, hs₀_mem.1, rfl⟩

end DiffeomorphismAndSkorokhod

/-! ### 4. Domain-authentic `[Nontrivial]` Wiener-space positive and negative witnesses -/

section Witnesses

/-- **Positive witness on Wiener space**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`,
standard Brownian motion `W` satisfies Tanaka's decomposition at `0` with monotone nonnegative
local time `L⁰(W)` and strictly positive expectation `E[L⁰₁(W)] > 0`. -/
theorem exists_wiener_localTime_tanaka :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW_ito : IsItoProcess ℱ W P W 0 1),
      Nontrivial Ω ∧
      (∀ t ω, |W t ω| =
        hW_ito.isFilteredPreBrownian.localItoIntegral (fun s ω' ↦ symmSign (W s ω')) t ω +
          IsItoProcess.localTime hW_ito 0 t ω) ∧
      (∀ᵐ ω ∂P, Monotone (fun t ↦ IsItoProcess.localTime hW_ito 0 t ω)) ∧
      0 < ∫ ω, IsItoProcess.localTime hW_ito 0 1 ω ∂P := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  have hWp := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  have hW_ito := IsItoProcess.of_brownian hW (.of_forall hcW) hWp
  have hsgn_bi : BrownianIntegrable ℱ stdWienerInfinitePi
      (fun s ω ↦ symmSign (gluedWienerProcess s ω)) := by
    have hp : IsStronglyPredictable ℱ (fun s ω ↦ symmSign (gluedWienerProcess s ω)) := by
      simpa using IsItoProcess.isStronglyPredictable_symmSign_sub hW_ito 0
    exact ⟨hp, fun _ ↦ MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable 1
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_symmSign_le_one _)⟩
  have hW1_int : Integrable (fun ω ↦ |gluedWienerProcess 1 ω|) stdWienerInfinitePi :=
    ((hW.memLp_eval 1 (by simp)).integrable one_le_two).norm.congr
      (.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hmean_W : 0 < ∫ ω, |gluedWienerProcess 1 ω| ∂stdWienerInfinitePi := by
    by_contra hle
    have h0 := le_antisymm (le_of_not_gt hle) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hW1_int).mp h0
    have hsq0 : ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2
        ∂stdWienerInfinitePi = 0 := by
      have hae_sq : (fun ω ↦ (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2)
          =ᵐ[stdWienerInfinitePi] fun _ ↦ (0 : ℝ) := hae0.mono fun ω hω ↦ by
        dsimp only [Pi.zero_apply] at hω
        simp [abs_eq_zero.mp hω, gluedWienerProcess_zero]
      rw [integral_congr_ae hae_sq]; simp
    have hsq1 : ∫ ω, (gluedWienerProcess 1 ω - gluedWienerProcess 0 ω) ^ 2
        ∂stdWienerInfinitePi = 1 := by
      simpa using hW.toIsPreBrownianReal.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
    linarith
  have hL1_eq : ∫ ω, IsItoProcess.localTime hW_ito 0 1 ω ∂stdWienerInfinitePi =
      ∫ ω, |gluedWienerProcess 1 ω| ∂stdWienerInfinitePi := by
    have hae : IsItoProcess.localTime hW_ito 0 1 =ᵐ[stdWienerInfinitePi]
        fun ω ↦ |gluedWienerProcess 1 ω| - hW.itoIntegral
          (fun s ω' ↦ symmSign (gluedWienerProcess s ω')) 1 ω :=
      ((hW.localItoIntegral_eq_itoIntegral_indist (.of_forall hcW) hsgn_bi).ae_eq_eval 1).mono
        fun ω hloc ↦ by simp [gluedWienerProcess_zero, hloc]
    rw [integral_congr_ae hae, integral_sub hW1_int
      ((hW.memLp_itoIntegral (.of_forall hcW) hsgn_bi 1).integrable one_le_two),
      hW.integral_itoIntegral_eq_zero (.of_forall hcW) hsgn_bi 1, sub_zero]
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hW_ito,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    fun t ω ↦ by
      have htan := IsItoProcess.abs_sub_eq_add_localTime hW_ito 0 t ω
      simp only [sub_zero, gluedWienerProcess_zero, abs_zero, zero_add, Pi.zero_apply,
        mul_zero, integral_zero, Pi.one_apply, mul_one] at htan
      exact htan,
    IsItoProcess.ae_monotone_localTime hW_ito 0, hL1_eq ▸ hmean_W⟩

/-- **Negative witness on Wiener space**: omitting the singular local-time term `L⁰(W)` falsifies
Tanaka's formula (`|W|` is NOT `P`-indistinguishable from `∫₀^· symmSign(W_s) dW_s`), whereas a
strictly positive constant Itô process `X ≡ 1` has `L⁰(X) ≡ᵐ[P] 0`. -/
theorem exists_wiener_not_indist_abs_without_localTime :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P)
      (hconst : IsItoProcess ℱ W P (fun _ _ ↦ (1 : ℝ)) 0 0),
      Nontrivial Ω ∧
      ¬ ((fun t ω ↦ |W t ω|) ≡ᵐ[P]
          hW.localItoIntegral (fun s ω' ↦ symmSign (W s ω'))) ∧
      IsItoProcess.localTime hconst 0 ≡ᵐ[P] 0 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hW_ito, hnt, htan, -, hposL⟩ := exists_wiener_localTime_tanaka
  have hconst := IsItoProcess.const hW_ito.isFilteredPreBrownian hW_ito.ae_continuous_W
    (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hW_ito.isFilteredPreBrownian, hconst, hnt, fun hbad ↦ ?_, ?_⟩
  · have hL0 : IsItoProcess.localTime hW_ito 0 1 =ᵐ[P] fun _ ↦ (0 : ℝ) :=
    (hbad.ae_eq_eval 1).mono fun ω hω ↦ by
      have ht := htan 1 ω; linarith
    rw [integral_congr_ae hL0, integral_zero] at hposL
    exact lt_irrefl 0 hposL
  · filter_upwards [IsItoProcess.localTime_zero hconst 0,
    IsItoProcess.ae_localTime_eq_of_forall_ne hconst 0]
      with ω h0 hflat t
    exact (hflat 0 t zero_le fun _ _ ↦ one_ne_zero).trans h0

end Witnesses

end PaperLib.ProbabilityTheory

end
end
