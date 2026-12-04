module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import PaperLib.Probability.ExtremeValue.VonMises
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# Cramér–Galambos Normalizing Constants and Gumbel Moment Asymptotics of Standard Gaussian Maxima

Canonical probability law `PaperLib.ProbabilityTheory.stdGaussianMaxMeasure m` of the maximum of
`m` independent `N(0, 1)` random variables on `ℝ`, Cramér–Galambos centering and scaling sequences
`PaperLib.ProbabilityTheory.gaussianMaxCenter` and `PaperLib.ProbabilityTheory.gaussianMaxScale`,
weak convergence to `TauCeti.Probability.gumbelMeasure 0 1`, uniform fourth-moment integrability
via two-sided Gaussian Mills' ratio shells, and explicit Gumbel moment asymptotics for the mean,
variance, and third absolute central moment.

## Main declarations

* `PaperLib.ProbabilityTheory.stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.cdf_stdGaussianMaxMeasure_of_pos`,
  `PaperLib.ProbabilityTheory.hasLaw_sup'_stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.memLp_id_stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.integrable_abs_pow_stdGaussianMaxMeasure`.
* `PaperLib.ProbabilityTheory.gaussianMaxCenter`,
  `PaperLib.ProbabilityTheory.gaussianMaxScale`,
  `PaperLib.ProbabilityTheory.gaussianMaxScale_pos`.
* `PaperLib.ProbabilityTheory.tendsto_mul_one_sub_cdf_gaussianReal_gaussianMax`,
  `PaperLib.ProbabilityTheory.inMaxDomainOfAttractionAlong_gaussianReal_zero_one`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_stdGaussianMax`.
* `PaperLib.ProbabilityTheory.exists_eventually_integral_abs_rpow_four_stdGaussianMax`.
* `PaperLib.ProbabilityTheory.tendsto_integral_sub_div_stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_integral_sq_sub_div_stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_integral_abs_pow_three_sub_div_stdGaussianMaxMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_integral_stdGaussianMaxMeasure_div_sqrt_two_log`,
  `PaperLib.ProbabilityTheory.integral_stdGaussianMaxMeasure_sub_sqrt_two_log_isBigO`,
  `PaperLib.ProbabilityTheory.tendsto_variance_stdGaussianMaxMeasure_div`,
  `PaperLib.ProbabilityTheory.variance_stdGaussianMaxMeasure_one`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_mean_pow_three_stdGaussianMaxMeasure_isBigO`,
  `PaperLib.ProbabilityTheory.exists_pos_forall_two_le_integral_abs_sub_mean_pow_three_le`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Law of the Maximum of Independent Standard Gaussians -/

/-- Every unit-scale Gumbel distribution `gumbelMeasure m 1` is a Borel probability measure. -/
local instance instIsProbabilityMeasureGumbelMeasureOne (m : ℝ) :
    IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure m 1) :=
  TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one m

/-- The canonical probability law on `ℝ` of the maximum of `m` independent standard Gaussian
random variables `N(0, 1)`, totalized to `Measure.dirac 0` at `m = 0`. -/
noncomputable def stdGaussianMaxMeasure (m : ℕ) : Measure ℝ :=
  if hm : 0 < m then
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
      (fun y ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) y)
  else
    Measure.dirac 0

/-- Definitional unfolding of `stdGaussianMaxMeasure`. -/
@[grind =]
theorem stdGaussianMaxMeasure_def (m : ℕ) :
    stdGaussianMaxMeasure m =
      if hm : 0 < m then
        (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
          (fun y ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) y)
      else
        Measure.dirac 0 := by rfl

/-- For `0 < m`, `stdGaussianMaxMeasure m` is the pushforward of the `m`-fold product of
`gaussianReal 0 1` under the coordinatewise maximum. -/
@[simp, grind =]
theorem stdGaussianMaxMeasure_of_pos {m : ℕ} (hm : 0 < m) :
    stdGaussianMaxMeasure m =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
        (fun y ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) y) := by
  rw [stdGaussianMaxMeasure_def, dite_eq_left_of_eq_true (eq_true hm)]

/-- At `m = 0`, `stdGaussianMaxMeasure 0` is the point mass `Measure.dirac 0`. -/
@[simp, grind =]
theorem stdGaussianMaxMeasure_zero : stdGaussianMaxMeasure 0 = Measure.dirac 0 := by
  rw [stdGaussianMaxMeasure_def, dite_eq_right_of_eq_false (eq_false (lt_irrefl 0))]

private lemma measurable_sup'_univ {ι : Type*} [Fintype ι]
    (hne : (Finset.univ : Finset ι).Nonempty) :
    Measurable (fun y : ι → ℝ ↦ Finset.univ.sup' hne y) := by
  let _ : Nonempty ι := Finset.univ_nonempty_iff.mp hne
  rw [funext Finset.sup'_univ_eq_ciSup]
  exact Measurable.iSup fun i ↦ measurable_pi_apply i

/-- For every `m : ℕ`, `stdGaussianMaxMeasure m` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_stdGaussianMaxMeasure (m : ℕ) :
    IsProbabilityMeasure (stdGaussianMaxMeasure m) := by
  by_cases hm : 0 < m
  · rw [stdGaussianMaxMeasure_of_pos hm]
    have hmeas := measurable_sup'_univ (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩)
    exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · rw [Nat.eq_zero_of_not_pos hm, stdGaussianMaxMeasure_zero]; infer_instance

/-- For `0 < m`, the cumulative distribution function of `stdGaussianMaxMeasure m` is the `m`-th
power of the standard Gaussian cumulative distribution function. -/
theorem cdf_stdGaussianMaxMeasure_of_pos {m : ℕ} (hm : 0 < m) (x : ℝ) :
    cdf (stdGaussianMaxMeasure m) x = cdf (gaussianReal 0 1) x ^ m := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [stdGaussianMaxMeasure_of_pos hm]
  have hind : iIndepFun (fun (i : Fin m) (y : Fin m → ℝ) ↦ y i)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin m) := (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).hasLaw
  simpa [Fintype.card_fin] using cdf_max_iid hind hlaw x

/-- For `m = 1`, `stdGaussianMaxMeasure 1` coincides with the standard Gaussian law
`gaussianReal 0 1`. -/
theorem stdGaussianMaxMeasure_one : stdGaussianMaxMeasure 1 = gaussianReal 0 1 := by
  refine Measure.eq_of_cdf _ _ ?_; ext x
  rw [cdf_stdGaussianMaxMeasure_of_pos zero_lt_one x, pow_one]

/-- If `(Z j)_{j ∈ s}` is a nonempty finite family of mutually independent `N(0, 1)` random
variables, then `ω ↦ s.sup' hs (fun j ↦ Z j ω)` has law `stdGaussianMaxMeasure s.card`. -/
theorem hasLaw_sup'_stdGaussianMaxMeasure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {Z : ι → Ω → ℝ} (hind : iIndepFun (s.restrict Z) P)
    (hlaw : ∀ j ∈ s, HasLaw (Z j) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ s.sup' hs (fun j ↦ Z j ω)) (stdGaussianMaxMeasure s.card) P := by
  let _ : Nonempty s := hs.coe_sort
  let j₀ : s := Classical.arbitrary s
  let _ : IsProbabilityMeasure P := (hlaw j₀.1 j₀.2).isProbabilityMeasure
  have hsup (ω : Ω) : s.sup' hs (fun j ↦ Z j ω) =
      Finset.univ.sup' Finset.univ_nonempty (fun j : s ↦ s.restrict Z j ω) :=
    le_antisymm
      (Finset.sup'_le hs _ fun j hj ↦
        Finset.le_sup' (fun k : s ↦ s.restrict Z k ω) (Finset.mem_univ (⟨j, hj⟩ : s)))
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ Finset.le_sup' (fun k ↦ Z k ω) j.2)
  have haemeas : AEMeasurable (fun ω ↦ s.sup' hs (fun j ↦ Z j ω)) P := by
    simp_rw [hsup, Finset.sup'_univ_eq_ciSup]
    exact AEMeasurable.iSup fun j : s ↦ (hlaw j.1 j.2).aemeasurable
  let _ : IsProbabilityMeasure (P.map (fun ω ↦ s.sup' hs (fun j ↦ Z j ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable haemeas MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  refine ⟨haemeas, Measure.eq_of_cdf _ _ ?_⟩; ext x; simp_rw [hsup]
  rw [cdf_max_iid hind (fun j : s ↦ hlaw j.1 j.2) x, Fintype.card_coe,
    cdf_stdGaussianMaxMeasure_of_pos hs.card_pos x]

/-- Under `stdGaussianMaxMeasure m`, the identity belongs to `L^p` for every finite exponent
`p : ℝ≥0`. -/
theorem memLp_id_stdGaussianMaxMeasure (m : ℕ) (p : ℝ≥0) :
    MemLp id p (stdGaussianMaxMeasure m) := by
  by_cases hm : 0 < m
  · rw [stdGaussianMaxMeasure_of_pos hm]
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_sup'_univ hne).aemeasurable]
    let μP := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    have hcoord (i : Fin m) : MemLp (fun y : Fin m → ℝ ↦ |y i|) p μP := by
      have h1 : MemLp (fun x : ℝ ↦ |x|) p (gaussianReal 0 1) := (memLp_id_gaussianReal p).norm
      rw [← (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).map_eq] at h1
      exact (memLp_map_measure_iff h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
        h1
    have hsum (s : Finset (Fin m)) : MemLp (fun y : Fin m → ℝ ↦ ∑ i ∈ s, |y i|) p μP := by
      refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
      have hm_ins : Measurable (fun y : Fin m → ℝ ↦ ∑ i ∈ insert a t, |y i|) :=
        Finset.measurable_sum (insert a t) fun i _ ↦
          continuous_abs.measurable.comp (measurable_pi_apply i)
      exact ((hcoord a).add ih).congr_norm hm_ins.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simp [Finset.sum_insert hat])
    refine (hsum Finset.univ).mono' (measurable_sup'_univ hne).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]
    let i₀ : Fin m := ⟨0, hm⟩
    refine abs_le.mpr ⟨?_, Finset.sup'_le hne y fun i hi ↦
      (le_abs_self (y i)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) hi)⟩
    exact (neg_le_neg (Finset.single_le_sum (fun i _ ↦ abs_nonneg (y i))
      (Finset.mem_univ i₀))).trans
      ((neg_abs_le (y i₀)).trans (Finset.le_sup' y (Finset.mem_univ i₀)))
  · rw [Nat.eq_zero_of_not_pos hm, stdGaussianMaxMeasure_zero]
    exact (memLp_const (0 : ℝ)).congr_norm aestronglyMeasurable_id (mem_ae_iff.mpr (by simp))

/-- Every integer absolute moment `x ↦ |x| ^ k` is integrable under `stdGaussianMaxMeasure m`. -/
theorem integrable_abs_pow_stdGaussianMaxMeasure (m k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k) (stdGaussianMaxMeasure m) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · simpa only [ENNReal.coe_natCast, Real.norm_eq_abs, id_eq] using
      (memLp_id_stdGaussianMaxMeasure m (k : ℝ≥0)).integrable_norm_pow hk

/-! ### 2. Cramér–Galambos Centering and Scaling Sequences -/

/-- Classical Cramér–Galambos centering sequence for the maximum of `m` independent standard
Gaussian random variables (`0` for `m < 2`). -/
noncomputable def gaussianMaxCenter (m : ℕ) : ℝ :=
  if 2 ≤ m then
    √(2 * Real.log m) -
      (Real.log (Real.log m) + Real.log (4 * Real.pi)) / (2 * √(2 * Real.log m))
  else 0

/-- Definitional unfolding of `gaussianMaxCenter`. -/
@[grind =]
theorem gaussianMaxCenter_def (m : ℕ) :
    gaussianMaxCenter m =
      if 2 ≤ m then
        √(2 * Real.log m) -
          (Real.log (Real.log m) + Real.log (4 * Real.pi)) / (2 * √(2 * Real.log m))
      else 0 := by rfl

/-- Evaluation of `gaussianMaxCenter m` for `2 ≤ m`. -/
@[simp, grind =]
theorem gaussianMaxCenter_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    gaussianMaxCenter m =
      √(2 * Real.log m) -
        (Real.log (Real.log m) + Real.log (4 * Real.pi)) / (2 * √(2 * Real.log m)) := by
  rw [gaussianMaxCenter_def, ite_eq_left hm]

/-- Classical Cramér–Galambos scaling sequence `(√(2 * log m))⁻¹` for the maximum of `m`
independent standard Gaussian random variables (`1` for `m < 2`). -/
noncomputable def gaussianMaxScale (m : ℕ) : ℝ :=
  if 2 ≤ m then (√(2 * Real.log m))⁻¹ else 1

/-- Definitional unfolding of `gaussianMaxScale`. -/
@[grind =]
theorem gaussianMaxScale_def (m : ℕ) :
    gaussianMaxScale m = if 2 ≤ m then (√(2 * Real.log m))⁻¹ else 1 := by rfl

/-- Evaluation of `gaussianMaxScale m` for `2 ≤ m`. -/
@[simp, grind =]
theorem gaussianMaxScale_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    gaussianMaxScale m = (√(2 * Real.log m))⁻¹ := by
  rw [gaussianMaxScale_def, ite_eq_left hm]

/-- The Cramér–Galambos scale `gaussianMaxScale m` is strictly positive for every `m : ℕ`. -/
theorem gaussianMaxScale_pos (m : ℕ) : 0 < gaussianMaxScale m := by
  rw [gaussianMaxScale_def]; split_ifs with hm
  · have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two hm)
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  · exact zero_lt_one

/-! ### 3. Asymptotic Algebra and Weak Convergence to `gumbelMeasure 0 1` -/

private lemma log_two_le_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two hm)

private lemma sqrt_two_log_pos {m : ℕ} (hm : 2 ≤ m) : 0 < √(2 * Real.log (m : ℝ)) :=
  Real.sqrt_pos.mpr (mul_pos two_pos (log_two_le_pos hm))

private lemma log_log_add_log_four_pi_eq {m : ℕ} (hm : 2 ≤ m) :
    Real.log (Real.log m) + Real.log (4 * Real.pi) =
      2 * Real.log (√(2 * Real.pi) * √(2 * Real.log m)) := by
  have hL : 0 < Real.log (m : ℝ) := log_two_le_pos hm
  have hprod : Real.log (m : ℝ) * (4 * Real.pi) =
      (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  rw [← Real.log_mul hL.ne' (by positivity), hprod, Real.log_pow, Nat.cast_ofNat]

private lemma gaussianMaxCenter_eq_sub_div {m : ℕ} (hm : 2 ≤ m) :
    gaussianMaxCenter m =
      √(2 * Real.log m) -
        Real.log (√(2 * Real.pi) * √(2 * Real.log m)) / √(2 * Real.log m) := by
  have hs : √(2 * Real.log (m : ℝ)) ≠ 0 := (sqrt_two_log_pos hm).ne'
  rw [gaussianMaxCenter_of_two_le hm, log_log_add_log_four_pi_eq hm]; congr 1; field_simp [hs]

private lemma tendsto_sqrt_two_log_atTop :
    Tendsto (fun m : ℕ ↦ √(2 * Real.log (m : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (Tendsto.const_mul_atTop two_pos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tendsto_log_mul_sqrt_div_sqrt_zero :
    Tendsto (fun m : ℕ ↦
      Real.log (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) / √(2 * Real.log (m : ℝ)))
      atTop (𝓝 0) := by
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsum := (tendsto_const_nhds.div_atTop tendsto_sqrt_two_log_atTop (a := Real.log √(2 * π))
    ).add (hlog_div.comp tendsto_sqrt_two_log_atTop)
  rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Real.log_mul hpi.ne' (sqrt_two_log_pos hm).ne', add_div]

private lemma tendsto_gaussianMaxCenter_mul_scale_one :
    Tendsto (fun m : ℕ ↦ gaussianMaxCenter m * gaussianMaxScale m) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ ↦
      1 - (Real.log (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) / √(2 * Real.log (m : ℝ))) *
        (√(2 * Real.log (m : ℝ)))⁻¹) atTop (𝓝 (1 - 0 * 0)) :=
    tendsto_const_nhds.sub (tendsto_log_mul_sqrt_div_sqrt_zero.mul
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_two_log_atTop))
  rw [mul_zero, sub_zero] at h0
  refine h0.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_); dsimp only
  have hs : √(2 * Real.log (m : ℝ)) ≠ 0 := (sqrt_two_log_pos hm).ne'
  rw [gaussianMaxCenter_eq_sub_div hm, gaussianMaxScale_of_two_le hm]; field_simp [hs]

private lemma tendsto_gaussianMaxCenter_div_sqrt_two_log_one :
    Tendsto (fun m : ℕ ↦ gaussianMaxCenter m / √(2 * Real.log (m : ℝ))) atTop (𝓝 1) := by
  refine tendsto_gaussianMaxCenter_mul_scale_one.congr'
    ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
  dsimp only; rw [gaussianMaxScale_of_two_le hm, ← div_eq_mul_inv]

/-- Poisson tail limit for standard Gaussian maxima under Cramér–Galambos normalization:
for every `x : ℝ`,
`m * (1 - cdf (gaussianReal 0 1) (gaussianMaxCenter m + gaussianMaxScale m * x)) → exp (-x)`. -/
theorem tendsto_mul_one_sub_cdf_gaussianReal_gaussianMax (x : ℝ) :
    Tendsto (fun m : ℕ ↦
      (m : ℝ) * (1 - cdf (gaussianReal 0 1) (gaussianMaxCenter m + gaussianMaxScale m * x)))
      atTop (𝓝 (Real.exp (-x))) := by
  let s : ℕ → ℝ := fun m ↦ √(2 * Real.log (m : ℝ))
  let δ : ℕ → ℝ := fun m ↦ Real.log (√(2 * Real.pi) * s m) - x
  let u : ℕ → ℝ := fun m ↦ gaussianMaxCenter m + gaussianMaxScale m * x
  have hδ_div : Tendsto (fun m : ℕ ↦ δ m / s m) atTop (𝓝 0) := by
    have hsub := tendsto_log_mul_sqrt_div_sqrt_zero.sub
      (tendsto_const_nhds.div_atTop tendsto_sqrt_two_log_atTop (a := x))
    rw [sub_zero] at hsub; exact hsub.congr fun m ↦ (sub_div _ _ _).symm
  have hu_eq {m : ℕ} (hm : 2 ≤ m) : u m = s m - δ m / s m := by
    dsimp only [u, s, δ]; rw [gaussianMaxCenter_eq_sub_div hm, gaussianMaxScale_of_two_le hm]
    have hs : √(2 * Real.log (m : ℝ)) ≠ 0 := (sqrt_two_log_pos hm).ne'
    field_simp [hs]; ring
  have hu_ratio : Tendsto (fun m : ℕ ↦ u m / s m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - (δ m / s m) * (s m)⁻¹) atTop (𝓝 (1 - 0 * 0)) :=
      tendsto_const_nhds.sub (hδ_div.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_two_log_atTop))
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_); dsimp only
    have hs : s m ≠ 0 := (sqrt_two_log_pos hm).ne'; rw [hu_eq hm]; field_simp [hs]
  have hu_atTop : Tendsto u atTop atTop :=
    (Tendsto.atTop_mul_pos zero_lt_one tendsto_sqrt_two_log_atTop hu_ratio).congr'
      ((eventually_ge_atTop 2).mono fun m hm ↦ mul_div_cancel₀ (u m) (sqrt_two_log_pos hm).ne')
  have hpdf_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) * gaussianPDFReal 0 1 (u m) / u m)
      atTop (𝓝 (Real.exp (-x))) := by
    have hexp_arg : Tendsto (fun m : ℕ ↦ -x - (δ m / s m) ^ 2 / 2) atTop (𝓝 (-x)) := by
      have hsq : Tendsto (fun m : ℕ ↦ (δ m / s m) ^ 2 / 2) atTop (𝓝 0) := by
        simpa using (hδ_div.pow 2).div_const 2
      simpa using (tendsto_const_nhds (x := -x)).sub hsq
    have hprod := (hu_ratio.inv₀ one_ne_zero).mul
      ((Real.continuous_exp.tendsto (-x)).comp hexp_arg)
    rw [inv_one, one_mul] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hu_atTop.eventually (eventually_gt_atTop 0)] with m hm
      hu_pos
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le zero_lt_two hm
    have hs_pos : 0 < s m := sqrt_two_log_pos hm
    have hpi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : -(u m ^ 2) / 2 =
        -Real.log (m : ℝ) + Real.log (√(2 * Real.pi) * s m) - x - (δ m / s m) ^ 2 / 2 := by
      rw [hu_eq hm, show (s m - δ m / s m) ^ 2 = s m ^ 2 - 2 * δ m + (δ m / s m) ^ 2 by
        field_simp [hs_pos.ne']; ring, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (m : ℝ))]
      dsimp only [δ]; ring
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Function.comp_apply, hu_sq]
    rw [show -Real.log (m : ℝ) + Real.log (√(2 * Real.pi) * s m) - x - (δ m / s m) ^ 2 / 2 =
        -Real.log (m : ℝ) + Real.log (√(2 * Real.pi) * s m) + (-x - (δ m / s m) ^ 2 / 2) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hm_pos,
      Real.exp_log (mul_pos hpi_pos hs_pos)]
    field_simp [hm_pos.ne', hpi_pos.ne', hs_pos.ne', hu_pos.ne']
  have hcomb := hpdf_lim.mul (tendsto_mul_one_sub_cdf_div_gaussianPDFReal_zero_one.comp hu_atTop)
  rw [mul_one] at hcomb; refine hcomb.congr' ?_
  filter_upwards [hu_atTop.eventually (eventually_gt_atTop 0)] with m hu_pos
  have hφ_ne : gaussianPDFReal 0 1 (u m) ≠ 0 := (gaussianPDFReal_pos 0 1 (u m) one_ne_zero).ne'
  dsimp only [Function.comp_apply, u] at hu_pos hφ_ne ⊢; field_simp [hu_pos.ne', hφ_ne]

/-- The standard Gaussian distribution `gaussianReal 0 1` lies in the maximum domain of attraction
of `gumbelMeasure 0 1` along `gaussianMaxScale` and `gaussianMaxCenter`. -/
theorem inMaxDomainOfAttractionAlong_gaussianReal_zero_one :
    InMaxDomainOfAttractionAlong (gaussianReal 0 1) (TauCeti.Probability.gumbelMeasure 0 1)
      gaussianMaxScale gaussianMaxCenter := by
  refine inMaxDomainOfAttractionAlong_iff.mpr
    ⟨inferInstance, inferInstance, fun n _ ↦ gaussianMaxScale_pos n, fun x _ ↦ ?_⟩
  have hcdf : cdf (TauCeti.Probability.gumbelMeasure 0 1) x = Real.exp (-Real.exp (-x)) := by
    simpa using TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 x
  rw [tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf gaussianMaxScale gaussianMaxCenter
    (hcdf ▸ Real.exp_pos _), hcdf, Real.log_exp, neg_neg]
  exact tendsto_mul_one_sub_cdf_gaussianReal_gaussianMax x

/-- Cramér–Galambos weak convergence in `TendstoInDistribution` form: standardized Gaussian maxima
`(x - gaussianMaxCenter m) / gaussianMaxScale m` under `stdGaussianMaxMeasure m` converge in
distribution to `id` under `gumbelMeasure 0 1`. -/
theorem tendstoInDistribution_stdGaussianMax :
    TendstoInDistribution
      (fun m (x : ℝ) ↦ (x - gaussianMaxCenter m) / gaussianMaxScale m)
      atTop (id : ℝ → ℝ) stdGaussianMaxMeasure (TauCeti.Probability.gumbelMeasure 0 1) := by
  have hblock := (inMaxDomainOfAttractionAlong_iff_tendsto_blockMax
    (fun n _ ↦ gaussianMaxScale_pos n)).mp inMaxDomainOfAttractionAlong_gaussianReal_zero_one
  let ρ : ℕ → ProbabilityMeasure ℝ := fun m ↦
    ⟨(stdGaussianMaxMeasure m).map
      (fun x : ℝ ↦ (x - gaussianMaxCenter m) / gaussianMaxScale m), inferInstance⟩
  have hshift : Tendsto (fun n : ℕ ↦ ρ (n + 1)) atTop
      (𝓝 (⟨(TauCeti.Probability.gumbelMeasure 0 1).map id, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
    rw [show (⟨(TauCeti.Probability.gumbelMeasure 0 1).map id, inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨TauCeti.Probability.gumbelMeasure 0 1, inferInstance⟩ from
      Subtype.ext Measure.map_id]
    refine hblock.congr fun n ↦ Subtype.ext ?_
    change ((Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1).map _) =
      (stdGaussianMaxMeasure (n + 1)).map _
    rw [stdGaussianMaxMeasure_of_pos (Nat.succ_pos n), Measure.map_map (by fun_prop)
      (measurable_sup'_univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.succ_pos n⟩⟩))]
    rfl
  exact ⟨fun m ↦ by fun_prop, aemeasurable_id, (tendsto_add_atTop_iff_nat 1).mp hshift⟩

/-! ### 4. Uniform Fourth-Moment Bound (`q = 4`) via Two-Sided Tail Shells -/

private lemma one_sub_pow_le_mul_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - p ^ m ≤ (m : ℝ) * (1 - p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 1 - p ^ (m + 1) = (1 - p ^ m) + p ^ m * (1 - p) := by ring
      _ ≤ (m : ℝ) * (1 - p) + 1 * (1 - p) :=
          add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_one₀ hp0 hp1) (sub_nonneg.mpr hp1))
      _ = ((m + 1 : ℕ) : ℝ) * (1 - p) := by push_cast; ring

private lemma setOf_sub_div_le_neg {a b y : ℝ} (hb : 0 < b) :
    {x : ℝ | (x - a) / b ≤ -y} = Iic (a - b * y) := by
  ext x; simp only [mem_ofPred_eq, mem_Iic, div_le_iff₀ hb]
  constructor <;> intro h <;> linarith

private lemma integrable_abs_sub_div_rpow_four (m : ℕ) :
    Integrable (fun x : ℝ ↦ |(x - gaussianMaxCenter m) / gaussianMaxScale m| ^ (4 : ℝ))
      (stdGaussianMaxMeasure m) := by
  have hb : 0 < gaussianMaxScale m := gaussianMaxScale_pos m
  have hdom : Integrable (fun x : ℝ ↦
      (gaussianMaxScale m)⁻¹ ^ 4 * (8 * |x| ^ 4 + 8 * |gaussianMaxCenter m| ^ 4))
      (stdGaussianMaxMeasure m) :=
    (((integrable_abs_pow_stdGaussianMaxMeasure m 4).const_mul 8).add
      (integrable_const _)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_ofNat, abs_div, abs_of_pos hb, div_pow,
    div_eq_mul_inv, mul_comm _ ((gaussianMaxScale m) ^ 4)⁻¹, ← inv_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 4).trans ?_)
    (by positivity)
  nlinarith [sq_nonneg (|x| - |gaussianMaxCenter m|),
    sq_nonneg (|x| ^ 2 - |gaussianMaxCenter m| ^ 2), abs_nonneg x, abs_nonneg (gaussianMaxCenter m)]

private lemma summable_shell_exp_neg {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 4 * Real.exp (-r * ((k : ℝ) + 1 / 2))) := by
  let q : ℝ := Real.exp (-r)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq_pos.le]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr)
  have hgeom0 : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_pos.le
    (by simpa [Real.norm_of_nonneg hq_pos.le] using hq_lt)
  have hgeom4 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 4 * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 4 hq_lt
  have hmaj : Summable
      (fun k : ℕ ↦ Real.exp (-r / 2) * (16 * q ^ k + 81 * ((k : ℝ) ^ 4 * q ^ k))) :=
    ((hgeom0.mul_left 16).add (hgeom4.mul_left 81)).mul_left (Real.exp (-r / 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj
  have hexp : Real.exp (-r * ((k : ℝ) + 1 / 2)) = Real.exp (-r / 2) * q ^ k := by
    dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hpoly : ((k : ℝ) + 2) ^ 4 ≤ 16 + 81 * (k : ℝ) ^ 4 := by
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hp := pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) + 2 ≤ 3 * (k : ℝ)) 4
      linarith [show (3 * (k : ℝ)) ^ 4 = 81 * (k : ℝ) ^ 4 by ring]
  rw [hexp]
  calc ((k : ℝ) + 2) ^ 4 * (Real.exp (-r / 2) * q ^ k)
      ≤ (16 + 81 * (k : ℝ) ^ 4) * (Real.exp (-r / 2) * q ^ k) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = Real.exp (-r / 2) * (16 * q ^ k + 81 * ((k : ℝ) ^ 4 * q ^ k)) := by ring

private lemma mul_inv_sqrt_two_pi_exp_neg_center_sq_bounds {m : ℕ} (hm : 2 ≤ m)
    (hδ_le : (Real.log (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) /
      √(2 * Real.log (m : ℝ))) ^ 2 / 2 ≤ 1) :
    Real.exp (-1) * √(2 * Real.log (m : ℝ)) ≤
      (m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-(gaussianMaxCenter m ^ 2) / 2) ∧
    (m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-(gaussianMaxCenter m ^ 2) / 2) ≤
      √(2 * Real.log (m : ℝ)) := by
  let s : ℝ := √(2 * Real.log (m : ℝ)); let δ₀ : ℝ := Real.log (√(2 * Real.pi) * s)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le zero_lt_two hm
  have hs_pos : 0 < s := sqrt_two_log_pos hm
  have hpi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : -(gaussianMaxCenter m ^ 2) / 2 = -Real.log (m : ℝ) + δ₀ - (δ₀ / s) ^ 2 / 2 := by
    rw [gaussianMaxCenter_eq_sub_div hm]
    change -((s - δ₀ / s) ^ 2) / 2 = -Real.log (m : ℝ) + δ₀ - (δ₀ / s) ^ 2 / 2
    rw [show (s - δ₀ / s) ^ 2 = s ^ 2 - 2 * δ₀ + (δ₀ / s) ^ 2 by field_simp [hs_pos.ne']; ring,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (m : ℝ))]
    ring
  have hbase : (m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-Real.log (m : ℝ) + δ₀) = s := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hm_pos, Real.exp_log (mul_pos hpi_pos hs_pos)]
    field_simp [hm_pos.ne', hpi_pos.ne']
  rw [ha_sq, sub_eq_add_neg, Real.exp_add, ← mul_assoc, hbase]
  exact ⟨mul_comm (Real.exp (-1)) s ▸
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hs_pos.le,
    mul_le_of_le_one_right hs_pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))⟩

private lemma right_tail_stdGaussianMax_le {m : ℕ} (hm : 2 ≤ m)
    (hδ_le : (Real.log (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) /
      √(2 * Real.log (m : ℝ))) ^ 2 / 2 ≤ 1)
    (hab : 1 / 2 ≤ gaussianMaxCenter m * gaussianMaxScale m)
    (ha_half : √(2 * Real.log (m : ℝ)) / 2 ≤ gaussianMaxCenter m) (k : ℕ) :
    (stdGaussianMaxMeasure m).real
      {x : ℝ | ((k : ℝ) + 1 / 2) < (x - gaussianMaxCenter m) / gaussianMaxScale m} ≤
        2 * Real.exp (-((k : ℝ) + 1 / 2) / 2) := by
  let y : ℝ := (k : ℝ) + 1 / 2; let a : ℝ := gaussianMaxCenter m
  let b : ℝ := gaussianMaxScale m; let u : ℝ := a + b * y; let s : ℝ := √(2 * Real.log (m : ℝ))
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_two hm
  have hb_pos : 0 < b := gaussianMaxScale_pos m
  have hs_pos : 0 < s := sqrt_two_log_pos hm
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hu_ge : s / 2 ≤ u := by dsimp only [u]; linarith [mul_pos hb_pos hy_pos]
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hs_pos) hu_ge
  have hset : {x : ℝ | y < (x - a) / b} = (Iic u)ᶜ := by
    ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_Iic, not_le, lt_div_iff₀ hb_pos]
    dsimp only [u]; constructor <;> intro h <;> linarith
  rw [hset, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_stdGaussianMaxMeasure_of_pos hm_pos]
  have h1 := one_sub_pow_le_mul_one_sub (cdf_nonneg (gaussianReal 0 1) u)
    (cdf_le_one (gaussianReal 0 1) u) m
  have h2 := mul_le_mul_of_nonneg_left (one_sub_cdf_gaussianReal_zero_one_le_inv_mul hu_pos)
    (Nat.cast_nonneg m)
  have hu_sq : -(u ^ 2) / 2 ≤ -(a ^ 2) / 2 - y / 2 := by
    have hsq : a ^ 2 + y ≤ u ^ 2 := by
      dsimp only [u]; nlinarith [sq_nonneg (b * y)]
    linarith
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg 0 1 u
  have hpdf : gaussianPDFReal 0 1 u ≤
      (√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) * Real.exp (-y / 2) := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hinv_u : u⁻¹ ≤ 2 / s := by
    rw [le_div_iff₀ hs_pos]
    have hm2 := mul_le_mul_of_nonneg_left hu_ge (inv_nonneg.mpr hu_pos.le)
    rw [inv_mul_cancel₀ hu_pos.ne'] at hm2; linarith
  have hupper : (m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) ≤ s :=
    (mul_inv_sqrt_two_pi_exp_neg_center_sq_bounds hm hδ_le).2
  calc 1 - cdf (gaussianReal 0 1) u ^ m ≤ (m : ℝ) * (u⁻¹ * gaussianPDFReal 0 1 u) := h1.trans h2
    _ ≤ (m : ℝ) * ((2 / s) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) *
          Real.exp (-y / 2))) := by gcongr
    _ = (2 / s) * ((m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2)) *
          Real.exp (-y / 2) := by ring
    _ ≤ (2 / s) * s * Real.exp (-y / 2) := by gcongr
    _ = 2 * Real.exp (-y / 2) := by field_simp [hs_pos.ne']

private lemma gaussianMaxCenter_le_sqrt_two_log {m : ℕ} (hm : 256 ≤ m) :
    gaussianMaxCenter m ≤ √(2 * Real.log (m : ℝ)) := by
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [gaussianMaxCenter_eq_sub_div hm2]
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hm1 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm1
    have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog1 : 1 ≤ Real.log (m : ℝ) := (Real.le_log_iff_exp_le hm_pos).mpr
    (hexp1_le4.trans (le_trans (by norm_num : (4 : ℝ) ≤ 256) (by exact_mod_cast hm)))
  have h2pi : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have h2L : 1 ≤ √(2 * Real.log (m : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
  exact sub_le_self _ (div_nonneg (Real.log_nonneg (by nlinarith)) (sqrt_two_log_pos hm2).le)

private lemma left_tail_stdGaussianMax_le_of_ge {m : ℕ} (hm : 256 ≤ m) (k : ℕ) (hmk : m ≤ k) :
    (stdGaussianMaxMeasure m).real
      {x : ℝ | (x - gaussianMaxCenter m) / gaussianMaxScale m ≤ -((k : ℝ) + 1 / 2)} ≤
        Real.exp (-((k : ℝ) + 1 / 2) / 2) := by
  let y : ℝ := (k : ℝ) + 1 / 2; let a : ℝ := gaussianMaxCenter m
  let b : ℝ := gaussianMaxScale m; let s : ℝ := √(2 * Real.log (m : ℝ))
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hs_pos : 0 < s := sqrt_two_log_pos hm2
  have hy_ge_m : (m : ℝ) ≤ y := by
    dsimp only [y]; linarith [show (m : ℝ) ≤ k by exact_mod_cast hmk]
  have hy256 : (256 : ℝ) ≤ y := le_trans (by exact_mod_cast hm) hy_ge_m
  have hy_pos : 0 < y := by linarith
  let r : ℝ := √(√y)
  have hr_sq : r ^ 2 = √y := Real.sq_sqrt (Real.sqrt_nonneg y)
  have hr4 : r ^ 4 = y := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq, Real.sq_sqrt hy_pos.le]
  have hr_ge4 : 4 ≤ r := by
    by_contra! hlt
    have hp1 : r ^ 2 < 16 := by nlinarith [Real.sqrt_nonneg √y]
    nlinarith [sq_nonneg r]
  have hs_le : s ≤ √y / 2 := by
    have hlog_m : Real.log (m : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast hm_pos) hy_ge_m
    have hlog_y : Real.log y ≤ 4 * r := by
      rw [← hr4, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r)]
    have hsq : s ^ 2 ≤ (√y / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), ← hr_sq]
      have hr2 : 16 ≤ r ^ 2 := by nlinarith
      have hr3 : 4 * r ≤ r ^ 2 := by nlinarith
      nlinarith
    exact (Real.sqrt_sq hs_pos.le).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have ht_ge : √y ≤ b * y - a := by
    have hby : 2 * √y ≤ b * y := by
      dsimp only [b]; rw [gaussianMaxScale_of_two_le hm2, inv_mul_eq_div]
      change 2 * √y ≤ y / s; rw [le_div_iff₀ hs_pos]
      have hm1 := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 2 * √y)
      linarith [show 2 * √y * (√y / 2) = y by
        rw [show 2 * √y * (√y / 2) = √y * √y by ring, Real.mul_self_sqrt hy_pos.le]]
    linarith [(gaussianMaxCenter_le_sqrt_two_log hm).trans hs_le]
  let t : ℝ := b * y - a
  have ht1 : 1 ≤ t := (Real.one_le_sqrt.mpr (by linarith)).trans ht_ge
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [setOf_sub_div_le_neg (gaussianMaxScale_pos m), ← cdf_eq_real,
    cdf_stdGaussianMaxMeasure_of_pos hm_pos]
  have hpow1 : cdf (gaussianReal 0 1) (a - b * y) ^ m ≤ 1 - cdf (gaussianReal 0 1) t := by
    rw [show a - b * y = -t by dsimp [t]; ring, cdf_gaussianReal_zero_one_neg]
    simpa only [pow_one] using pow_le_pow_of_le_one
      (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) t))
      (sub_le_self _ (cdf_nonneg (gaussianReal 0 1) t))
      (Nat.one_le_iff_ne_zero.mpr hm_pos.ne')
  have hinv_t : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hinv_pi : (√(2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
  have htsq : -t ^ 2 / 2 ≤ -y / 2 := by
    linarith [Real.sq_sqrt hy_pos.le, pow_le_pow_left₀ (Real.sqrt_nonneg y) ht_ge 2]
  calc cdf (gaussianReal 0 1) (a - b * y) ^ m
      ≤ t⁻¹ * gaussianPDFReal 0 1 t :=
        hpow1.trans (one_sub_cdf_gaussianReal_zero_one_le_inv_mul ht_pos)
    _ = t⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
        rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]; ring
    _ ≤ 1 * 1 * Real.exp (-y / 2) := by gcongr
    _ = Real.exp (-y / 2) := by ring

private lemma left_tail_stdGaussianMax_le_of_two_le_sub {m : ℕ} (hm : 256 ≤ m)
    (hδ_le : (Real.log (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) /
      √(2 * Real.log (m : ℝ))) ^ 2 / 2 ≤ 1)
    (hab : 3 / 4 ≤ gaussianMaxCenter m * gaussianMaxScale m) (k : ℕ)
    (hu2 : 2 ≤ gaussianMaxCenter m - gaussianMaxScale m * ((k : ℝ) + 1 / 2)) :
    (stdGaussianMaxMeasure m).real
      {x : ℝ | (x - gaussianMaxCenter m) / gaussianMaxScale m ≤ -((k : ℝ) + 1 / 2)} ≤
        Real.exp (-((3 / 16) * Real.exp (-1)) * ((k : ℝ) + 1 / 2)) := by
  let y : ℝ := (k : ℝ) + 1 / 2; let a : ℝ := gaussianMaxCenter m
  let b : ℝ := gaussianMaxScale m; let u : ℝ := a - b * y; let s : ℝ := √(2 * Real.log (m : ℝ))
  have hm2 : 2 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hb_pos : 0 < b := gaussianMaxScale_pos m
  have hs_pos : 0 < s := sqrt_two_log_pos hm2
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hu2' : 2 ≤ u := hu2
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_two hu2'
  have hu_le_s : u ≤ s := by
    dsimp only [u]; linarith [gaussianMaxCenter_le_sqrt_two_log hm, mul_pos hb_pos hy_pos]
  rw [setOf_sub_div_le_neg hb_pos, ← cdf_eq_real, cdf_stdGaussianMaxMeasure_of_pos hm_pos]
  have hu_sq : -(a ^ 2) / 2 + y / 4 ≤ -(u ^ 2) / 2 := by
    have hby_lt_a : b * y < a := by dsimp [u] at hu_pos; linarith
    have h2 : a * b * y ≤ b * y * (2 * a - b * y) := by nlinarith [mul_pos hb_pos hy_pos]
    have hsq : u ^ 2 ≤ a ^ 2 - y / 2 := by dsimp only [u]; nlinarith
    linarith
  have hpdf : (√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) * Real.exp (y / 4) ≤
      gaussianPDFReal 0 1 u := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_sq) (by positivity)
  have hinv_diff : (3 / 4) * s⁻¹ ≤ u⁻¹ - (u ^ 3)⁻¹ := by
    have hinv_u2 : (u ^ 2)⁻¹ ≤ 1 / 4 :=
      (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by nlinarith)
    have h1 : (3 / 4) * u⁻¹ ≤ u⁻¹ - (u ^ 3)⁻¹ := by
      rw [show u⁻¹ - (u ^ 3)⁻¹ = (1 - (u ^ 2)⁻¹) * u⁻¹ by field_simp [hu_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hu_pos.le)
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hu_pos hu_le_s) (by norm_num)).trans h1
  have hlower : Real.exp (-1) * s ≤ (m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) :=
    (mul_inv_sqrt_two_pi_exp_neg_center_sq_bounds hm2 hδ_le).1
  have hm_surv : ((3 / 16) * Real.exp (-1)) * y ≤ (m : ℝ) * (1 - cdf (gaussianReal 0 1) u) := by
    have hexp_lin : y / 4 ≤ Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
    calc ((3 / 16) * Real.exp (-1)) * y = (3 / 4) * s⁻¹ * (Real.exp (-1) * s) * (y / 4) := by
          field_simp [hs_pos.ne']; ring
      _ ≤ (3 / 4) * s⁻¹ *
            ((m : ℝ) * (√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2)) * Real.exp (y / 4) := by
          gcongr
      _ = (m : ℝ) * (((3 / 4) * s⁻¹) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2) * Real.exp (y / 4))) := by ring
      _ ≤ (m : ℝ) * ((u⁻¹ - (u ^ 3)⁻¹) * gaussianPDFReal 0 1 u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_diff hpdf (by positivity)
            ((by positivity : 0 ≤ (3 / 4 : ℝ) * s⁻¹).trans hinv_diff)) (Nat.cast_nonneg m)
      _ ≤ (m : ℝ) * (1 - cdf (gaussianReal 0 1) u) :=
          mul_le_mul_of_nonneg_left (sub_inv_cube_mul_gaussianPDFReal_le_one_sub_cdf hu_pos)
            (Nat.cast_nonneg m)
  have hpow_exp : cdf (gaussianReal 0 1) u ^ m ≤
      Real.exp (-((m : ℝ) * (1 - cdf (gaussianReal 0 1) u))) := by
    have h1 : cdf (gaussianReal 0 1) u ≤ Real.exp (-(1 - cdf (gaussianReal 0 1) u)) := by
      linarith [Real.add_one_le_exp (-(1 - cdf (gaussianReal 0 1) u))]
    have hp := pow_le_pow_left₀ (cdf_nonneg _ _) h1 m
    rwa [← Real.exp_nat_mul, mul_neg] at hp
  refine hpow_exp.trans (Real.exp_le_exp.mpr ?_); dsimp only [y] at hm_surv; linarith

private lemma ofReal_abs_rpow_four_le_shell (W : ℝ → ℝ) (x : ℝ) :
    ENNReal.ofReal (|W x| ^ (4 : ℝ)) ≤
      1 + ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) ^ 4) *
        (({y : ℝ | ((k : ℝ) + 1 / 2) < W y}).indicator 1 x +
          ({y : ℝ | W y ≤ -((k : ℝ) + 1 / 2)}).indicator 1 x) := by
  let A : ℕ → Set ℝ := fun k ↦ {y : ℝ | ((k : ℝ) + 1 / 2) < W y}
  let B : ℕ → Set ℝ := fun k ↦ {y : ℝ | W y ≤ -((k : ℝ) + 1 / 2)}
  rcases lt_or_ge |W x| 1 with hlt1 | hge1
  · calc ENNReal.ofReal (|W x| ^ (4 : ℝ)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_one (abs_nonneg _) hlt1.le (by positivity))
      _ = 1 := ENNReal.ofReal_one
      _ ≤ 1 + _ := le_self_add
  · let k : ℕ := ⌊|W x|⌋₊ - 1
    have hk1 : 1 ≤ ⌊|W x|⌋₊ := Nat.le_floor (by exact_mod_cast hge1)
    have hk_eq : (k : ℝ) + 1 = (⌊|W x|⌋₊ : ℝ) := by
      dsimp only [k]; rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
    have hk_lo : (k : ℝ) + 1 / 2 < |W x| := by linarith [Nat.floor_le (abs_nonneg (W x))]
    have hk_hi : |W x| ≤ (k : ℝ) + 2 := by linarith [Nat.lt_floor_add_one |W x|]
    have hp4 : |W x| ^ (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 := by
      rw [Real.rpow_ofNat]; exact pow_le_pow_left₀ (abs_nonneg _) hk_hi 4
    have hind_ge : (1 : ℝ≥0∞) ≤ (A k).indicator 1 x + (B k).indicator 1 x := by
      rcases le_or_gt 0 (W x) with hnonneg | hneg
      · have hxA : x ∈ A k := by rwa [abs_of_nonneg hnonneg] at hk_lo
        rw [Set.indicator_of_mem hxA, Pi.one_apply]; exact le_self_add
      · have hxB : x ∈ B k := by
          rw [abs_of_neg hneg] at hk_lo; dsimp only [B]; rw [mem_ofPred_eq]; linarith
        rw [Set.indicator_of_mem hxB, Pi.one_apply]; exact le_add_self
    calc ENNReal.ofReal (|W x| ^ (4 : ℝ))
        ≤ ENNReal.ofReal (((k : ℝ) + 2) ^ 4) * 1 := by
          rw [mul_one]; exact ENNReal.ofReal_le_ofReal hp4
      _ ≤ ENNReal.ofReal (((k : ℝ) + 2) ^ 4) *
            ((A k).indicator 1 x + (B k).indicator 1 x) := by gcongr
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 2) ^ 4) *
            ((A j).indicator 1 x + (B j).indicator 1 x) :=
          le_tsum (fun j : ℕ ↦ ENNReal.ofReal (((j : ℝ) + 2) ^ 4) *
            ((A j).indicator 1 x + (B j).indicator 1 x)) k
      _ ≤ 1 + _ := le_add_self

private lemma tsum_ite_lt_pow_four_le_one {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 ≤ p)
    (h81 : 81 * ((m : ℝ) ^ 5 * p ^ m) < 1) :
    (∑' k : ℕ, ((k : ℝ) + 2) ^ 4 * (if k < m then p ^ m else 0)) ≤ 1 := by
  rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk]]
  have hsum_le : (∑ k ∈ Finset.range m, ((k : ℝ) + 2) ^ 4 * (if k < m then p ^ m else 0)) ≤
      (m : ℝ) * (((m : ℝ) + 2) ^ 4 * p ^ m) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ((m : ℝ) + 2) ^ 4 * p ^ m) fun k hk ↦ ?_).trans_eq ?_
    · rw [Finset.mem_range] at hk; rw [ite_eq_left hk]
      have hkm : (k : ℝ) + 2 ≤ (m : ℝ) + 2 := by
        linarith [show (k : ℝ) ≤ m by exact_mod_cast hk.le]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkm 4) (pow_nonneg hp0 m)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_poly : (m : ℝ) * ((m : ℝ) + 2) ^ 4 ≤ 81 * (m : ℝ) ^ 5 := by
    have hp := pow_le_pow_left₀ (by positivity) (by linarith : (m : ℝ) + 2 ≤ 3 * (m : ℝ)) 4
    nlinarith [show (3 * (m : ℝ)) ^ 4 = 81 * (m : ℝ) ^ 4 by ring]
  have hprod_le : (m : ℝ) * (((m : ℝ) + 2) ^ 4 * p ^ m) ≤ 81 * ((m : ℝ) ^ 5 * p ^ m) := by
    rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hm_poly (pow_nonneg hp0 m)
  linarith

/-- Eventual uniform fourth-moment bound (`q = 4`) for standardized Gaussian maxima
`(x - gaussianMaxCenter m) / gaussianMaxScale m` under `stdGaussianMaxMeasure m`. -/
theorem exists_eventually_integral_abs_rpow_four_stdGaussianMax :
    ∃ C : ℝ, ∀ᶠ m : ℕ in atTop,
      Integrable (fun x : ℝ ↦ |(x - gaussianMaxCenter m) / gaussianMaxScale m| ^ (4 : ℝ))
        (stdGaussianMaxMeasure m) ∧
      ∫ x : ℝ, |(x - gaussianMaxCenter m) / gaussianMaxScale m| ^ (4 : ℝ)
        ∂stdGaussianMaxMeasure m ≤ C := by
  let c₁ : ℝ := (3 / 16) * Real.exp (-1)
  have hsum_half := summable_shell_exp_neg (by norm_num : (0 : ℝ) < 1 / 2)
  have hsum_c1 := summable_shell_exp_neg (by dsimp [c₁]; positivity : 0 < c₁)
  let S_half : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ 4 * Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2))
  let S_c1 : ℝ := ∑' k : ℕ, ((k : ℝ) + 2) ^ 4 * Real.exp (-c₁ * ((k : ℝ) + 1 / 2))
  have hδ_lim : Tendsto (fun m : ℕ ↦
      (Real.log (√(2 * Real.pi) * √(2 * Real.log (m : ℝ))) /
        √(2 * Real.log (m : ℝ))) ^ 2 / 2) atTop (𝓝 0) := by
    simpa using (tendsto_log_mul_sqrt_div_sqrt_zero.pow 2).div_const 2
  have hphi2_lim : Tendsto (fun m : ℕ ↦
      81 * ((m : ℝ) ^ 5 * cdf (gaussianReal 0 1) 2 ^ m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 5 (cdf_nonneg (gaussianReal 0 1) 2)
      (cdf_gaussianReal_lt_one 0 one_ne_zero 2)).const_mul 81
  refine ⟨2 + 3 * S_half + S_c1, ?_⟩
  filter_upwards [eventually_ge_atTop 256, hδ_lim.eventually (Iio_mem_nhds zero_lt_one),
    tendsto_gaussianMaxCenter_mul_scale_one.eventually
      (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
    tendsto_gaussianMaxCenter_div_sqrt_two_log_one.eventually
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hphi2_lim.eventually (Iio_mem_nhds zero_lt_one)] with m hm256 hδ_lt hab_gt ha_gt hphi2_lt
  have hm2 : 2 ≤ m := by omega
  have hInt := integrable_abs_sub_div_rpow_four m
  refine ⟨hInt, ?_⟩
  let W : ℝ → ℝ := fun x ↦ (x - gaussianMaxCenter m) / gaussianMaxScale m
  let A : ℕ → Set ℝ := fun k ↦ {x : ℝ | ((k : ℝ) + 1 / 2) < W x}
  let B : ℕ → Set ℝ := fun k ↦ {x : ℝ | W x ≤ -((k : ℝ) + 1 / 2)}
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_lt measurable_const (by fun_prop)
  have hB_meas (k : ℕ) : MeasurableSet (B k) := measurableSet_le (by fun_prop) measurable_const
  have ha_half : √(2 * Real.log (m : ℝ)) / 2 ≤ gaussianMaxCenter m := by
    linarith [(lt_div_iff₀ (sqrt_two_log_pos hm2)).mp ha_gt]
  have hA_bound (k : ℕ) : (stdGaussianMaxMeasure m) (A k) ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    have h := right_tail_stdGaussianMax_le hm2 hδ_lt.le (by linarith) ha_half k
    rw [show -((k : ℝ) + 1 / 2) / 2 = -(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2) by ring] at h
    exact ENNReal.ofReal_le_ofReal h
  have hB_bound (k : ℕ) : (stdGaussianMaxMeasure m) (B k) ≤
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2)) +
        Real.exp (-c₁ * ((k : ℝ) + 1 / 2)) +
        if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc1_nn : 0 ≤ Real.exp (-c₁ * ((k : ℝ) + 1 / 2)) := (Real.exp_pos _).le
    have hhalf_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2)) := (Real.exp_pos _).le
    have hite_nn : 0 ≤ (if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0) := by
      split_ifs <;> positivity [cdf_nonneg (gaussianReal 0 1) 2]
    rcases le_or_gt m k with hmk | hkm
    · have h := left_tail_stdGaussianMax_le_of_ge hm256 k hmk
      rw [show -((k : ℝ) + 1 / 2) / 2 = -(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2) by ring] at h; linarith
    · by_cases hu2 : 2 ≤ gaussianMaxCenter m - gaussianMaxScale m * ((k : ℝ) + 1 / 2)
      · linarith [left_tail_stdGaussianMax_le_of_two_le_sub hm256 hδ_lt.le hab_gt.le k hu2]
      · rw [ite_eq_left hkm]
        have hset : B k = Iic (gaussianMaxCenter m - gaussianMaxScale m * ((k : ℝ) + 1 / 2)) :=
          setOf_sub_div_le_neg (gaussianMaxScale_pos m)
        rw [hset, ← cdf_eq_real, cdf_stdGaussianMaxMeasure_of_pos (by omega)]
        linarith [pow_le_pow_left₀ (cdf_nonneg _ _)
          (monotone_cdf (gaussianReal 0 1) (not_le.mp hu2).le) m]
  let T : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) ^ 4 *
    (3 * Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2)) +
      Real.exp (-c₁ * ((k : ℝ) + 1 / 2)) +
      if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0)
  have hT_nonneg (k : ℕ) : 0 ≤ T k := by
    dsimp only [T]; refine mul_nonneg (by positivity) ?_
    have hite : 0 ≤ (if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0) := by
      split_ifs <;> positivity [cdf_nonneg (gaussianReal 0 1) 2]
    linarith [Real.exp_pos (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2)),
      Real.exp_pos (-c₁ * ((k : ℝ) + 1 / 2))]
  have hsum_fin : Summable (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 4 *
      (if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0)) :=
    summable_of_ne_finset_zero (s := Finset.range m) fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [hk]
  have hT_sum : Summable T := (((hsum_half.mul_left 3).add hsum_c1).add hsum_fin).congr fun k ↦ by
    dsimp only [T]; ring
  have hT_tsum_le : (∑' k : ℕ, T k) ≤ 3 * S_half + S_c1 + 1 := by
    have heq : T = fun k : ℕ ↦
        3 * (((k : ℝ) + 2) ^ 4 * Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) + 1 / 2))) +
        ((k : ℝ) + 2) ^ 4 * Real.exp (-c₁ * ((k : ℝ) + 1 / 2)) +
        ((k : ℝ) + 2) ^ 4 * (if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0) := by
      ext k; dsimp only [T]; ring
    rw [heq, ((hsum_half.mul_left 3).add hsum_c1).tsum_add hsum_fin,
      (hsum_half.mul_left 3).tsum_add hsum_c1, tsum_mul_left]
    dsimp only [S_half, S_c1]
    linarith [tsum_ite_lt_pow_four_le_one (by omega : 1 ≤ m) (cdf_nonneg (gaussianReal 0 1) 2)
      hphi2_lt]
  have hlint_le : (∫⁻ x, ENNReal.ofReal (|W x| ^ (4 : ℝ)) ∂stdGaussianMaxMeasure m) ≤
      ENNReal.ofReal (1 + ∑' k : ℕ, T k) := by
    calc (∫⁻ x, ENNReal.ofReal (|W x| ^ (4 : ℝ)) ∂stdGaussianMaxMeasure m)
        ≤ ∫⁻ x, (1 + ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) ^ 4) *
            ((A k).indicator 1 x + (B k).indicator 1 x)) ∂stdGaussianMaxMeasure m :=
          lintegral_mono (ofReal_abs_rpow_four_le_shell W)
      _ = 1 + ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (((k : ℝ) + 2) ^ 4) *
            ((A k).indicator 1 x + (B k).indicator 1 x) ∂stdGaussianMaxMeasure m := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum]
          exact fun k ↦ (measurable_const.mul ((measurable_one.indicator (hA_meas k)).add
            (measurable_one.indicator (hB_meas k)))).aemeasurable
      _ = 1 + ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 2) ^ 4) *
            ((stdGaussianMaxMeasure m) (A k) + (stdGaussianMaxMeasure m) (B k)) := by
          congr 1; refine tsum_congr fun k ↦ ?_
          have hm_ab : Measurable (fun x ↦ (A k).indicator (1 : ℝ → ℝ≥0∞) x +
              (B k).indicator (1 : ℝ → ℝ≥0∞) x) :=
            (measurable_one.indicator (hA_meas k)).add (measurable_one.indicator (hB_meas k))
          rw [lintegral_const_mul _ hm_ab,
            lintegral_add_left (measurable_one.indicator (hA_meas k)),
            lintegral_indicator_one (hA_meas k), lintegral_indicator_one (hB_meas k)]
      _ ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (T k) := by
          gcongr with k
          refine (mul_le_mul_right (add_le_add (hA_bound k) (hB_bound k))
            (ENNReal.ofReal (((k : ℝ) + 2) ^ 4))).trans_eq ?_
          have hite_nn : 0 ≤ (if k < m then cdf (gaussianReal 0 1) 2 ^ m else 0) := by
            split_ifs <;> positivity [cdf_nonneg (gaussianReal 0 1) 2]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [T]; ring
      _ = ENNReal.ofReal (1 + ∑' k : ℕ, T k) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_tsum_of_nonneg hT_nonneg hT_sum,
            ← ENNReal.ofReal_add zero_le_one (tsum_nonneg hT_nonneg)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hInt.aestronglyMeasurable]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [ENNReal.toReal_ofReal (add_nonneg zero_le_one (tsum_nonneg hT_nonneg))] at htoReal
  linarith

/-! ### 5. Gumbel Moment Convergence and Explicit Asymptotics -/

/-- Convergence of the standardized first moment of `stdGaussianMaxMeasure m` to the
Euler–Mascheroni constant `Real.eulerMascheroniConstant`. -/
theorem tendsto_integral_sub_div_stdGaussianMaxMeasure :
    Tendsto (fun m : ℕ ↦
      ((∫ x, x ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) / gaussianMaxScale m)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h1 := (tendsto_integral_pow_of_tendstoInDistribution (k := 1) (q := 4) (by norm_num)
    tendstoInDistribution_stdGaussianMax exists_eventually_integral_abs_rpow_four_stdGaussianMax).2
  have hgum : ∫ u : ℝ, id u ^ 1 ∂TauCeti.Probability.gumbelMeasure 0 1 =
      Real.eulerMascheroniConstant := by
    simp [TauCeti.Probability.integral_id_gumbelMeasure zero_lt_one 0]
  rw [hgum] at h1; refine h1.congr fun m ↦ ?_
  have hx_int : Integrable (fun x : ℝ ↦ x) (stdGaussianMaxMeasure m) :=
    (memLp_id_stdGaussianMaxMeasure m 1).integrable le_rfl
  simp only [pow_one]
  rw [integral_div, integral_sub hx_int (integrable_const _), integral_const, probReal_univ,
    one_smul]

/-- Convergence of the standardized second moment of `stdGaussianMaxMeasure m` to the Gumbel second
moment `γ^2 + π^2 / 6`. -/
theorem tendsto_integral_sq_sub_div_stdGaussianMaxMeasure :
    Tendsto (fun m : ℕ ↦
      ∫ x, ((x - gaussianMaxCenter m) / gaussianMaxScale m) ^ 2 ∂stdGaussianMaxMeasure m)
      atTop (𝓝 (Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6)) := by
  have h2 := (tendsto_integral_pow_of_tendstoInDistribution (k := 2) (q := 4) (by norm_num)
    tendstoInDistribution_stdGaussianMax exists_eventually_integral_abs_rpow_four_stdGaussianMax).2
  have hgum : ∫ u : ℝ, id u ^ 2 ∂TauCeti.Probability.gumbelMeasure 0 1 =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
    have hv := variance_eq_sub (TauCeti.Probability.memLp_id_gumbelMeasure 0 1 2)
    rw [TauCeti.Probability.variance_id_gumbelMeasure zero_lt_one 0] at hv
    simp only [Pi.pow_apply, id_eq,
      TauCeti.Probability.integral_id_gumbelMeasure zero_lt_one 0, zero_add, one_mul] at hv ⊢
    linarith
  rwa [hgum] at h2

/-- Convergence of the standardized third absolute moment of `stdGaussianMaxMeasure m` to the third
absolute moment of `gumbelMeasure 0 1`. -/
theorem tendsto_integral_abs_pow_three_sub_div_stdGaussianMaxMeasure :
    Tendsto (fun m : ℕ ↦
      ∫ x, |(x - gaussianMaxCenter m) / gaussianMaxScale m| ^ 3 ∂stdGaussianMaxMeasure m)
      atTop (𝓝 (∫ u, |u| ^ 3 ∂TauCeti.Probability.gumbelMeasure 0 1)) := by
  simpa only [Real.rpow_ofNat, id_eq] using
    (tendsto_integral_abs_rpow_of_tendstoInDistribution (p := 3) (q := 4) (by norm_num)
      (by norm_num) tendstoInDistribution_stdGaussianMax
      exists_eventually_integral_abs_rpow_four_stdGaussianMax).2

/-- First-order asymptotic for the expected maximum of `m` independent standard Gaussians:
`(∫ x, x ∂stdGaussianMaxMeasure m) / √(2 * log m) → 1` as `m → ∞`. -/
theorem tendsto_integral_stdGaussianMaxMeasure_div_sqrt_two_log :
    Tendsto (fun m : ℕ ↦ (∫ x, x ∂stdGaussianMaxMeasure m) / √(2 * Real.log m))
      atTop (𝓝 1) := by
  let E : ℕ → ℝ := fun m ↦
    ((∫ x, x ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) / gaussianMaxScale m
  have hs2 : Tendsto (fun m : ℕ ↦ (√(2 * Real.log (m : ℝ))) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_sqrt_two_log_atTop
  have hsum := tendsto_gaussianMaxCenter_div_sqrt_two_log_one.add
    (tendsto_integral_sub_div_stdGaussianMaxMeasure.div_atTop hs2)
  rw [add_zero] at hsum
  refine hsum.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_); dsimp only [E]
  have hs : √(2 * Real.log (m : ℝ)) ≠ 0 := (sqrt_two_log_pos hm).ne'
  rw [gaussianMaxScale_of_two_le hm]; field_simp [hs]; ring

/-- Second-order asymptotic rate for the expected maximum of `m` independent standard Gaussians:
`(∫ x, x ∂stdGaussianMaxMeasure m) - √(2 * log m) = O(log (log m) / √(log m))`. -/
theorem integral_stdGaussianMaxMeasure_sub_sqrt_two_log_isBigO :
    (fun m : ℕ ↦ (∫ x, x ∂stdGaussianMaxMeasure m) - √(2 * Real.log m)) =O[atTop]
      (fun m : ℕ ↦ Real.log (Real.log m) / √(Real.log m)) := by
  let E : ℕ → ℝ := fun m ↦
    ((∫ x, x ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) / gaussianMaxScale m
  let R : ℕ → ℝ := fun m ↦
    -(1 + Real.log (4 * Real.pi) / Real.log (Real.log (m : ℝ))) / (2 * √2) +
      (E m / Real.log (Real.log (m : ℝ))) / √2
  have hll_atTop : Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let c : ℝ := -(1 + 0) / (2 * √2) + 0 / √2
  have hrat : Tendsto R atTop (𝓝 c) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop hll_atTop)).neg.div_const (2 * √2)).add
      ((tendsto_integral_sub_div_stdGaussianMaxMeasure.div_atTop hll_atTop).div_const √2)
  refine isBigO_iff.mpr ⟨|c| + 1, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hll_atTop.eventually (eventually_gt_atTop 0),
    ((continuous_abs.tendsto c).comp hrat).eventually (Iio_mem_nhds (lt_add_one |c|))]
    with m hm hll_pos hR_lt
  have hsqL : √(Real.log (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (log_two_le_pos hm)).ne'
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hid : (∫ x, x ∂stdGaussianMaxMeasure m) - √(2 * Real.log (m : ℝ)) =
      R m * (Real.log (Real.log (m : ℝ)) / √(Real.log (m : ℝ))) := by
    dsimp only [R, E]
    rw [gaussianMaxCenter_of_two_le hm, gaussianMaxScale_of_two_le hm, Real.sqrt_mul zero_le_two]
    field_simp [hsqL, hsq2, hll_pos.ne']; ring
  rw [hid, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hR_lt.le (norm_nonneg _)

/-- Variance asymptotic for the maximum of `m` independent standard Gaussians:
`Var[id; stdGaussianMaxMeasure m] / (π^2 / (12 * log m)) → 1` as `m → ∞`. -/
theorem tendsto_variance_stdGaussianMaxMeasure_div :
    Tendsto (fun m : ℕ ↦ Var[id; stdGaussianMaxMeasure m] / (Real.pi ^ 2 / (12 * Real.log m)))
      atTop (𝓝 1) := by
  let W : ℕ → ℝ → ℝ := fun m x ↦ (x - gaussianMaxCenter m) / gaussianMaxScale m
  have hvarW : Tendsto (fun m : ℕ ↦
      (∫ x, W m x ^ 2 ∂stdGaussianMaxMeasure m) -
        ((∫ x, x ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) ^ 2 / gaussianMaxScale m ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hdiff := tendsto_integral_sq_sub_div_stdGaussianMaxMeasure.sub
      (tendsto_integral_sub_div_stdGaussianMaxMeasure.pow 2)
    rw [show Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 -
        Real.eulerMascheroniConstant ^ 2 = Real.pi ^ 2 / 6 by ring] at hdiff
    exact hdiff.congr fun m ↦ by rw [div_pow]
  have hdiv := hvarW.div_const (Real.pi ^ 2 / 6)
  rw [div_self (by positivity : Real.pi ^ 2 / 6 ≠ 0)] at hdiv
  refine hdiv.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_); dsimp only
  have hL_pos : 0 < Real.log (m : ℝ) := log_two_le_pos hm
  have hb_pos : 0 < gaussianMaxScale m := gaussianMaxScale_pos m
  have hmem : MemLp id 2 (stdGaussianMaxMeasure m) := memLp_id_stdGaussianMaxMeasure m 2
  have hx_int : Integrable (fun x : ℝ ↦ x) (stdGaussianMaxMeasure m) := hmem.integrable one_le_two
  have hmemW : MemLp (W m) 2 (stdGaussianMaxMeasure m) := by
    have h1 : MemLp (fun x : ℝ ↦ x - gaussianMaxCenter m) 2 (stdGaussianMaxMeasure m) :=
      hmem.sub (memLp_const _)
    simpa only [W, div_eq_inv_mul] using h1.const_mul (gaussianMaxScale m)⁻¹
  have hmeanW : ∫ x, W m x ∂stdGaussianMaxMeasure m =
      ((∫ x, x ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) / gaussianMaxScale m := by
    dsimp only [W]
    rw [integral_div, integral_sub hx_int (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hv_id : Var[id; stdGaussianMaxMeasure m] =
      gaussianMaxScale m ^ 2 * Var[W m; stdGaussianMaxMeasure m] := by
    rw [variance_eq_integral aemeasurable_id, variance_eq_integral hmemW.aemeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [hmeanW]; dsimp only [W, id_eq]; field_simp [hb_pos.ne']; ring
  have hvW : Var[W m; stdGaussianMaxMeasure m] =
      (∫ x, W m x ^ 2 ∂stdGaussianMaxMeasure m) -
        ((∫ x, x ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) ^ 2 / gaussianMaxScale m ^ 2 := by
    have hsub := variance_eq_sub hmemW; simp only [Pi.pow_apply] at hsub
    rw [hsub, hmeanW, div_pow]
  rw [hv_id, hvW, gaussianMaxScale_of_two_le hm, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (m : ℝ))]
  field_simp [hL_pos.ne', Real.pi_ne_zero]; ring

/-- At `m = 1`, the variance of `stdGaussianMaxMeasure 1` equals `1`. -/
theorem variance_stdGaussianMaxMeasure_one : Var[id; stdGaussianMaxMeasure 1] = 1 := by
  rw [stdGaussianMaxMeasure_one, variance_id_gaussianReal, NNReal.coe_one]

private lemma abs_sub_pow_three_le (u v : ℝ) :
    |u - v| ^ 3 ≤ 4 * |u| ^ 3 + 4 * |v| ^ 3 := by
  have hp3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub u v) 3
  nlinarith [mul_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v)) (sq_nonneg (|u| - |v|))]

private lemma scale_pow_three_eq_rpow {m : ℕ} (hm : 2 ≤ m) :
    gaussianMaxScale m ^ 3 = (2 * √2)⁻¹ * (Real.log m) ^ (-(3 / 2 : ℝ)) := by
  have hL : 0 < Real.log (m : ℝ) := log_two_le_pos hm
  have h2 : (√2)⁻¹ ^ 3 = (2 * √2)⁻¹ := by
    rw [inv_pow, show (√2) ^ 3 = (√2) ^ 2 * √2 by ring, Real.sq_sqrt zero_le_two]
  rw [gaussianMaxScale_of_two_le hm, Real.sqrt_mul zero_le_two, mul_inv, mul_pow, h2,
    Real.sqrt_eq_rpow (Real.log (m : ℝ)), ← Real.rpow_neg hL.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hL.le]
  norm_num

/-- Third absolute central moment rate for the maximum of `m` independent standard Gaussians:
`∫ x, |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ∂stdGaussianMaxMeasure m = O((log m)^(-3/2))`. -/
theorem integral_abs_sub_mean_pow_three_stdGaussianMaxMeasure_isBigO :
    (fun m : ℕ ↦ ∫ x, |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ∂stdGaussianMaxMeasure m)
      =O[atTop] (fun m : ℕ ↦ (Real.log m) ^ (-(3 / 2 : ℝ))) := by
  let W : ℕ → ℝ → ℝ := fun m x ↦ (x - gaussianMaxCenter m) / gaussianMaxScale m
  let E : ℕ → ℝ := fun m ↦
    ((∫ y, y ∂stdGaussianMaxMeasure m) - gaussianMaxCenter m) / gaussianMaxScale m
  let M₃ : ℝ := ∫ u, |u| ^ 3 ∂TauCeti.Probability.gumbelMeasure 0 1
  have hcomb_lim : Tendsto (fun m : ℕ ↦
      4 * (∫ x, |W m x| ^ 3 ∂stdGaussianMaxMeasure m) + 4 * |E m| ^ 3)
      atTop (𝓝 (4 * M₃ + 4 * |Real.eulerMascheroniConstant| ^ 3)) :=
    (tendsto_integral_abs_pow_three_sub_div_stdGaussianMaxMeasure.const_mul 4).add
      (((continuous_abs.tendsto _).comp tendsto_integral_sub_div_stdGaussianMaxMeasure).pow 3
        |>.const_mul 4)
  let B : ℝ := 4 * M₃ + 4 * |Real.eulerMascheroniConstant| ^ 3 + 1
  refine isBigO_iff.mpr ⟨(2 * √2)⁻¹ * B, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    hcomb_lim.eventually (Iio_mem_nhds (lt_add_one _))] with m hm hltB
  have hb : 0 < gaussianMaxScale m := gaussianMaxScale_pos m
  have hx3 := integrable_abs_pow_stdGaussianMaxMeasure m 3
  have hW3 : Integrable (fun x : ℝ ↦ |W m x| ^ 3) (stdGaussianMaxMeasure m) := by
    refine (((hx3.const_mul 4).add (integrable_const (4 * |gaussianMaxCenter m| ^ 3))).const_mul
      ((gaussianMaxScale m)⁻¹ ^ 3)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]; dsimp only [W]
    rw [abs_div, abs_of_pos hb, div_pow, div_eq_mul_inv,
      mul_comm _ ((gaussianMaxScale m) ^ 3)⁻¹, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (abs_sub_pow_three_le x (gaussianMaxCenter m)) (by positivity)
  have hcen3 : Integrable (fun x : ℝ ↦ |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3)
      (stdGaussianMaxMeasure m) :=
    ((hx3.const_mul 4).add (integrable_const (4 * |∫ y, y ∂stdGaussianMaxMeasure m| ^ 3))).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact abs_sub_pow_three_le x _)
  have hpt (x : ℝ) : |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ≤
      gaussianMaxScale m ^ 3 * (4 * |W m x| ^ 3 + 4 * |E m| ^ 3) := by
    rw [show x - ∫ y, y ∂stdGaussianMaxMeasure m = gaussianMaxScale m * (W m x - E m) by
      dsimp only [W, E]; field_simp [hb.ne']; ring, abs_mul, abs_of_pos hb, mul_pow]
    exact mul_le_mul_of_nonneg_left (abs_sub_pow_three_le (W m x) (E m)) (by positivity)
  have hdom_rhs : Integrable (fun x : ℝ ↦ gaussianMaxScale m ^ 3 *
      (4 * |W m x| ^ 3 + 4 * |E m| ^ 3)) (stdGaussianMaxMeasure m) :=
    ((hW3.const_mul 4).add (integrable_const _)).const_mul _
  have hint_le : (∫ x, |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ∂stdGaussianMaxMeasure m) ≤
      gaussianMaxScale m ^ 3 *
        (4 * (∫ x, |W m x| ^ 3 ∂stdGaussianMaxMeasure m) + 4 * |E m| ^ 3) :=
    (integral_mono hcen3 hdom_rhs hpt).trans_eq
      (by rw [integral_const_mul, integral_add (hW3.const_mul 4) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul])
  have hrpow_pos : 0 < (Real.log (m : ℝ)) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (log_two_le_pos hm) _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
    Real.norm_of_nonneg hrpow_pos.le]
  calc (∫ x, |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ∂stdGaussianMaxMeasure m)
      ≤ gaussianMaxScale m ^ 3 * B :=
        hint_le.trans (mul_le_mul_of_nonneg_left hltB.le (by positivity))
    _ = ((2 * √2)⁻¹ * B) * (Real.log (m : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        rw [scale_pow_three_eq_rpow hm]; ring

/-- Global non-asymptotic third absolute central moment bound for `stdGaussianMaxMeasure m` across
all `2 ≤ m`. -/
theorem exists_pos_forall_two_le_integral_abs_sub_mean_pow_three_le :
    ∃ C > 0, ∀ m : ℕ, 2 ≤ m →
      ∫ x, |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ∂stdGaussianMaxMeasure m ≤
        C * (Real.log m) ^ (-(3 / 2 : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦
    ∫ x, |x - ∫ y, y ∂stdGaussianMaxMeasure m| ^ 3 ∂stdGaussianMaxMeasure m
  let g : ℕ → ℝ := fun m ↦ (Real.log (m : ℝ)) ^ (-(3 / 2 : ℝ))
  obtain ⟨C₀, hC₀_ev⟩ := isBigO_iff.mp integral_abs_sub_mean_pow_three_stdGaussianMaxMeasure_isBigO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC₀_ev
  let C_fin : ℝ := ∑ k ∈ Finset.Ico 2 N, |f k| / g k
  have hC_fin_nn : 0 ≤ C_fin := Finset.sum_nonneg fun k hk ↦ div_nonneg (abs_nonneg _)
    (Real.rpow_pos_of_pos (log_two_le_pos (Finset.mem_Ico.mp hk).1) _).le
  let C : ℝ := max C₀ (C_fin + 1)
  refine ⟨C, lt_of_lt_of_le (by linarith) (le_max_right C₀ (C_fin + 1)), fun m hm ↦ ?_⟩
  have hg_pos : 0 < g m := Real.rpow_pos_of_pos (log_two_le_pos hm) _
  have hf_nn : 0 ≤ f m := integral_nonneg fun _ ↦ by positivity
  rcases le_or_gt N m with hNm | hmN
  · have hbound := hN m hNm
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hg_pos.le] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_pos.le)
  · have hle_fin : |f m| / g m ≤ C_fin := Finset.single_le_sum
      (fun k hk ↦ div_nonneg (abs_nonneg _)
        (Real.rpow_pos_of_pos (log_two_le_pos (Finset.mem_Ico.mp hk).1) _).le)
      (Finset.mem_Ico.mpr ⟨hm, hmN⟩)
    rw [abs_of_nonneg hf_nn] at hle_fin
    exact (div_le_iff₀ hg_pos).mp
      (hle_fin.trans ((by linarith : C_fin ≤ C_fin + 1).trans (le_max_right _ _)))

end PaperLib.ProbabilityTheory
