module

public import PaperLib.Statistics.IsotonicRegression.ContinuousL2
public import PaperLib.Statistics.IsotonicRegression.Bregman
public import PaperLib.Statistics.GeneralizedLinear.Core.LogisticPoissonDeviance

import TauCeti.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointwise Bregman Divergence, Canonical GLM Deviance, and Continuous $L^2((0, 1))$ Isotonic Bridge

This module connects `ProbabilityTheory.bregmanPointwiseLoss`
(`PaperLib.Statistics.IsotonicRegression.Bregman`), the continuous $L^2((0, 1))$ isotonic cone
`ProbabilityTheory.isotoneConeIoo` and projection `ProbabilityTheory.isotoneProjIoo` /
`ProbabilityTheory.isotoneProjIooFun` (`PaperLib.Statistics.IsotonicRegression.ContinuousL2`),
and canonical-link exponential-dispersion GLM unit deviances
(`PaperLib.Statistics.GeneralizedLinear.Core.LogisticPoissonDeviance`).

All proofs use only standard Lean axioms.

## Main declarations

1. **Pointwise Bregman specializations and canonical GLM unit-deviance bridge**:
   - `bregmanPointwiseLoss_quadratic_eq_halfSq_simp`, `bregmanPointwiseLoss_half_mul_sq_eq`
   - `strictConvexOn_negEntropy_Ioi`, `bregmanPointwiseLoss_negEntropy_eq_poissonKL`
   - `poissonCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss`,
     `logisticCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss`,
     `gaussianCanonicalGLM_unitDeviance_eq_two_bregmanHalfSq`
2. **Convex-range preservation and monotone-link invariance**:
   - `isotoneProjIooFun_mem_of_ae_mem`, `isoLeftContRep_mem_of_ae_mem`
   - `mem_isotoneConeIoo_comp_monotone`, `mem_isotoneConeIoo_comp_monotoneOn`
   - `isotoneConeIoo_monotoneLink_invariance`, `isotoneConeIoo_strictMonoOn_link_invariance`
   - `isotoneConeIoo_canonicalGLM_meanFn_invariance`, `isotoneCone_monotoneLink_invariance`
3. **Barlow--Brunk--Robertson continuous $L^2((0, 1))$ and GLM Bregman optimality**:
   - `bregmanPointwiseLoss_isotoneProjIooFun_sub_identity`
   - `bregmanPointwiseLoss_isotoneProjIooFun_le`,
     `eq_ae_isotoneProjIooFun_of_bregmanPointwiseLoss_le`
   - `bregmanPointwiseLoss_isotoneProjIoo_le`, `eq_isotoneProjIoo_of_bregmanPointwiseLoss_le`
   - `bregmanIsotonic_lossInvariance_eq_l2Proj`,
     `bregmanIsotonic_lossInvariance_eq_l2Proj_essBounded`
   - `poissonGLM_isotoneLSE_minimizes_deviance`, `logisticGLM_isotoneLSE_minimizes_deviance`
4. **Sharpness counterexamples**:
   - `bregmanIsotonic_nonconvex_counterexample_Ioo`,
     `bregmanIsotonic_nonStrict_counterexample_Ioo`

## References

* T. Robertson, F. T. Wright, and R. L. Dykstra, *Order Restricted Statistical Inference*,
  Wiley, 1988, ISBN 0-471-91787-7.
* P. McCullagh and J. A. Nelder, *Generalized Linear Models*, 2nd ed., Chapman & Hall, 1989,
  doi:10.1007/978-1-4899-3242-6.
-/

public section

namespace PaperLib.Statistics.GeneralizedLinear

open MeasureTheory Filter Set ProbabilityTheory Matrix
open scoped Topology NNReal ENNReal

private noncomputable abbrev μIoo : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private lemma μIoo_ne_zero : μIoo ≠ 0 := by
  intro h
  have h1 : μIoo Set.univ = 0 := by rw [h]; simp
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo] at h1
  norm_num at h1

private lemma isFiniteMeasure_μIoo : IsFiniteMeasure μIoo :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; simp⟩

private lemma μIoo_null {s : Set ℝ} (hs : volume s = 0) : μIoo s = 0 :=
  nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ s).trans_eq hs)

private lemma integrableOn_Ioo_mul_of_memLp {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ 2 μIoo) (hg₂ : MemLp g₂ 2 μIoo) :
    IntegrableOn (fun t ↦ g₁ t * g₂ t) (Ioo (0 : ℝ) 1) volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hg₁.toLp g₁) (hg₂.toLp g₂)).congr ?_
  filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with _ h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]

private lemma hasDerivAt_negEntropy {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log x - x) (Real.log u) u := by
  have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu.ne')
  have hsub := hmul.fun_sub (hasDerivAt_id' u)
  have hval : 1 * Real.log u + u * u⁻¹ - 1 = Real.log u := by
    rw [one_mul, mul_inv_cancel₀ hu.ne']
    ring
  rwa [hval] at hsub

private lemma differentiableAt_negEntropy {u : ℝ} (hu : u ∈ Set.Ioi (0 : ℝ)) :
    DifferentiableAt ℝ (fun x : ℝ ↦ x * Real.log x - x) u :=
  (hasDerivAt_negEntropy hu).differentiableAt

private lemma strictConvexOn_binaryEntropy_Ioo :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1)
      (fun u : ℝ ↦ u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  have h1 : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun u : ℝ ↦ u * Real.log u) :=
    Real.strictConvexOn_mul_log.subset (fun _ hx ↦ hx.1.le) (convex_Ioo 0 1)
  have h2 : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun u : ℝ ↦ (1 - u) * Real.log (1 - u)) := by
    refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2.le
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2.le
    have hne' : 1 - x ≠ 1 - y := fun heq ↦ hxy (by linarith)
    have hlt := Real.strictConvexOn_mul_log.2 hx' hy' hne' ha hb hab
    have hcomb : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
      simp only [smul_eq_mul]
      nlinarith
    simpa only [hcomb] using hlt
  exact h1.add h2

private lemma hasDerivAt_binaryEntropy {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log x + (1 - x) * Real.log (1 - x))
      (Real.log (u / (1 - u))) u := by
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu0)
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    simpa using h
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - u)⁻¹ * (-1)) u :=
    (Real.hasDerivAt_log hu1).comp u hsub
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - u) + (1 - u) * ((1 - u)⁻¹ * (-1))) u :=
    hsub.fun_mul hlog
  have hsum := h1.fun_add h2
  have hval : (1 * Real.log u + u * u⁻¹) +
      ((-1) * Real.log (1 - u) + (1 - u) * ((1 - u)⁻¹ * (-1))) =
      Real.log (u / (1 - u)) := by
    rw [mul_inv_cancel₀ hu0, ← mul_assoc, mul_inv_cancel₀ hu1, Real.log_div hu0 hu1]
    ring
  rwa [hval] at hsum

/-! ### 1. Pointwise Bregman Specializations & Canonical GLM Unit-Deviance Bridge -/

section PointwiseBregmanGLMBridge

/-- Pointwise quadratic Bregman divergence generated by $u \mapsto u^2 / 2$. -/
@[simp, grind =]
theorem bregmanPointwiseLoss_quadratic_eq_halfSq_simp (y μ : ℝ) :
    bregmanPointwiseLoss (fun u : ℝ ↦ u ^ 2 / 2) y μ = (y - μ) ^ 2 / 2 := by
  have hderiv : deriv (fun u : ℝ ↦ u ^ 2 / 2) μ = μ := by
    simp [((hasDerivAt_pow 2 μ).div_const 2).deriv]
  rw [bregmanPointwiseLoss_def, hderiv]
  ring

/-- Pointwise quadratic Bregman divergence generated by $u \mapsto \frac{1}{2} u^2$. -/
theorem bregmanPointwiseLoss_half_mul_sq_eq (y μ : ℝ) :
    bregmanPointwiseLoss (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) y μ = (1 / 2 : ℝ) * (y - μ) ^ 2 := by
  have h : (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) = fun u : ℝ ↦ u ^ 2 / 2 := by
    ext u
    ring
  rw [h, bregmanPointwiseLoss_quadratic_eq_halfSq_simp]
  ring

/-- Strict convexity of the negative entropy generator $u \mapsto u \log u - u$ on $(0, \infty)$. -/
theorem strictConvexOn_negEntropy_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u * Real.log u - u) := by
  have h1 : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u * Real.log u) :=
    Real.strictConvexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ -u) :=
    (concaveOn_id (convex_Ioi 0)).neg
  exact (h1.add_convexOn h2).congr fun u _ ↦ (sub_eq_add_neg _ _).symm

/-- Identification of the negative-entropy Bregman divergence with the Poisson KL divergence
$y \log(y / \mu) - (y - \mu)$ for $y, \mu > 0$. -/
theorem bregmanPointwiseLoss_negEntropy_eq_poissonKL {y μ : ℝ} (hy : 0 < y) (hμ : 0 < μ) :
    bregmanPointwiseLoss (fun u : ℝ ↦ u * Real.log u - u) y μ =
      y * Real.log (y / μ) - (y - μ) := by
  rw [bregmanPointwiseLoss_def, (hasDerivAt_negEntropy hμ).deriv, Real.log_div hy.ne' hμ.ne']
  ring

/-- Identification of the Poisson canonical GLM unit deviance with twice the negative-entropy
pointwise Bregman loss. -/
theorem poissonCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss {y μ : ℝ}
    (hy : 0 < y) (hμ : 0 < μ) :
    poissonCanonicalGLM.unitDeviance y (Real.log y) (Real.log μ) =
      2 * bregmanPointwiseLoss (fun u : ℝ ↦ u * Real.log u - u) y μ := by
  rw [poissonCanonicalGLM_unitDeviance hy (Real.log μ), Real.exp_log hμ,
    bregmanPointwiseLoss_negEntropy_eq_poissonKL hy hμ]

/-- Identification of the Bernoulli-logistic canonical GLM unit deviance with twice the
binary-entropy pointwise Bregman loss on $(0, 1)$. -/
theorem logisticCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss {y μ : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    logisticCanonicalGLM.unitDeviance y (Real.log (y / (1 - y)))
        (Real.log (μ / (1 - μ))) =
      2 * bregmanPointwiseLoss
        (fun u : ℝ ↦ u * Real.log u + (1 - u) * Real.log (1 - u)) y μ := by
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hmean : logisticCanonicalGLM.meanFn (Real.log (μ / (1 - μ))) = μ := by
    rw [logisticCanonicalGLM_meanFn, Real.exp_log (div_pos hμ.1 h1μ)]
    field_simp [h1μ.ne']
    ring
  rw [logisticCanonicalGLM_unitDeviance_eq_kl hy.1 hy.2, hmean, bregmanPointwiseLoss_def,
    (hasDerivAt_binaryEntropy hμ).deriv, Real.log_div hy.1.ne' hμ.1.ne',
    Real.log_div h1y.ne' h1μ.ne', Real.log_div hμ.1.ne' h1μ.ne']
  ring

/-- Identification of the Gaussian canonical GLM unit deviance with twice the half-squared
pointwise Bregman loss. -/
theorem gaussianCanonicalGLM_unitDeviance_eq_two_bregmanHalfSq (y μ : ℝ) :
    gaussianCanonicalGLM.unitDeviance y y μ =
      2 * bregmanPointwiseLoss (fun u : ℝ ↦ u ^ 2 / 2) y μ := by
  rw [gaussianCanonicalGLM_unitDeviance, bregmanPointwiseLoss_quadratic_eq_halfSq_simp]
  ring

end PointwiseBregmanGLMBridge

/-! ### 2. Convex-Range Preservation & Monotone-Link Invariance -/

section ConvexRangeAndMonotoneLink

private lemma exists_monotoneOn_Ioo_ae_eq_of_monotoneOn_full {S : Set ℝ} {k : ℝ → ℝ}
    (hS_sub : S ⊆ Ioo (0 : ℝ) 1) (hS_ae : ∀ᵐ t ∂μIoo, t ∈ S) (hk : MonotoneOn k S) :
    ∃ j : ℝ → ℝ, MonotoneOn j (Ioo (0 : ℝ) 1) ∧ k =ᵐ[μIoo] j := by
  have hS_ne : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (S ∩ Ioo a b).Nonempty := by
    intro a b ha hab hb
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have hsub : Ioo a b ⊆ Sᶜ ∩ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨fun hxS ↦ notMem_empty x (he ▸ ⟨hxS, hx⟩), ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩⟩
    have hc : μIoo Sᶜ = 0 := ae_iff.mp hS_ae
    rw [Measure.restrict_apply' measurableSet_Ioo] at hc
    have hpos : (0 : ℝ≥0∞) < volume (Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hpos.ne' (measure_mono_null hsub hc)
  let j : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then sSup (k '' (S ∩ Ioo 0 u)) else 0
  have hj_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, BddAbove (k '' (S ∩ Ioo 0 u)) := fun u hu ↦ by
    obtain ⟨z, hzS, hzu⟩ := hS_ne u 1 hu.1.le hu.2 le_rfl
    exact ⟨k z, by rintro _ ⟨x, ⟨hxS, hxu⟩, rfl⟩; exact hk hxS hzS (hxu.2.trans hzu.1).le⟩
  have hj_mono : MonotoneOn j (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    simp only [j, hu, hv, ↓reduceIte]
    exact csSup_le_csSup (hj_bdd v hv) ((hS_ne 0 u le_rfl hu.1 hu.2.le).image _)
      (image_mono (inter_subset_inter_right S (Ioo_subset_Ioo_right huv)))
  have hj_le : ∀ u ∈ S, j u ≤ k u := fun u huS ↦ by
    have hu := hS_sub huS
    simp only [j, hu, ↓reduceIte]
    exact csSup_le ((hS_ne 0 u le_rfl hu.1 hu.2.le).image _)
      (by rintro _ ⟨x, ⟨hxS, hxu⟩, rfl⟩; exact hk hxS huS hxu.2.le)
  set B : Set ℝ := {u ∈ S | j u < k u}
  have hB_count : B.Countable := by
    choose q hq_gt hq_lt using fun u : B ↦ exists_rat_btwn u.2.2
    have hstep : ∀ a b : B, a.1 < b.1 → (q a : ℝ) < (q b : ℝ) := fun a b hab ↦ by
      have hb_Ioo := hS_sub b.2.1
      refine ((hq_lt a).trans_le ?_).trans (hq_gt b)
      simp only [j, hb_Ioo, ↓reduceIte]
      exact le_csSup (hj_bdd b.1 hb_Ioo) ⟨a.1, ⟨a.2.1, (hS_sub a.2.1).1, hab⟩, rfl⟩
    have hinj : Function.Injective q := fun u₁ u₂ hq_eq ↦ by
      rcases lt_trichotomy u₁.1 u₂.1 with hlt | heq | hgt
      · exact absurd (Rat.cast_inj.mpr hq_eq) (hstep u₁ u₂ hlt).ne
      · exact Subtype.ext heq
      · exact absurd (Rat.cast_inj.mpr hq_eq.symm) (hstep u₂ u₁ hgt).ne
    have : Countable B := hinj.countable
    exact to_countable B
  refine ⟨j, hj_mono, ?_⟩
  filter_upwards [hS_ae, compl_mem_ae_iff.mpr (μIoo_null (hB_count.measure_zero volume))] with
    u huS hB
  exact le_antisymm (not_lt.mp fun hlt ↦ hB ⟨huS, hlt⟩) (hj_le u huS)

/-- Convex-range preservation for the pointwise continuous isotonic projection
`isotoneProjIooFun`: if `s` is convex and `l t ∈ s` almost everywhere on `(0, 1)`, then
`isotoneProjIooFun l u ∈ s` at every `u ∈ (0, 1)`. -/
theorem isotoneProjIooFun_mem_of_ae_mem {s : Set ℝ} (hs : Convex ℝ s) {l : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), l t ∈ s) :
    ∀ u ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l u ∈ s := by
  intro u hu
  by_contra hju
  set j := isotoneProjIooFun l
  have hcases : (∀ y ∈ s, j u < y) ∨ (∀ x ∈ s, x < j u) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨x, hx, hxj⟩, ⟨y, hy, hjy⟩⟩ := hboth
    exact hju (hs.ordConnected.out hx hy ⟨hxj, hjy⟩)
  have hj_meas := measurable_isotoneProjIooFun l
  have hlj_int : Integrable (fun t ↦ l t - j t) μIoo :=
    (hl.sub (memLp_isotoneProjIooFun hl)).integrable one_le_two
  rcases hcases with hgt | hlt
  · let ψ : ℝ → ℝ := (Iic (j u)).indicator 1
    have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Iic
    have hint : IntegrableOn (fun t ↦ (l t - j t) * ψ (j t)) (Ioo (0 : ℝ) 1) volume := by
      refine hlj_int.norm.mono'
        (hlj_int.aestronglyMeasurable.mul (hψ_meas.comp hj_meas).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs]
      by_cases ht : j t ∈ Iic (j u)
      · simp [ψ, ht]
      · simp [ψ, ht]
    have hzero : ∫ t in Ioo (0 : ℝ) 1, (l t - j t) * ψ (j t) = 0 :=
      integral_sub_isotoneProjIooFun_mul_comp_eq_zero hl hint
    have hnonneg : 0 ≤ᵐ[μIoo] fun t ↦ (l t - j t) * ψ (j t) := by
      filter_upwards [hl_mem] with t ht
      dsimp only [ψ, Pi.zero_apply]
      by_cases hjt : j t ≤ j u
      · rw [indicator_of_mem hjt, Pi.one_apply, mul_one]
        linarith [hgt (l t) ht]
      · rw [indicator_of_notMem hjt, mul_zero]
    have hsub_Ioo : Ioo (0 : ℝ) u ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hu.2.le
    have hl_u : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) u)), l t ∈ s :=
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hl_mem
    have hpos_u : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) u)), 0 < (l t - j t) * ψ (j t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hl_u] with t ht hts
      have hjt : j t ≤ j u := monotoneOn_isotoneProjIooFun l (hsub_Ioo ht) hu ht.2.le
      dsimp only [ψ]
      rw [indicator_of_mem hjt, Pi.one_apply, mul_one]
      linarith [hgt (l t) hts]
    have hint_u : Integrable (fun t ↦ (l t - j t) * ψ (j t))
        (volume.restrict (Ioo (0 : ℝ) u)) := hint.mono_set hsub_Ioo
    have hle0 : ∫ t in Ioo (0 : ℝ) u, (l t - j t) * ψ (j t) ≤ 0 := by
      calc ∫ t in Ioo (0 : ℝ) u, (l t - j t) * ψ (j t)
          ≤ ∫ t in Ioo (0 : ℝ) 1, (l t - j t) * ψ (j t) :=
            setIntegral_mono_set hint hnonneg hsub_Ioo.eventuallySubset
        _ = 0 := hzero
    have hge0 : 0 ≤ ∫ t in Ioo (0 : ℝ) u, (l t - j t) * ψ (j t) :=
      integral_nonneg_of_ae (hpos_u.mono fun _ h ↦ h.le)
    have hae0 : (fun t ↦ (l t - j t) * ψ (j t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) u)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hpos_u.mono fun _ h ↦ h.le) hint_u).mp
        (le_antisymm hle0 hge0)
    have hfalse : ∀ᵐ (_ : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) u)), False :=
      (hpos_u.and hae0).mono fun _ ⟨hpos, hzero'⟩ ↦ hpos.ne' hzero'
    have hvol : volume (Ioo (0 : ℝ) u) = 0 := by
      rw [ae_iff] at hfalse
      simpa [Measure.restrict_apply MeasurableSet.univ] using hfalse
    rw [Real.volume_Ioo] at hvol
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu.1)).ne' hvol
  · let ψ : ℝ → ℝ := (Ici (j u)).indicator 1
    have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Ici
    have hint : IntegrableOn (fun t ↦ (l t - j t) * ψ (j t)) (Ioo (0 : ℝ) 1) volume := by
      refine hlj_int.norm.mono'
        (hlj_int.aestronglyMeasurable.mul (hψ_meas.comp hj_meas).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs]
      by_cases ht : j t ∈ Ici (j u)
      · simp [ψ, ht]
      · simp [ψ, ht]
    have hzero : ∫ t in Ioo (0 : ℝ) 1, -((l t - j t) * ψ (j t)) = 0 := by
      rw [integral_neg, integral_sub_isotoneProjIooFun_mul_comp_eq_zero hl hint, neg_zero]
    have hnonneg : 0 ≤ᵐ[μIoo] fun t ↦ -((l t - j t) * ψ (j t)) := by
      filter_upwards [hl_mem] with t ht
      dsimp only [ψ, Pi.zero_apply]
      by_cases hjt : j u ≤ j t
      · rw [indicator_of_mem hjt, Pi.one_apply, mul_one]
        linarith [hlt (l t) ht]
      · rw [indicator_of_notMem hjt, mul_zero, neg_zero]
    have hsub_Ioo : Ioo u 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hu.1.le
    have hl_u : ∀ᵐ t ∂(volume.restrict (Ioo u 1)), l t ∈ s :=
      ae_restrict_of_ae_restrict_of_subset hsub_Ioo hl_mem
    have hpos_u : ∀ᵐ t ∂(volume.restrict (Ioo u 1)), 0 < -((l t - j t) * ψ (j t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hl_u] with t ht hts
      have hjt : j u ≤ j t := monotoneOn_isotoneProjIooFun l hu (hsub_Ioo ht) ht.1.le
      dsimp only [ψ]
      rw [indicator_of_mem hjt, Pi.one_apply, mul_one]
      linarith [hlt (l t) hts]
    have hint_u : Integrable (fun t ↦ -((l t - j t) * ψ (j t)))
        (volume.restrict (Ioo u 1)) := hint.neg.mono_set hsub_Ioo
    have hle0 : ∫ t in Ioo u 1, -((l t - j t) * ψ (j t)) ≤ 0 := by
      calc ∫ t in Ioo u 1, -((l t - j t) * ψ (j t))
          ≤ ∫ t in Ioo (0 : ℝ) 1, -((l t - j t) * ψ (j t)) :=
            setIntegral_mono_set hint.neg hnonneg hsub_Ioo.eventuallySubset
        _ = 0 := hzero
    have hge0 : 0 ≤ ∫ t in Ioo u 1, -((l t - j t) * ψ (j t)) :=
      integral_nonneg_of_ae (hpos_u.mono fun _ h ↦ h.le)
    have hae0 : (fun t ↦ -((l t - j t) * ψ (j t))) =ᵐ[volume.restrict (Ioo u 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hpos_u.mono fun _ h ↦ h.le) hint_u).mp
        (le_antisymm hle0 hge0)
    have hfalse : ∀ᵐ (_ : ℝ) ∂(volume.restrict (Ioo u 1)), False :=
      (hpos_u.and hae0).mono fun _ ⟨hpos, hzero'⟩ ↦ hpos.ne' hzero'
    have hvol : volume (Ioo u 1) = 0 := by
      rw [ae_iff] at hfalse
      simpa [Measure.restrict_apply MeasurableSet.univ] using hfalse
    rw [Real.volume_Ioo] at hvol
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu.2)).ne' hvol

/-- Convex-range preservation for the left-continuous canonical representative
`isoLeftContRep g` of any `g ∈ isotoneConeIoo` whose values lie in `s` a.e. -/
theorem isoLeftContRep_mem_of_ae_mem {s : Set ℝ} (hs : Convex ℝ s)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hg : g ∈ isotoneConeIoo)
    (hg_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (g : ℝ → ℝ) t ∈ s) :
    ∀ u ∈ Ioo (0 : ℝ) 1, isoLeftContRep g u ∈ s := by
  intro u hu
  have hl : MemLp (g : ℝ → ℝ) 2 μIoo := Lp.memLp g
  have hrep : isotoneProjIooFun (g : ℝ → ℝ) u = isoLeftContRep g u := by
    rw [isotoneProjIooFun_def, dite_eq_left hl, Lp.toLp_coeFn g, isotoneProjIoo_eq_self_of_mem hg]
  rw [← hrep]
  exact isotoneProjIooFun_mem_of_ae_mem hs hl hg_mem u hu

/-- Composition with a monotone function `ψ : ℝ → ℝ` preserves membership in `isotoneConeIoo`. -/
theorem mem_isotoneConeIoo_comp_monotone {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hf : f ∈ isotoneConeIoo)
    (hψ_lp : MemLp (fun t ↦ ψ (f t)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    hψ_lp.toLp (fun t ↦ ψ (f t)) ∈ isotoneConeIoo := by
  obtain ⟨j, hj, hfj⟩ := mem_isotoneConeIoo_iff.mp hf
  refine mem_isotoneConeIoo_iff.mpr ⟨fun t ↦ ψ (j t), ?_, ?_⟩
  · intro x hx y hy hxy
    exact hψ (hj hx hy hxy)
  · refine hψ_lp.coeFn_toLp.trans ?_
    exact hfj.mono fun t ht ↦ congrArg ψ ht

/-- Composition with a function `ψ` monotone on `s` preserves membership in `isotoneConeIoo`
whenever `(f : ℝ → ℝ) t ∈ s` almost everywhere on `(0, 1)`. -/
theorem mem_isotoneConeIoo_comp_monotoneOn {s : Set ℝ} {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ s)
    {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hf : f ∈ isotoneConeIoo)
    (hf_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) t ∈ s)
    (hψ_lp : MemLp (fun t ↦ ψ (f t)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    hψ_lp.toLp (fun t ↦ ψ (f t)) ∈ isotoneConeIoo := by
  obtain ⟨j, hj, hfj⟩ := mem_isotoneConeIoo_iff.mp hf
  set S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | (f : ℝ → ℝ) t ∈ s ∧ (f : ℝ → ℝ) t = j t}
  have hS_sub : S ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ht.1
  have hS_ae : ∀ᵐ t ∂μIoo, t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_mem, hfj] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  have hk_mono : MonotoneOn (fun t ↦ ψ (f t)) S := by
    intro x hx y hy hxy
    have hfx_le : (f : ℝ → ℝ) x ≤ (f : ℝ → ℝ) y := by
      rw [hx.2.2, hy.2.2]
      exact hj hx.1 hy.1 hxy
    exact hψ hx.2.1 hy.2.1 hfx_le
  obtain ⟨j', hj'_mono, hj'_ae⟩ :=
    exists_monotoneOn_Ioo_ae_eq_of_monotoneOn_full hS_sub hS_ae hk_mono
  exact mem_isotoneConeIoo_iff.mpr ⟨j', hj'_mono, hψ_lp.coeFn_toLp.trans hj'_ae⟩

/-- Strictly monotone link invariance of `isotoneConeIoo`: for `StrictMono ψ`,
`ψ ∘ f ∈ isotoneConeIoo ↔ f ∈ isotoneConeIoo`. -/
theorem isotoneConeIoo_monotoneLink_invariance {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hψ_lp : MemLp (fun t ↦ ψ (f t)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    hψ_lp.toLp (fun t ↦ ψ (f t)) ∈ isotoneConeIoo ↔ f ∈ isotoneConeIoo := by
  refine ⟨fun hcomp ↦ ?_, fun hf ↦ mem_isotoneConeIoo_comp_monotone hψ.monotone hf hψ_lp⟩
  obtain ⟨j, hj, hcomp_ae⟩ := mem_isotoneConeIoo_iff.mp hcomp
  have hψf_ae : (fun t ↦ ψ (f t)) =ᵐ[μIoo] j := hψ_lp.coeFn_toLp.symm.trans hcomp_ae
  set S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | ψ (f t) = j t}
  have hS_sub : S ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ht.1
  have hS_ae : ∀ᵐ t ∂μIoo, t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hψf_ae] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  have hf_mono : MonotoneOn (f : ℝ → ℝ) S := by
    intro x hx y hy hxy
    have hψxy : ψ (f x) ≤ ψ (f y) := by
      rw [hx.2, hy.2]
      exact hj hx.1 hy.1 hxy
    exact hψ.le_iff_le.mp hψxy
  obtain ⟨j', hj'_mono, hj'_ae⟩ :=
    exists_monotoneOn_Ioo_ae_eq_of_monotoneOn_full hS_sub hS_ae hf_mono
  exact mem_isotoneConeIoo_iff.mpr ⟨j', hj'_mono, hj'_ae⟩

/-- Domain-restricted strictly monotone link invariance of `isotoneConeIoo`: for
`StrictMonoOn ψ s` and `f t ∈ s` a.e. on `(0, 1)`, `ψ ∘ f ∈ isotoneConeIoo ↔ f ∈ isotoneConeIoo`. -/
theorem isotoneConeIoo_strictMonoOn_link_invariance {s : Set ℝ} {ψ : ℝ → ℝ}
    (hψ : StrictMonoOn ψ s) (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) t ∈ s)
    (hψ_lp : MemLp (fun t ↦ ψ (f t)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    hψ_lp.toLp (fun t ↦ ψ (f t)) ∈ isotoneConeIoo ↔ f ∈ isotoneConeIoo := by
  refine ⟨fun hcomp ↦ ?_,
    fun hf ↦ mem_isotoneConeIoo_comp_monotoneOn hψ.monotoneOn hf hf_mem hψ_lp⟩
  obtain ⟨j, hj, hcomp_ae⟩ := mem_isotoneConeIoo_iff.mp hcomp
  have hψf_ae : (fun t ↦ ψ (f t)) =ᵐ[μIoo] j := hψ_lp.coeFn_toLp.symm.trans hcomp_ae
  set S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | (f : ℝ → ℝ) t ∈ s ∧ ψ (f t) = j t}
  have hS_sub : S ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ht.1
  have hS_ae : ∀ᵐ t ∂μIoo, t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_mem, hψf_ae] with t ht1 ht2 ht3
    exact ⟨ht1, ht2, ht3⟩
  have hf_mono : MonotoneOn (f : ℝ → ℝ) S := by
    intro x hx y hy hxy
    have hψxy : ψ (f x) ≤ ψ (f y) := by
      rw [hx.2.2, hy.2.2]
      exact hj hx.1 hy.1 hxy
    exact hψ.le_iff_le hx.2.1 hy.2.1 |>.mp hψxy
  obtain ⟨j', hj'_mono, hj'_ae⟩ :=
    exists_monotoneOn_Ioo_ae_eq_of_monotoneOn_full hS_sub hS_ae hf_mono
  exact mem_isotoneConeIoo_iff.mpr ⟨j', hj'_mono, hj'_ae⟩

/-- Canonical GLM mean-function link invariance on `isotoneConeIoo`: whenever `m.varFn η > 0`
for all `η`, `m.meanFn ∘ f ∈ isotoneConeIoo ↔ f ∈ isotoneConeIoo`. -/
theorem isotoneConeIoo_canonicalGLM_meanFn_invariance (m : CanonicalGLM)
    (hvar : ∀ η : ℝ, 0 < m.varFn η)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hmean : MemLp (fun t ↦ m.meanFn (f t)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    hmean.toLp (fun t ↦ m.meanFn (f t)) ∈ isotoneConeIoo ↔ f ∈ isotoneConeIoo := by
  have hmono : StrictMono m.meanFn :=
    strictMono_of_deriv_pos fun η ↦ (hasDerivAt_meanFn m η).deriv ▸ hvar η
  exact isotoneConeIoo_monotoneLink_invariance hmono f hmean

/-- Finite-dimensional strictly monotone link invariance for `isotoneCone x`: for
`StrictMonoOn ψ s` and `∀ i, f i ∈ s`, `(fun i ↦ ψ (f i)) ∈ isotoneCone x ↔ f ∈ isotoneCone x`. -/
theorem isotoneCone_monotoneLink_invariance {ι X : Type*} [LE X]
    {s : Set ℝ} {ψ : ℝ → ℝ} (hψ : StrictMonoOn ψ s)
    (x : ι → X) {f : ι → ℝ} (hf_mem : ∀ i, f i ∈ s) :
    (fun i ↦ ψ (f i)) ∈ isotoneCone x ↔ f ∈ isotoneCone x := by
  refine ⟨fun hcomp i j hij ↦ ?_, fun hf i j hij ↦ ?_⟩
  · exact (hψ.le_iff_le (hf_mem i) (hf_mem j)).mp (hcomp hij)
  · exact hψ.monotoneOn (hf_mem i) (hf_mem j) (hf hij)

end ConvexRangeAndMonotoneLink

/-! ### 3. Barlow--Brunk--Robertson Continuous $L^2((0, 1))$ & GLM Bregman Optimality -/

section ContinuousAndGLMBregmanOptimality

/-- Continuous three-point + orthogonality + polar-cone decomposition identity for pointwise
Bregman divergences around `isotoneProjIooFun l`. -/
theorem bregmanPointwiseLoss_isotoneProjIooFun_sub_identity
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u) {l g : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), l t ∈ s)
    (hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1))
    (hg_mem : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ s)
    (hdj : MemLp (fun t ↦ deriv φ (isotoneProjIooFun l t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hdg : MemLp (fun t ↦ deriv φ (g t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_j : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t))
      (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (l t) (g t)) (Ioo (0 : ℝ) 1)) :
    ((∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t)) -
        (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t)) =
      (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t)) +
        (-∫ t in Ioo (0 : ℝ) 1, (l t - isotoneProjIooFun l t) * deriv φ (g t))) ∧
      IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t))
        (Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t)) ∧
      0 ≤ -∫ t in Ioo (0 : ℝ) 1, (l t - isotoneProjIooFun l t) * deriv φ (g t) := by
  set j := isotoneProjIooFun l
  have hj_mem : ∀ t ∈ Ioo (0 : ℝ) 1, j t ∈ s :=
    isotoneProjIooFun_mem_of_ae_mem hφ.1 hl hl_mem
  have hlj : MemLp (fun t ↦ l t - j t) 2 μIoo := hl.sub (memLp_isotoneProjIooFun hl)
  have hint_orth : IntegrableOn (fun t ↦ (l t - j t) * deriv φ (j t)) (Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_mul_of_memLp hlj hdj
  have hint_var : IntegrableOn (fun t ↦ (l t - j t) * deriv φ (g t)) (Ioo (0 : ℝ) 1) :=
    integrableOn_Ioo_mul_of_memLp hlj hdg
  have h_eq_fn : ∀ t : ℝ, bregmanPointwiseLoss φ (j t) (g t) =
      bregmanPointwiseLoss φ (l t) (g t) - bregmanPointwiseLoss φ (l t) (j t) -
        (l t - j t) * deriv φ (j t) + (l t - j t) * deriv φ (g t) := fun t ↦ by
    rw [bregmanPointwiseLoss_three_point φ (l t) (j t) (g t)]
    ring
  have hint_jg : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (j t) (g t)) (Ioo (0 : ℝ) 1) := by
    rw [show (fun t ↦ bregmanPointwiseLoss φ (j t) (g t)) =
      fun t ↦ (bregmanPointwiseLoss φ (l t) (g t) - bregmanPointwiseLoss φ (l t) (j t) -
        (l t - j t) * deriv φ (j t)) + (l t - j t) * deriv φ (g t) from funext h_eq_fn]
    exact ((hint_g.sub hint_j).sub hint_orth).add hint_var
  have h_orth : ∫ t in Ioo (0 : ℝ) 1, (l t - j t) * deriv φ (j t) = 0 :=
    integral_sub_isotoneProjIooFun_mul_comp_eq_zero_of_memLp hl hdj
  have h_deriv_mono : MonotoneOn (fun t ↦ deriv φ (g t)) (Ioo (0 : ℝ) 1) :=
    fun x hx y hy hxy ↦ hφ.monotoneOn_deriv hdiff (hg_mem x hx) (hg_mem y hy) (hg_mono hx hy hxy)
  have h_var : ∫ t in Ioo (0 : ℝ) 1, (l t - j t) * deriv φ (g t) ≤ 0 :=
    integral_sub_isotoneProjIooFun_mul_le_zero hl hdg h_deriv_mono
  have h_id : (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t)) -
        (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (j t)) =
      (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (j t) (g t)) +
        (-∫ t in Ioo (0 : ℝ) 1, (l t - j t) * deriv φ (g t)) := by
    rw [← integral_sub hint_g hint_j]
    have hsplit : (fun t ↦ bregmanPointwiseLoss φ (l t) (g t) -
      bregmanPointwiseLoss φ (l t) (j t)) =
        fun t ↦ bregmanPointwiseLoss φ (j t) (g t) + (l t - j t) * deriv φ (j t) -
          (l t - j t) * deriv φ (g t) := by
      ext t
      rw [bregmanPointwiseLoss_three_point φ (l t) (j t) (g t)]
      ring
    have hsub1 : (∫ t in Ioo (0 : ℝ) 1,
        (bregmanPointwiseLoss φ (j t) (g t) + (l t - j t) * deriv φ (j t)) -
        (l t - j t) * deriv φ (g t)) =
        (∫ t in Ioo (0 : ℝ) 1,
          bregmanPointwiseLoss φ (j t) (g t) + (l t - j t) * deriv φ (j t)) -
        ∫ t in Ioo (0 : ℝ) 1, (l t - j t) * deriv φ (g t) :=
      integral_sub (hint_jg.add hint_orth) hint_var
    have hadd1 : (∫ t in Ioo (0 : ℝ) 1,
        bregmanPointwiseLoss φ (j t) (g t) + (l t - j t) * deriv φ (j t)) =
        (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (j t) (g t)) +
        ∫ t in Ioo (0 : ℝ) 1, (l t - j t) * deriv φ (j t) :=
      integral_add hint_jg hint_orth
    rw [hsplit, hsub1, hadd1, h_orth, add_zero, sub_eq_add_neg]
  refine ⟨h_id, hint_jg, fun t ht ↦ ?_, neg_nonneg.mpr h_var⟩
  exact bregmanPointwiseLoss_nonneg hφ (hj_mem t ht) (hg_mem t ht) (hdiff (g t) (hg_mem t ht))

/-- Function-level Barlow--Brunk--Robertson Bregman optimality on $L^2((0, 1))$:
`isotoneProjIooFun l` minimizes the integrated pointwise Bregman loss over all monotone
competitors `g` taking values in `s`. -/
theorem bregmanPointwiseLoss_isotoneProjIooFun_le
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u) {l g : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), l t ∈ s)
    (hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1))
    (hg_mem : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ s)
    (hdj : MemLp (fun t ↦ deriv φ (isotoneProjIooFun l t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hdg : MemLp (fun t ↦ deriv φ (g t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_j : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t))
      (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (l t) (g t)) (Ioo (0 : ℝ) 1)) :
    ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) ≤
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t) := by
  obtain ⟨h_id, _, h_nonneg, h_var⟩ :=
    bregmanPointwiseLoss_isotoneProjIooFun_sub_identity
      hφ hdiff hl hl_mem hg_mono hg_mem hdj hdg hint_j hint_g
  have h_ae_nn : ∀ᵐ t ∂μIoo, 0 ≤ bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ h_nonneg t ht
  have h_int_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t) :=
    integral_nonneg_of_ae h_ae_nn
  linarith

/-- Function-level uniqueness in Barlow--Brunk--Robertson Bregman optimality on $L^2((0, 1))$:
for strictly convex `φ`, any monotone competitor `g` achieving loss at most that of
`isotoneProjIooFun l` agrees with `isotoneProjIooFun l` almost everywhere on `(0, 1)`. -/
theorem eq_ae_isotoneProjIooFun_of_bregmanPointwiseLoss_le
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u) {l g : ℝ → ℝ}
    (hl : MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hl_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), l t ∈ s)
    (hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1))
    (hg_mem : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ s)
    (hdj : MemLp (fun t ↦ deriv φ (isotoneProjIooFun l t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hdg : MemLp (fun t ↦ deriv φ (g t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_j : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t))
      (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (l t) (g t)) (Ioo (0 : ℝ) 1))
    (hle : ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t) ≤
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t)) :
    g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] isotoneProjIooFun l := by
  obtain ⟨h_id, hint_jg, h_nonneg, h_var⟩ :=
    bregmanPointwiseLoss_isotoneProjIooFun_sub_identity
      hφ.convexOn hdiff hl hl_mem hg_mono hg_mem hdj hdg hint_j hint_g
  have h_ae_nn : 0 ≤ᵐ[μIoo] fun t ↦ bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ h_nonneg t ht
  have h_int_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t) :=
    integral_nonneg_of_ae h_ae_nn
  have h_int_zero :
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t) = 0 := by
    linarith
  have h_ae_zero :
      (fun t ↦ bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t)) =ᵐ[μIoo] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae h_ae_nn hint_jg).mp h_int_zero
  have hj_mem : ∀ t ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l t ∈ s :=
    isotoneProjIooFun_mem_of_ae_mem hφ.convexOn.1 hl hl_mem
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_zero] with t ht hzt
  by_contra hne
  have hpos : 0 < bregmanPointwiseLoss φ (isotoneProjIooFun l t) (g t) :=
    bregmanPointwiseLoss_pos_of_ne hφ (hj_mem t ht) (hg_mem t ht) (Ne.symm hne)
      (hdiff (g t) (hg_mem t ht))
  exact hpos.ne' hzt

private lemma lp_bregman_bridge {s : Set ℝ} {φ : ℝ → ℝ} (hs : Convex ℝ s)
    (f : Lp ℝ 2 μIoo) {g : Lp ℝ 2 μIoo} (hg_cone : g ∈ isotoneConeIoo)
    (hg_mem : ∀ᵐ t ∂μIoo, (g : ℝ → ℝ) t ∈ s)
    (hd_proj : MemLp (fun t ↦ deriv φ ((isotoneProjIoo f : ℝ → ℝ) t)) 2 μIoo)
    (hd_g : MemLp (fun t ↦ deriv φ ((g : ℝ → ℝ) t)) 2 μIoo)
    (hint_proj : IntegrableOn
      (fun t ↦ bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (f t) (g t)) (Ioo (0 : ℝ) 1)) :
    isotoneProjIooFun (f : ℝ → ℝ) =ᵐ[μIoo] (isotoneProjIoo f : ℝ → ℝ) ∧
      (g : ℝ → ℝ) =ᵐ[μIoo] isoLeftContRep g ∧
      MonotoneOn (isoLeftContRep g) (Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, isoLeftContRep g t ∈ s) ∧
      MemLp (fun t ↦ deriv φ (isotoneProjIooFun (f : ℝ → ℝ) t)) 2 μIoo ∧
      MemLp (fun t ↦ deriv φ (isoLeftContRep g t)) 2 μIoo ∧
      IntegrableOn
        (fun t ↦ bregmanPointwiseLoss φ (f t) (isotoneProjIooFun (f : ℝ → ℝ) t)) (Ioo (0 : ℝ) 1) ∧
      IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (f t) (isoLeftContRep g t)) (Ioo (0 : ℝ) 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (isotoneProjIooFun (f : ℝ → ℝ) t) =
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t) ∧
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (isoLeftContRep g t) =
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (g t) := by
  have hl : MemLp (f : ℝ → ℝ) 2 μIoo := Lp.memLp f
  have hproj_ae : isotoneProjIooFun (f : ℝ → ℝ) =ᵐ[μIoo] (isotoneProjIoo f : ℝ → ℝ) := by
    simpa only [Lp.toLp_coeFn] using isotoneProjIooFun_ae_eq hl
  have hg_ae : (g : ℝ → ℝ) =ᵐ[μIoo] isoLeftContRep g := ae_eq_isoLeftContRep hg_cone
  have hloss_proj_ae :
      (fun t ↦ bregmanPointwiseLoss φ (f t) (isotoneProjIooFun (f : ℝ → ℝ) t)) =ᵐ[μIoo]
        fun t ↦ bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t) :=
    hproj_ae.mono fun t ht ↦ congrArg (bregmanPointwiseLoss φ (f t)) ht
  have hloss_g_ae :
      (fun t ↦ bregmanPointwiseLoss φ (f t) (isoLeftContRep g t)) =ᵐ[μIoo]
        fun t ↦ bregmanPointwiseLoss φ (f t) (g t) :=
    hg_ae.mono fun t ht ↦ congrArg (bregmanPointwiseLoss φ (f t)) ht.symm
  exact ⟨hproj_ae, hg_ae, monotoneOn_isoLeftContRep hg_cone,
    isoLeftContRep_mem_of_ae_mem hs hg_cone hg_mem,
    hd_proj.ae_eq (hproj_ae.mono fun _ ht ↦ congrArg (deriv φ) ht.symm),
    hd_g.ae_eq (hg_ae.mono fun _ ht ↦ congrArg (deriv φ) ht),
    hint_proj.congr_fun_ae hloss_proj_ae.symm, hint_g.congr_fun_ae hloss_g_ae.symm,
    integral_congr_ae hloss_proj_ae, integral_congr_ae hloss_g_ae⟩

/-- $L^2((0, 1))$-level Barlow--Brunk--Robertson Bregman optimality for `isotoneProjIoo f`. -/
theorem bregmanPointwiseLoss_isotoneProjIoo_le
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) t ∈ s)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hg_cone : g ∈ isotoneConeIoo)
    (hg_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (g : ℝ → ℝ) t ∈ s)
    (hd_proj : MemLp (fun t ↦ deriv φ ((isotoneProjIoo f : ℝ → ℝ) t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hd_g : MemLp (fun t ↦ deriv φ ((g : ℝ → ℝ) t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_proj : IntegrableOn
      (fun t ↦ bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (f t) (g t)) (Ioo (0 : ℝ) 1)) :
    ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t) ≤
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (g t) := by
  obtain ⟨_, _, hg'_mono, hg'_mem, hdj, hdg', hint_j, hint_g', hint_eq_p, hint_eq_g⟩ :=
    lp_bregman_bridge hφ.1 f hg_cone hg_mem hd_proj hd_g hint_proj hint_g
  rw [← hint_eq_p, ← hint_eq_g]
  exact bregmanPointwiseLoss_isotoneProjIooFun_le
    hφ hdiff (Lp.memLp f) hf_mem hg'_mono hg'_mem hdj hdg' hint_j hint_g'

/-- $L^2((0, 1))$-level uniqueness in Barlow--Brunk--Robertson Bregman optimality for strictly
convex `φ`. -/
theorem eq_isotoneProjIoo_of_bregmanPointwiseLoss_le
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) t ∈ s)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hg_cone : g ∈ isotoneConeIoo)
    (hg_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (g : ℝ → ℝ) t ∈ s)
    (hd_proj : MemLp (fun t ↦ deriv φ ((isotoneProjIoo f : ℝ → ℝ) t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hd_g : MemLp (fun t ↦ deriv φ ((g : ℝ → ℝ) t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_proj : IntegrableOn
      (fun t ↦ bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (f t) (g t)) (Ioo (0 : ℝ) 1))
    (hle : ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (g t) ≤
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) :
    g = isotoneProjIoo f := by
  obtain ⟨hproj_ae, hg_ae, hg'_mono, hg'_mem, hdj, hdg', hint_j, hint_g', hint_eq_p, hint_eq_g⟩ :=
    lp_bregman_bridge hφ.convexOn.1 f hg_cone hg_mem hd_proj hd_g hint_proj hint_g
  rw [← hint_eq_p, ← hint_eq_g] at hle
  have hae := eq_ae_isotoneProjIooFun_of_bregmanPointwiseLoss_le
    hφ hdiff (Lp.memLp f) hf_mem hg'_mono hg'_mem hdj hdg' hint_j hint_g' hle
  exact Lp.ext_iff.mpr ((hg_ae.trans hae).trans hproj_ae)

/-- Bregman loss-invariance equivalence for continuous $L^2((0, 1))$ isotonic regression:
under strict convexity, a competitor `g ∈ isotoneConeIoo` attains Bregman loss at most that of
the $L^2$ isotonic projection `isotoneProjIoo f` if and only if `g = isotoneProjIoo f`. -/
theorem bregmanIsotonic_lossInvariance_eq_l2Proj
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) t ∈ s)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hg_cone : g ∈ isotoneConeIoo)
    (hg_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (g : ℝ → ℝ) t ∈ s)
    (hd_proj : MemLp (fun t ↦ deriv φ ((isotoneProjIoo f : ℝ → ℝ) t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hd_g : MemLp (fun t ↦ deriv φ ((g : ℝ → ℝ) t)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hint_proj : IntegrableOn
      (fun t ↦ bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) (Ioo (0 : ℝ) 1))
    (hint_g : IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (f t) (g t)) (Ioo (0 : ℝ) 1)) :
    (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (g t) ≤
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) ↔
      g = isotoneProjIoo f := by
  refine ⟨fun hle ↦ eq_isotoneProjIoo_of_bregmanPointwiseLoss_le
    hφ hdiff f hf_mem hg_cone hg_mem hd_proj hd_g hint_proj hint_g hle, ?_⟩
  rintro rfl
  exact le_rfl

/-- Essentially bounded corollary of `bregmanIsotonic_lossInvariance_eq_l2Proj` on a compact
subinterval `[a, b] ⊆ s`: all `MemLp` and `IntegrableOn` hypotheses on `deriv φ` and
`bregmanPointwiseLoss` are discharged automatically. -/
theorem bregmanIsotonic_lossInvariance_eq_l2Proj_essBounded
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {a b : ℝ} (hab : a ≤ b) (hsab : Icc a b ⊆ s)
    (hcont_deriv : ContinuousOn (deriv φ) (Icc a b))
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (f : ℝ → ℝ) t ∈ Icc a b)
    {g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hg_cone : g ∈ isotoneConeIoo)
    (hg_mem : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (g : ℝ → ℝ) t ∈ Icc a b) :
    (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) (g t) ≤
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (f t) ((isotoneProjIoo f : ℝ → ℝ) t)) ↔
      g = isotoneProjIoo f := by
  let _ : IsFiniteMeasure μIoo := isFiniteMeasure_μIoo
  let p : ℝ → ℝ := fun u ↦ max a (min b u)
  have hp_cont : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hp_mem : ∀ u : ℝ, p u ∈ Icc a b := fun u ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hp_eq : ∀ u ∈ Icc a b, p u = u := fun u hu ↦ by
    dsimp only [p]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hcont_φ : ContinuousOn φ (Icc a b) :=
    fun u hu ↦ (hdiff u (hsab hu)).continuousAt.continuousWithinAt
  have hcomp_φ : Continuous (fun u ↦ φ (p u)) := hcont_φ.comp_continuous hp_cont hp_mem
  have hcomp_deriv : Continuous (fun u ↦ deriv φ (p u)) :=
    hcont_deriv.comp_continuous hp_cont hp_mem
  obtain ⟨uφ, _, huφ⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_φ.norm
  obtain ⟨ud, _, hud⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_deriv.norm
  set Mφ : ℝ := ‖φ uφ‖
  set Md : ℝ := ‖deriv φ ud‖
  set B : ℝ := max |a| |b|
  have hB : ∀ u ∈ Icc a b, |u| ≤ B := fun u hu ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hu.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hu.2]⟩
  have hproj_mem : ∀ᵐ t ∂μIoo, (isotoneProjIoo f : ℝ → ℝ) t ∈ Icc a b := by
    have h1 := isotoneProjIooFun_mem_of_ae_mem (convex_Icc a b) (Lp.memLp f) hf_mem
    have h2 : isotoneProjIooFun (f : ℝ → ℝ) =ᵐ[μIoo] (isotoneProjIoo f : ℝ → ℝ) := by
      simpa only [Lp.toLp_coeFn] using isotoneProjIooFun_ae_eq (Lp.memLp f)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h2] with t ht hteq
    rw [← hteq]
    exact h1 t ht
  have memLp_deriv_of_Icc : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h μIoo →
      (∀ᵐ t ∂μIoo, h t ∈ Icc a b) → MemLp (fun t ↦ deriv φ (h t)) 2 μIoo := by
    intro h hh_meas hh_mem
    have hasm : AEStronglyMeasurable (fun t ↦ deriv φ (h t)) μIoo :=
      (hcomp_deriv.comp_aestronglyMeasurable hh_meas).congr
        (hh_mem.mono fun t ht ↦ congrArg (deriv φ) (hp_eq (h t) ht))
    exact MemLp.of_bound hasm Md (hh_mem.mono fun t ht ↦ hud ht)
  have int_bregman_of_Icc : ∀ {h₁ h₂ : ℝ → ℝ}, AEStronglyMeasurable h₁ μIoo →
      AEStronglyMeasurable h₂ μIoo → (∀ᵐ t ∂μIoo, h₁ t ∈ Icc a b) →
      (∀ᵐ t ∂μIoo, h₂ t ∈ Icc a b) →
      IntegrableOn (fun t ↦ bregmanPointwiseLoss φ (h₁ t) (h₂ t)) (Ioo (0 : ℝ) 1) := by
    intro h₁ h₂ hh₁ hh₂ hh₁_mem hh₂_mem
    have hasm1 : AEStronglyMeasurable (fun t ↦ φ (h₁ t)) μIoo :=
      (hcomp_φ.comp_aestronglyMeasurable hh₁).congr
        (hh₁_mem.mono fun t ht ↦ congrArg φ (hp_eq (h₁ t) ht))
    have hasm2 : AEStronglyMeasurable (fun t ↦ φ (h₂ t)) μIoo :=
      (hcomp_φ.comp_aestronglyMeasurable hh₂).congr
        (hh₂_mem.mono fun t ht ↦ congrArg φ (hp_eq (h₂ t) ht))
    have hd2 : AEStronglyMeasurable (fun t ↦ deriv φ (h₂ t)) μIoo :=
      (hcomp_deriv.comp_aestronglyMeasurable hh₂).congr
        (hh₂_mem.mono fun t ht ↦ congrArg (deriv φ) (hp_eq (h₂ t) ht))
    have hasm_loss : AEStronglyMeasurable (fun t ↦ bregmanPointwiseLoss φ (h₁ t) (h₂ t)) μIoo := by
      simp only [bregmanPointwiseLoss_def]
      exact (hasm1.sub hasm2).sub (hd2.mul (hh₁.sub hh₂))
    refine (MemLp.of_bound (p := 1) hasm_loss (Mφ + Mφ + Md * (B + B)) ?_).integrable le_rfl
    filter_upwards [hh₁_mem, hh₂_mem] with t ht₁ ht₂
    rw [bregmanPointwiseLoss_def, Real.norm_eq_abs]
    have h_abs1 : |φ (h₁ t)| ≤ Mφ := huφ ht₁
    have h_abs2 : |φ (h₂ t)| ≤ Mφ := huφ ht₂
    have h_absd : |deriv φ (h₂ t)| ≤ Md := hud ht₂
    have h_diff : |h₁ t - h₂ t| ≤ B + B :=
      (abs_sub (h₁ t) (h₂ t)).trans (add_le_add (hB (h₁ t) ht₁) (hB (h₂ t) ht₂))
    calc |φ (h₁ t) - φ (h₂ t) - deriv φ (h₂ t) * (h₁ t - h₂ t)|
        ≤ |φ (h₁ t) - φ (h₂ t)| + |deriv φ (h₂ t) * (h₁ t - h₂ t)| := abs_sub _ _
      _ ≤ (|φ (h₁ t)| + |φ (h₂ t)|) + |deriv φ (h₂ t)| * |h₁ t - h₂ t| := by
          rw [abs_mul]
          exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ (Mφ + Mφ) + Md * (B + B) :=
          add_le_add (add_le_add h_abs1 h_abs2)
            (mul_le_mul h_absd h_diff (abs_nonneg _) ((abs_nonneg _).trans h_absd))
      _ = Mφ + Mφ + Md * (B + B) := rfl
  exact bregmanIsotonic_lossInvariance_eq_l2Proj hφ hdiff f
    (hf_mem.mono fun _ ht ↦ hsab ht) hg_cone (hg_mem.mono fun _ ht ↦ hsab ht)
    (memLp_deriv_of_Icc (Lp.aestronglyMeasurable (isotoneProjIoo f)) hproj_mem)
    (memLp_deriv_of_Icc (Lp.aestronglyMeasurable g) hg_mem)
    (int_bregman_of_Icc (Lp.aestronglyMeasurable f)
      (Lp.aestronglyMeasurable (isotoneProjIoo f)) hf_mem hproj_mem)
    (int_bregman_of_Icc (Lp.aestronglyMeasurable f)
      (Lp.aestronglyMeasurable g) hf_mem hg_mem)

/-- Finite-dimensional canonical-link Poisson GLM deviance invariance: for strictly positive
weights `w` and counts `z`, `isotoneLSE x w z` stays positive, its log-link natural parameter
lies in `isotoneCone x`, and it uniquely minimizes the weighted Poisson unit deviance over
`isotoneCone x`. -/
theorem poissonGLM_isotoneLSE_minimizes_deviance {ι X : Type*} [Fintype ι] [LE X]
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, 0 < z j)
    (hg_pos : ∀ j, 0 < g j) (hg : g ∈ isotoneCone x) :
    (∀ j, 0 < isotoneLSE x w z j) ∧
      (fun j ↦ Real.log (isotoneLSE x w z j)) ∈ isotoneCone x ∧
      ∑ j, w j * poissonCanonicalGLM.unitDeviance (z j) (Real.log (z j))
          (Real.log (isotoneLSE x w z j)) ≤
        ∑ j, w j * poissonCanonicalGLM.unitDeviance (z j) (Real.log (z j)) (Real.log (g j)) ∧
      (∑ j, w j * poissonCanonicalGLM.unitDeviance (z j) (Real.log (z j)) (Real.log (g j)) ≤
          ∑ j, w j * poissonCanonicalGLM.unitDeviance (z j) (Real.log (z j))
            (Real.log (isotoneLSE x w z j)) ↔ g = isotoneLSE x w z) := by
  have hμ_pos : ∀ j, 0 < isotoneLSE x w z j :=
    fun j ↦ isotoneLSE_mem_of_forall_mem (convex_Ioi (0 : ℝ)) hw hz j
  have hlog_cone : (fun j ↦ Real.log (isotoneLSE x w z j)) ∈ isotoneCone x :=
    (isotoneCone_monotoneLink_invariance Real.strictMonoOn_log x hμ_pos).mpr
      (isotoneLSE_mem_isotoneCone x w z)
  let φ : ℝ → ℝ := fun u ↦ u * Real.log u - u
  have h_lhs :
      ∑ j, w j * poissonCanonicalGLM.unitDeviance (z j) (Real.log (z j))
          (Real.log (isotoneLSE x w z j)) =
        2 * ∑ j, w j * bregmanPointwiseLoss φ (z j) (isotoneLSE x w z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss (hz j) (hμ_pos j)]
    ring
  have h_rhs :
      ∑ j, w j * poissonCanonicalGLM.unitDeviance (z j) (Real.log (z j)) (Real.log (g j)) =
        2 * ∑ j, w j * bregmanPointwiseLoss φ (z j) (g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss (hz j) (hg_pos j)]
    ring
  have h_le := bregmanPointwiseLoss_isotoneLSE_le strictConvexOn_negEntropy_Ioi.convexOn
    (fun _ hu ↦ differentiableAt_negEntropy hu) hw hz hg_pos hg
  refine ⟨hμ_pos, hlog_cone, ?_, ?_⟩
  · rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_left h_le (by norm_num)
  · constructor
    · intro hge
      rw [h_lhs, h_rhs] at hge
      have hge' : ∑ j, w j * bregmanPointwiseLoss φ (z j) (g j) ≤
          ∑ j, w j * bregmanPointwiseLoss φ (z j) (isotoneLSE x w z j) := by linarith
      exact eq_isotoneLSE_of_bregmanPointwiseLoss_le strictConvexOn_negEntropy_Ioi
        (fun _ hu ↦ differentiableAt_negEntropy hu) hw hz hg_pos hg hge'
    · rintro rfl
      exact le_rfl

/-- Finite-dimensional canonical-link logistic GLM deviance invariance: for strictly positive
weights `w` and responses `z j ∈ (0, 1)`, `isotoneLSE x w z` stays in `(0, 1)`, its logit
parameter lies in `isotoneCone x`, and it uniquely minimizes the weighted logistic unit deviance
over `isotoneCone x`. -/
theorem logisticGLM_isotoneLSE_minimizes_deviance {ι X : Type*} [Fintype ι] [LE X]
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j)
    (hz : ∀ j, z j ∈ Set.Ioo (0 : ℝ) 1) (hg_mem : ∀ j, g j ∈ Set.Ioo (0 : ℝ) 1)
    (hg : g ∈ isotoneCone x) :
    (∀ j, isotoneLSE x w z j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (fun j ↦ Real.log (isotoneLSE x w z j / (1 - isotoneLSE x w z j))) ∈ isotoneCone x ∧
      ∑ j, w j * logisticCanonicalGLM.unitDeviance (z j) (Real.log (z j / (1 - z j)))
          (Real.log (isotoneLSE x w z j / (1 - isotoneLSE x w z j))) ≤
        ∑ j, w j * logisticCanonicalGLM.unitDeviance (z j) (Real.log (z j / (1 - z j)))
          (Real.log (g j / (1 - g j))) ∧
      (∑ j, w j * logisticCanonicalGLM.unitDeviance (z j) (Real.log (z j / (1 - z j)))
            (Real.log (g j / (1 - g j))) ≤
          ∑ j, w j * logisticCanonicalGLM.unitDeviance (z j) (Real.log (z j / (1 - z j)))
            (Real.log (isotoneLSE x w z j / (1 - isotoneLSE x w z j))) ↔
        g = isotoneLSE x w z) := by
  have hμ_mem : ∀ j, isotoneLSE x w z j ∈ Set.Ioo (0 : ℝ) 1 :=
    fun j ↦ isotoneLSE_mem_of_forall_mem (convex_Ioo (0 : ℝ) 1) hw hz j
  have hlogit_mono : StrictMonoOn (fun u : ℝ ↦ Real.log (u / (1 - u))) (Set.Ioo (0 : ℝ) 1) := by
    intro a ha b hb hab
    have h1a : 0 < 1 - a := sub_pos.mpr ha.2
    have h1b : 0 < 1 - b := sub_pos.mpr hb.2
    refine Real.log_lt_log (div_pos ha.1 h1a) ?_
    rw [div_lt_div_iff₀ h1a h1b]
    nlinarith
  have hlogit_cone :
      (fun j ↦ Real.log (isotoneLSE x w z j / (1 - isotoneLSE x w z j))) ∈ isotoneCone x :=
    (isotoneCone_monotoneLink_invariance hlogit_mono x hμ_mem).mpr
      (isotoneLSE_mem_isotoneCone x w z)
  let φ : ℝ → ℝ := fun u ↦ u * Real.log u + (1 - u) * Real.log (1 - u)
  have h_lhs :
      ∑ j, w j * logisticCanonicalGLM.unitDeviance (z j) (Real.log (z j / (1 - z j)))
          (Real.log (isotoneLSE x w z j / (1 - isotoneLSE x w z j))) =
        2 * ∑ j, w j * bregmanPointwiseLoss φ (z j) (isotoneLSE x w z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [logisticCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss (hz j) (hμ_mem j)]
    ring
  have h_rhs :
      ∑ j, w j * logisticCanonicalGLM.unitDeviance (z j) (Real.log (z j / (1 - z j)))
          (Real.log (g j / (1 - g j))) =
        2 * ∑ j, w j * bregmanPointwiseLoss φ (z j) (g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [logisticCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss (hz j) (hg_mem j)]
    ring
  have h_le := bregmanPointwiseLoss_isotoneLSE_le strictConvexOn_binaryEntropy_Ioo.convexOn
    (fun _ hu ↦ (hasDerivAt_binaryEntropy hu).differentiableAt) hw hz hg_mem hg
  refine ⟨hμ_mem, hlogit_cone, ?_, ?_⟩
  · rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_left h_le (by norm_num)
  · constructor
    · intro hge
      rw [h_lhs, h_rhs] at hge
      have hge' : ∑ j, w j * bregmanPointwiseLoss φ (z j) (g j) ≤
          ∑ j, w j * bregmanPointwiseLoss φ (z j) (isotoneLSE x w z j) := by linarith
      exact eq_isotoneLSE_of_bregmanPointwiseLoss_le strictConvexOn_binaryEntropy_Ioo
        (fun _ hu ↦ (hasDerivAt_binaryEntropy hu).differentiableAt) hw hz hg_mem hg hge'
    · rintro rfl
      exact le_rfl

end ContinuousAndGLMBregmanOptimality

/-! ### 4. Witnesses & Sharpness Counterexamples -/

section WitnessesAndCounterexamples

/-- Joint discrete `Fin 2` and continuous `(0, 1)` two-step Poisson KL PAV witness:
pooling `(4, 1)` to `5 / 2` strictly beats the competing isotonic fit `(2, 3)` under both
discrete `bregmanPointwiseLoss` / `poissonCanonicalGLM.glmDeviance` and continuous `(0, 1)`
integrated Poisson KL Bregman divergence. -/
private theorem poissonKLBregman_twoPointPAV_witness :
    let φ : ℝ → ℝ := fun u ↦ u * Real.log u - u
    let z₂ : Fin 2 → ℝ := ![4, 1]
    let g₂ : Fin 2 → ℝ := ![2, 3]
    let l : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 4 else 1
    let g : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 2 else 3
    isotoneLSE (id : Fin 2 → Fin 2) (fun _ ↦ 1) z₂ = (fun _ ↦ 5 / 2) ∧
      ∑ j : Fin 2, bregmanPointwiseLoss φ (z₂ j) (isotoneLSE (id : Fin 2 →
        Fin 2) (fun _ ↦ 1) z₂ j) <
        ∑ j : Fin 2, bregmanPointwiseLoss φ (z₂ j) (g₂ j) ∧
      poissonCanonicalGLM.glmDeviance (1 : Matrix (Fin 2) (Fin 2) ℝ) z₂
          (fun j ↦ Real.log (z₂ j))
          (fun j ↦ Real.log (isotoneLSE (id : Fin 2 → Fin 2) (fun _ ↦ 1) z₂ j)) <
        poissonCanonicalGLM.glmDeviance (1 : Matrix (Fin 2) (Fin 2) ℝ) z₂
          (fun j ↦ Real.log (z₂ j)) (fun j ↦ Real.log (g₂ j)) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l u = 5 / 2) ∧
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) <
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t) := by
  let _ : IsFiniteMeasure μIoo := isFiniteMeasure_μIoo
  let φ : ℝ → ℝ := fun u ↦ u * Real.log u - u
  let z₂ : Fin 2 → ℝ := ![4, 1]
  let g₂ : Fin 2 → ℝ := ![2, 3]
  let w₂ : Fin 2 → ℝ := fun _ ↦ 1
  let l : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 4 else 1
  let g : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 2 else 3
  have hw₂ : ∀ j, 0 < w₂ j := fun _ ↦ zero_lt_one
  have hz₂ : ∀ j, 0 < z₂ j := fun j ↦ by fin_cases j <;> norm_num [z₂]
  have hg₂_pos : ∀ j, 0 < g₂ j := fun j ↦ by fin_cases j <;> norm_num [g₂]
  have hg₂_cone : g₂ ∈ isotoneCone (id : Fin 2 → Fin 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [g₂]
  have hlse : isotoneLSE (id : Fin 2 → Fin 2) w₂ z₂ = fun _ ↦ (5 / 2 : ℝ) := by
    have hpool := isotoneLSE_fin_two_of_ge (x := (id : Fin 2 → Fin 2))
      (by decide : (0 : Fin 2) ≤ 1) hw₂ (by norm_num [z₂] : z₂ 1 ≤ z₂ 0)
    rw [hpool]
    ext _
    dsimp only [w₂, z₂]
    norm_num
  have hne₂ : g₂ ≠ isotoneLSE (id : Fin 2 → Fin 2) w₂ z₂ := by
    intro heq
    have h0 := congrFun heq 0
    rw [hlse] at h0
    norm_num [g₂] at h0
  have hlt_disc :
      ∑ j : Fin 2, bregmanPointwiseLoss φ (z₂ j) (isotoneLSE (id : Fin 2 → Fin 2) w₂ z₂ j) <
        ∑ j : Fin 2, bregmanPointwiseLoss φ (z₂ j) (g₂ j) := by
    simpa [w₂] using bregmanPointwiseLoss_isotoneLSE_lt_of_ne strictConvexOn_negEntropy_Ioi
      (fun _ hu ↦ differentiableAt_negEntropy hu) hw₂ hz₂ hg₂_pos hg₂_cone hne₂
  have hlt_dev :
      poissonCanonicalGLM.glmDeviance (1 : Matrix (Fin 2) (Fin 2) ℝ) z₂
          (fun j ↦ Real.log (z₂ j)) (fun j ↦ Real.log (isotoneLSE (id : Fin 2 → Fin 2) w₂ z₂ j)) <
        poissonCanonicalGLM.glmDeviance (1 : Matrix (Fin 2) (Fin 2) ℝ) z₂
          (fun j ↦ Real.log (z₂ j)) (fun j ↦ Real.log (g₂ j)) := by
    rw [CanonicalGLM.glmDeviance_def, CanonicalGLM.glmDeviance_def]
    have h_lhs :
        ∑ j : Fin 2, poissonCanonicalGLM.unitDeviance (z₂ j) (Real.log (z₂ j))
            ((1 *ᵥ fun k ↦ Real.log (isotoneLSE (id : Fin 2 → Fin 2) w₂ z₂ k)) j) =
          2 * ∑ j : Fin 2, bregmanPointwiseLoss φ (z₂ j) (isotoneLSE (id : Fin 2 →
            Fin 2) w₂ z₂ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.one_mulVec]
      exact poissonCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss (hz₂ j)
        (isotoneLSE_mem_of_forall_mem (convex_Ioi (0 : ℝ)) hw₂ hz₂ j)
    have h_rhs :
        ∑ j : Fin 2, poissonCanonicalGLM.unitDeviance (z₂ j) (Real.log (z₂ j))
            ((1 *ᵥ fun k ↦ Real.log (g₂ k)) j) =
          2 * ∑ j : Fin 2, bregmanPointwiseLoss φ (z₂ j) (g₂ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.one_mulVec]
      exact poissonCanonicalGLM_unitDeviance_eq_two_bregmanPointwiseLoss (hz₂ j) (hg₂_pos j)
    rw [h_lhs, h_rhs]
    linarith
  have hl_meas : Measurable l :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hl_lp : MemLp l 2 μIoo :=
    MemLp.of_bound hl_meas.aestronglyMeasurable 4 (Eventually.of_forall fun t ↦ by
      dsimp only [l]
      split_ifs <;> norm_num)
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hg_lp : MemLp g 2 μIoo :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 3 (Eventually.of_forall fun t ↦ by
      dsimp only [g]
      split_ifs <;> norm_num)
  have hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1) := by
    intro x _ y _ hxy
    dsimp only [g]
    split_ifs <;> linarith
  let cLp : Lp ℝ 2 μIoo := (memLp_const (5 / 2 : ℝ)).toLp (fun _ ↦ 5 / 2)
  have hc_proj : cLp = isotoneProjIoo (hl_lp.toLp l) := by
    rw [isotoneProjIoo_iff_inner_le_zero]
    refine ⟨mem_isotoneConeIoo_iff.mpr ⟨fun _ ↦ 5 / 2, monotoneOn_const,
      (memLp_const (5 / 2 : ℝ)).coeFn_toLp⟩, fun w hw ↦ ?_⟩
    set w' := isoLeftContRep w
    have hw_ae : (w : ℝ → ℝ) =ᵐ[μIoo] w' := ae_eq_isoLeftContRep hw
    have hw_mono : MonotoneOn w' (Ioo (0 : ℝ) 1) := monotoneOn_isoLeftContRep hw
    have hw_lp' : MemLp w' 2 μIoo := (Lp.memLp w).ae_eq hw_ae
    have hint_all : IntegrableOn (fun t ↦ (l t - 5 / 2) * (w' t - 5 / 2))
        (Ioo (0 : ℝ) 1) volume :=
      integrableOn_Ioo_mul_of_memLp (hl_lp.sub (memLp_const (5 / 2 : ℝ)))
        (hw_lp'.sub (memLp_const (5 / 2 : ℝ)))
    have h_ae_eq :
        (fun t ↦ (hl_lp.toLp l t - cLp t) * (w t - cLp t)) =ᵐ[μIoo]
          fun t ↦ (l t - 5 / 2) * (w' t - 5 / 2) := by
      filter_upwards [hl_lp.coeFn_toLp, (memLp_const (5 / 2 : ℝ)).coeFn_toLp, hw_ae] with
        t h1 h2 h3
      rw [h1, h2, h3]
    rw [integral_congr_ae h_ae_eq]
    have hsub1 : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by norm_num)
    have hsub2 : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num)
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2 : ℝ) 1) :=
      disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
    have hae_union : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) 1 := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null (fun t ht ↦ by
          rcases ht.1 with h | h
          · exact False.elim (ht.2 (hsub1 h))
          · exact False.elim (ht.2 (hsub2 h))) measure_empty
      · refine measure_mono_null (fun t ⟨ht1, ht2⟩ ↦ ?_)
          ((to_countable ({1 / 2} : Set ℝ)).measure_zero volume)
        simp only [mem_singleton_iff]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ht2 (Or.inl ⟨ht1.1, hlt⟩)
        · exact ht2 (Or.inr ⟨hgt, ht1.2⟩)
    rw [← setIntegral_congr_set hae_union,
      setIntegral_union hdisj measurableSet_Ioo (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)]
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hleft : ∫ t in Ioo (0 : ℝ) (1 / 2), (l t - 5 / 2) * (w' t - 5 / 2) ≤
        ∫ _ in Ioo (0 : ℝ) (1 / 2), (3 / 2 : ℝ) * (w' (1 / 2) - 5 / 2) := by
      refine setIntegral_mono_on (hint_all.mono_set hsub1)
        (integrableOn_const (by rw [Real.volume_Ioo]; simp)) measurableSet_Ioo fun t ht ↦ ?_
      have hlt_half : t < 1 / 2 := ht.2
      have hlt_val : l t = 4 := by
        dsimp only [l]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hlt_half h
      have hw_le : w' t ≤ w' (1 / 2) := hw_mono (hsub1 ht) hhalf hlt_half.le
      rw [hlt_val]
      nlinarith
    have hright : ∫ t in Ioo (1 / 2 : ℝ) 1, (l t - 5 / 2) * (w' t - 5 / 2) ≤
        ∫ _ in Ioo (1 / 2 : ℝ) 1, -(3 / 2 : ℝ) * (w' (1 / 2) - 5 / 2) := by
      refine setIntegral_mono_on (hint_all.mono_set hsub2)
        (integrableOn_const (by rw [Real.volume_Ioo]; simp)) measurableSet_Ioo fun t ht ↦ ?_
      have hgt_half : 1 / 2 < t := ht.1
      have hlt_val : l t = 1 := by
        dsimp only [l]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt_half.le)
      have hw_ge : w' (1 / 2) ≤ w' t := hw_mono hhalf (hsub2 ht) hgt_half.le
      rw [hlt_val]
      nlinarith
    have hc1 : ∫ _ in Ioo (0 : ℝ) (1 / 2), (3 / 2 : ℝ) * (w' (1 / 2) - 5 / 2) =
        (1 / 2 : ℝ) * ((3 / 2 : ℝ) * (w' (1 / 2) - 5 / 2)) := by
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      norm_num
    have hc2 : ∫ _ in Ioo (1 / 2 : ℝ) 1, -(3 / 2 : ℝ) * (w' (1 / 2) - 5 / 2) =
        (1 / 2 : ℝ) * (-(3 / 2 : ℝ) * (w' (1 / 2) - 5 / 2)) := by
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      norm_num
    linarith
  have hj_val : ∀ u ∈ Ioo (0 : ℝ) 1, isotoneProjIooFun l u = 5 / 2 := by
    intro u hu
    rw [isotoneProjIooFun_def, dite_eq_left hl_lp, ← hc_proj,
      isoLeftContRep_eq_sSup_of_monotoneOn monotoneOn_const (memLp_const (5 / 2 : ℝ)).coeFn_toLp hu]
    have hne : (Ioo (0 : ℝ) u).Nonempty := ⟨u / 2, by linarith [hu.1], by linarith [hu.1]⟩
    have himg : ((fun _ : ℝ ↦ (5 / 2 : ℝ)) '' Ioo 0 u) = {5 / 2} := by
      ext x
      simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨hne.some, hne.some_mem, hx.symm⟩⟩
    rw [himg, csSup_singleton]
  have hlt_cont :
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) <
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t) := by
    let fLp : Lp ℝ 2 μIoo := hl_lp.toLp l
    let gLp : Lp ℝ 2 μIoo := hg_lp.toLp g
    have hg_cone_lp : gLp ∈ isotoneConeIoo :=
      mem_isotoneConeIoo_iff.mpr ⟨g, hg_mono, hg_lp.coeFn_toLp⟩
    have hf_mem : ∀ᵐ t ∂μIoo, (fLp : ℝ → ℝ) t ∈ Icc (1 : ℝ) 4 := by
      filter_upwards [hl_lp.coeFn_toLp] with t ht
      rw [ht]
      dsimp only [l]
      split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hg_mem_lp : ∀ᵐ t ∂μIoo, (gLp : ℝ → ℝ) t ∈ Icc (1 : ℝ) 4 := by
      filter_upwards [hg_lp.coeFn_toLp] with t ht
      rw [ht]
      dsimp only [g]
      split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hcont_deriv : ContinuousOn (deriv φ) (Icc (1 : ℝ) 4) := by
      have hderiv_eq : ∀ u ∈ Icc (1 : ℝ) 4, deriv φ u = Real.log u := fun u hu ↦
        (hasDerivAt_negEntropy (by linarith [hu.1])).deriv
      exact (Real.continuousOn_log.mono fun u hu ↦
        (by linarith [hu.1] : (0 : ℝ) < u).ne').congr hderiv_eq
    have hiff := bregmanIsotonic_lossInvariance_eq_l2Proj_essBounded
      strictConvexOn_negEntropy_Ioi (fun _ hu ↦ differentiableAt_negEntropy hu)
      (by norm_num : (1 : ℝ) ≤ 4) (fun _ hu ↦ Set.mem_Ioi.mpr (by linarith [hu.1])) hcont_deriv
      fLp hf_mem hg_cone_lp hg_mem_lp
    have hne_lp : gLp ≠ isotoneProjIoo fLp := by
      intro heq
      have hae : (gLp : ℝ → ℝ) =ᵐ[μIoo] (isotoneProjIoo fLp : ℝ → ℝ) :=
        Lp.ext_iff.mp heq
      have hproj_ae : isotoneProjIooFun l =ᵐ[μIoo] (isotoneProjIoo fLp : ℝ → ℝ) :=
        isotoneProjIooFun_ae_eq hl_lp
      have hae_diff : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))),
          g t = isotoneProjIooFun l t :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by norm_num))
          ((hg_lp.coeFn_toLp.symm.trans hae).trans hproj_ae.symm)
      have hfalse : ∀ᵐ _ ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))), False := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_diff] with t ht hgt
        have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
        rw [hj_val t ht1] at hgt
        simp only [g, ht.2, ↓reduceIte] at hgt
        norm_num at hgt
      have h_meas_zero : volume.restrict (Ioo (0 : ℝ) (1 / 2)) = 0 :=
        ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hfalse)
      have hvol : volume (Ioo (0 : ℝ) (1 / 2)) = 0 := by
        have h0 := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h_meas_zero
        simp [Measure.restrict_apply MeasurableSet.univ] at h0
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2 - 0)).ne'
        (by rwa [Real.volume_Ioo] at hvol)
    have hnotle := (not_congr hiff).mpr hne_lp
    have hlt_lp :
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (fLp t) ((isotoneProjIoo fLp : ℝ → ℝ) t) <
          ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (fLp t) (gLp t) :=
      lt_of_not_ge hnotle
    have h_ae1 :
        (fun t ↦ bregmanPointwiseLoss φ (fLp t) ((isotoneProjIoo fLp : ℝ → ℝ) t)) =ᵐ[μIoo]
          fun t ↦ bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) := by
      filter_upwards [hl_lp.coeFn_toLp, isotoneProjIooFun_ae_eq hl_lp] with t h1 h2
      rw [h1, h2]
    have h_ae2 :
        (fun t ↦ bregmanPointwiseLoss φ (fLp t) (gLp t)) =ᵐ[μIoo]
          fun t ↦ bregmanPointwiseLoss φ (l t) (g t) := by
      filter_upwards [hl_lp.coeFn_toLp, hg_lp.coeFn_toLp] with t h1 h2
      rw [h1, h2]
    rwa [integral_congr_ae h_ae1, integral_congr_ae h_ae2] at hlt_lp
  exact ⟨hlse, hlt_disc, hlt_dev, hj_val, hlt_cont⟩

/-- Sharpness counterexample for non-convexity in the continuous $L^2((0, 1))$ Bregman
problem: for $\phi(u) = -u^2$, $l(t) = t$, and $g(t) = 2t$, `isotoneProjIooFun l` fails to
minimize the integrated Bregman loss over `g`. -/
theorem bregmanIsotonic_nonconvex_counterexample_Ioo :
    let φ : ℝ → ℝ := fun u ↦ -(u ^ 2)
    let l : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ 2 * t
    MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      MonotoneOn g (Ioo (0 : ℝ) 1) ∧
      (∀ u : ℝ, DifferentiableAt ℝ φ u) ∧
      ¬ (∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) ≤
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t)) := by
  let _ : IsFiniteMeasure μIoo := isFiniteMeasure_μIoo
  let φ : ℝ → ℝ := fun u ↦ -(u ^ 2)
  let l : ℝ → ℝ := fun t ↦ t
  let g : ℝ → ℝ := fun t ↦ 2 * t
  have hl_lp : MemLp l 2 μIoo := MemLp.of_bound
    measurable_id.aestronglyMeasurable 1 ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.le)
  have hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1) := fun _ _ _ _ hxy ↦ by dsimp only [g]; linarith
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ φ u :=
    fun u ↦ ((hasDerivAt_pow 2 u).neg).differentiableAt
  have h_neg_sq : ∀ y μ : ℝ, bregmanPointwiseLoss φ y μ = -(y - μ) ^ 2 := fun y μ ↦ by
    have hderiv : deriv φ μ = -(2 * μ) := by
      simp [φ]
    rw [bregmanPointwiseLoss_def, hderiv]
    dsimp only [φ]
    ring
  have hl_mono : MonotoneOn l (Ioo (0 : ℝ) 1) := fun _ _ _ _ hxy ↦ hxy
  have hj_ae : isotoneProjIooFun l =ᵐ[μIoo] l :=
    isotoneProjIooFun_ae_eq_self_of_monotoneOn hl_lp hl_mono
  have h_lhs : ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) = 0 := by
    have hae : (fun t ↦ bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t)) =ᵐ[μIoo]
        fun _ ↦ 0 :=
      hj_ae.mono fun t ht ↦ by dsimp only; rw [ht, bregmanPointwiseLoss_self]
    rw [integral_congr_ae hae, integral_zero]
  have h_rhs_eq :
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t) =
        -(∫ t in Ioo (0 : ℝ) 1, t ^ 2) := by
    have hae : (fun t ↦ bregmanPointwiseLoss φ (l t) (g t)) =ᵐ[μIoo] fun t ↦ -(t ^ 2) :=
      Eventually.of_forall fun t ↦ by dsimp only; rw [h_neg_sq]; dsimp only [l, g]; ring
    rw [integral_congr_ae hae, integral_neg]
  have h_sq_int : Integrable (fun t : ℝ ↦ t ^ 2) μIoo :=
    (MemLp.of_bound (measurable_id.pow_const 2).aestronglyMeasurable 1
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        dsimp only [id_eq]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
        nlinarith [ht.1, ht.2])).integrable le_rfl
  have h_sq_pos : 0 < ∫ t in Ioo (0 : ℝ) 1, t ^ 2 := by
    have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ 2 :=
      integral_nonneg_of_ae (Eventually.of_forall fun t ↦ sq_nonneg t)
    refine lt_of_le_of_ne hnn ?_
    intro hzero
    have hpos_ae : ∀ᵐ t ∂μIoo, 0 < t ^ 2 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ sq_pos_of_pos ht.1
    exact μIoo_ne_zero
      (TauCeti.MeasureTheory.measure_eq_zero_of_integral_eq_zero_of_ae_pos
        hpos_ae h_sq_int hzero.symm)
  refine ⟨hl_lp, hg_mono, hdiff, ?_⟩
  rw [h_lhs, h_rhs_eq]
  linarith

/-- Sharpness counterexample for non-strict convexity in the continuous $L^2((0, 1))$ Bregman
problem: for the linear generator $\phi(u) = u$, $l(t) = t$, and $g(t) = 2t$, `g` achieves
the exact same zero Bregman loss as `isotoneProjIooFun l` without coinciding with it. -/
theorem bregmanIsotonic_nonStrict_counterexample_Ioo :
    let φ : ℝ → ℝ := fun u ↦ u
    let l : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ 2 * t
    ConvexOn ℝ Set.univ φ ∧
      (∀ u : ℝ, DifferentiableAt ℝ φ u) ∧
      MemLp l 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      MonotoneOn g (Ioo (0 : ℝ) 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (g t) ≤
        ∫ t in Ioo (0 : ℝ) 1, bregmanPointwiseLoss φ (l t) (isotoneProjIooFun l t) ∧
      ¬ (g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] isotoneProjIooFun l) := by
  let _ : IsFiniteMeasure μIoo := isFiniteMeasure_μIoo
  let l : ℝ → ℝ := fun t ↦ t
  let g : ℝ → ℝ := fun t ↦ 2 * t
  have hl_lp : MemLp l 2 μIoo := MemLp.of_bound
    measurable_id.aestronglyMeasurable 1 ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.le)
  have hg_lp : MemLp g 2 μIoo := MemLp.of_bound
    (measurable_const.mul measurable_id).aestronglyMeasurable 2
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 * t)]
      linarith [ht.2])
  have hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1) := fun _ _ _ _ hxy ↦ by dsimp only [g]; linarith
  have h_id_loss : ∀ y μ : ℝ, bregmanPointwiseLoss (fun u : ℝ ↦ u) y μ = 0 := fun y μ ↦ by
    rw [bregmanPointwiseLoss_def, show deriv (fun u : ℝ ↦ u) μ = 1 from deriv_id μ]
    ring
  have hne : ¬ (g =ᵐ[μIoo] isotoneProjIooFun l) := by
    intro hae
    have hj_ae : isotoneProjIooFun l =ᵐ[μIoo] l :=
      isotoneProjIooFun_ae_eq_self_of_monotoneOn hl_lp (fun _ _ _ _ hxy ↦ hxy)
    have h_ae_zero : ∀ᵐ t ∂μIoo, t = 0 := by
      filter_upwards [hae.trans hj_ae] with t ht
      dsimp only [g, l] at ht
      linarith
    have h_ae_false : ∀ᵐ _ ∂μIoo, False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae_zero] with t ht1 ht0
      linarith [ht1.1]
    exact μIoo_ne_zero (ae_eq_bot.mp (eventually_false_iff_eq_bot.mp h_ae_false))
  refine ⟨convexOn_id convex_univ, fun _ ↦ differentiableAt_id, hl_lp, hg_lp, hg_mono, ?_, hne⟩
  dsimp only
  simp only [h_id_loss, integral_zero, le_refl]

end WitnessesAndCounterexamples

end PaperLib.Statistics.GeneralizedLinear
