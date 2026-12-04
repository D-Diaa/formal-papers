/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RadialBallDirichlet
public import PaperLib.Probability.Distributions.MonotonePushforward
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Complex Gaussian Sequence Measures and Random Radial Sobolev Measures

This module constructs countable product measures of standard circularly symmetric complex Gaussian
variables $\mathcal{CN}(0, 1)$, low-frequency coordinate filtrations $\mathcal{B}_{\le N}$ and their
independence from high-frequency coordinates $\{n > N\}$, sub-exponential scale-tail event bounds,
and the induced Gaussian Borel probability measures on radial Dirichlet Sobolev spaces
$H^s_{\mathrm{rad}}(B_{a_+})$ for $s < \alpha - 1 / 2$:

1. **Product complex Gaussian sequence measure**: `ProbabilityTheory.stdComplexGaussianSeqMeasure`
   and coordinate projections `ProbabilityTheory.complexGaussianCoord`, with mutual independence,
   $\mathrm{Exp}(1)$ squared-modulus marginals, and unit second moments.
2. **Low-frequency filtration and block independence**: `ProbabilityTheory.lowFreqMeasurableSpace`
   ($\mathcal{B}_{\le N}$), filtration monotonicity, independence of low-frequency and
   high-frequency blocks, and sub-exponential event-tail calculus
   (`ProbabilityTheory.SubexpEventBound`, `ProbabilityTheory.HoldsScaleCertainly`).
3. **Random radial Sobolev regularity and Gaussian laws**: power-weighted random Fourier
   coefficients `ProbabilityTheory.weightedComplexGaussianCoeff`, almost-sure $\ell^2$ Sobolev
   membership for all $s < \alpha - 1 / 2$, almost-everywhere Borel measurability of
   `ProbabilityTheory.radialGaussianRandomElem`, and `IsProbabilityMeasure` for the induced Borel
   law `ProbabilityTheory.radialGaussianSobolevMeasure`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.stdComplexGaussianSeqMeasure`, `ProbabilityTheory.complexGaussianCoord`,
  `ProbabilityTheory.iIndepFun_complexGaussianCoord`,
  `ProbabilityTheory.hasLaw_complexGaussianCoord`,
  `ProbabilityTheory.map_norm_sq_complexGaussianCoord`,
  `ProbabilityTheory.integral_norm_sq_complexGaussianCoord`,
  `ProbabilityTheory.lintegral_ofReal_norm_sq_complexGaussianCoord`
* `ProbabilityTheory.lowFreqMeasurableSpace`, `ProbabilityTheory.lowFreqMeasurableSpace_le`,
  `ProbabilityTheory.lowFreqMeasurableSpace_mono`, `ProbabilityTheory.indepFun_lowFreq_highFreq`,
  `ProbabilityTheory.SubexpEventBound`, `ProbabilityTheory.HoldsScaleCertainly`,
  `ProbabilityTheory.subexpEventBound_mono`, `ProbabilityTheory.subexpEventBound_inter`
* `ProbabilityTheory.weightedComplexGaussianCoeff`, `ProbabilityTheory.radialGaussianRandomElem`,
  `ProbabilityTheory.radialGaussianSobolevMeasure`,
  `ProbabilityTheory.ae_memℓp_weightedComplexGaussianCoeff`,
  `ProbabilityTheory.aemeasurable_radialGaussianRandomElem`,
  `ProbabilityTheory.isProbabilityMeasure_radialGaussianSobolevMeasure`
-/

public section

noncomputable section

namespace ProbabilityTheory

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal

/-! ### 1. Product Complex Gaussian Sequence Measure and Coordinate Filtrations -/

section SequenceMeasure

/-- Countable/arbitrary product measure $\bigotimes_{i \in \iota} \mathcal{CN}(0, 1)$ of standard
circularly symmetric complex Gaussian variables on $\iota \to \mathbb{C}$. -/
@[expose] def stdComplexGaussianSeqMeasure (ι : Type*) : Measure (ι → ℂ) :=
  Measure.infinitePi fun _ : ι ↦ stdComplexGaussianMeasure

/-- Unfolding formula for `ProbabilityTheory.stdComplexGaussianSeqMeasure`. -/
theorem stdComplexGaussianSeqMeasure_def (ι : Type*) :
    stdComplexGaussianSeqMeasure ι = Measure.infinitePi fun _ : ι ↦ stdComplexGaussianMeasure :=
  rfl

instance instIsProbabilityMeasureStdComplexGaussianSeq (ι : Type*) :
    IsProbabilityMeasure (stdComplexGaussianSeqMeasure ι) := by
  rw [stdComplexGaussianSeqMeasure_def]; infer_instance

/-- The $i$-th coordinate projection $g_i(\omega) = \omega(i)$ on $\iota \to \mathbb{C}$. -/
@[expose] def complexGaussianCoord {ι : Type*} (i : ι) (ω : ι → ℂ) : ℂ :=
  ω i

/-- Mutual independence of the coordinate variables `complexGaussianCoord` under
`stdComplexGaussianSeqMeasure`. -/
theorem iIndepFun_complexGaussianCoord (ι : Type*) :
    iIndepFun (complexGaussianCoord (ι := ι)) (stdComplexGaussianSeqMeasure ι) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Marginal law of each coordinate `complexGaussianCoord i` is `stdComplexGaussianMeasure`. -/
@[simp, grind =]
theorem map_complexGaussianCoord {ι : Type*} (i : ι) :
    (stdComplexGaussianSeqMeasure ι).map (complexGaussianCoord i) = stdComplexGaussianMeasure :=
  Measure.infinitePi_map_eval _ i

/-- `HasLaw` form of `map_complexGaussianCoord`. -/
theorem hasLaw_complexGaussianCoord {ι : Type*} (i : ι) :
    HasLaw (complexGaussianCoord i) stdComplexGaussianMeasure (stdComplexGaussianSeqMeasure ι) :=
  ⟨(measurable_pi_apply i).aemeasurable, map_complexGaussianCoord i⟩

/-- Squared modulus `‖complexGaussianCoord i ω‖ ^ 2` has standard exponential law `expMeasure 1`.
-/
@[simp]
theorem map_norm_sq_complexGaussianCoord {ι : Type*} (i : ι) :
    (stdComplexGaussianSeqMeasure ι).map (fun ω : ι → ℂ ↦ ‖complexGaussianCoord i ω‖ ^ 2) =
      expMeasure 1 := by
  have hmeas : Measurable (complexGaussianCoord (ι := ι) i) := measurable_pi_apply i
  have hcomp : (fun ω : ι → ℂ ↦ ‖complexGaussianCoord i ω‖ ^ 2) =
      (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ complexGaussianCoord i := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hmeas, map_complexGaussianCoord,
    map_norm_sq_stdComplexGaussianMeasure]

/-- Expected squared modulus of each coordinate `complexGaussianCoord i` equals $1$. -/
@[simp]
theorem integral_norm_sq_complexGaussianCoord {ι : Type*} (i : ι) :
    ∫ ω : ι → ℂ, ‖complexGaussianCoord i ω‖ ^ 2 ∂stdComplexGaussianSeqMeasure ι = 1 := by
  have hmeas : AEMeasurable (complexGaussianCoord (ι := ι) i) (stdComplexGaussianSeqMeasure ι) :=
    (measurable_pi_apply i).aemeasurable
  have h := integral_map hmeas
    (by fun_prop : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2)
      ((stdComplexGaussianSeqMeasure ι).map (complexGaussianCoord i)))
  rw [map_complexGaussianCoord] at h
  exact h.symm.trans integral_norm_sq_stdComplexGaussianMeasure

private theorem integrable_norm_sq_stdComplexGaussian :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussianMeasure := by
  by_contra hni
  have h0 := integral_undef hni
  rw [integral_norm_sq_stdComplexGaussianMeasure] at h0
  exact one_ne_zero h0

/-- Extended Lebesgue integral of `ENNReal.ofReal (‖complexGaussianCoord i ω‖ ^ 2)` equals $1$. -/
theorem lintegral_ofReal_norm_sq_complexGaussianCoord {ι : Type*} (i : ι) :
    ∫⁻ ω : ι → ℂ, ENNReal.ofReal (‖complexGaussianCoord i ω‖ ^ 2)
      ∂stdComplexGaussianSeqMeasure ι = 1 := by
  have hm : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) :=
    (continuous_norm.pow 2).measurable.ennreal_ofReal
  have hcoord : Measurable (complexGaussianCoord (ι := ι) i) := measurable_pi_apply i
  have hmap := lintegral_map hm hcoord (μ := stdComplexGaussianSeqMeasure ι)
  rw [map_complexGaussianCoord] at hmap
  rw [← hmap, ← ofReal_integral_eq_lintegral_ofReal integrable_norm_sq_stdComplexGaussian
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    integral_norm_sq_stdComplexGaussianMeasure, ENNReal.ofReal_one]

/-- Low-frequency $\sigma$-algebra $\mathcal{B}_{\le N}$ on $\mathbb{N} \to \mathbb{C}$ generated by
coordinates $\{0, \dots, N\}$. -/
@[expose, instance_reducible] def lowFreqMeasurableSpace (N : ℕ) : MeasurableSpace (ℕ → ℂ) :=
  MeasurableSpace.comap (Set.Iic N).domRestrict inferInstance

/-- Sub-$\sigma$-algebra bound $\mathcal{B}_{\le N} \le \mathcal{B}(\mathbb{N} \to \mathbb{C})$. -/
theorem lowFreqMeasurableSpace_le (N : ℕ) :
    lowFreqMeasurableSpace N ≤ (inferInstance : MeasurableSpace (ℕ → ℂ)) :=
  (Set.measurable_restrict (Set.Iic N)).comap_le

/-- Filtration monotonicity: $M \le N \implies \mathcal{B}_{\le M} \le \mathcal{B}_{\le N}$. -/
theorem lowFreqMeasurableSpace_mono {M N : ℕ} (hMN : M ≤ N) :
    lowFreqMeasurableSpace M ≤ lowFreqMeasurableSpace N := by
  let proj : (Set.Iic N → ℂ) → (Set.Iic M → ℂ) :=
    fun f j ↦ f ⟨j.1, j.2.trans hMN⟩
  have hproj : Measurable proj :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hcomp : ((Set.Iic M).domRestrict : (ℕ → ℂ) → (Set.Iic M → ℂ)) =
      proj ∘ (Set.Iic N).domRestrict := rfl
  rw [lowFreqMeasurableSpace, lowFreqMeasurableSpace, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- Independence of the low-frequency coordinate block $\{n \le N\}$ and the high-frequency
coordinate block $\{n > N\}$ under `stdComplexGaussianSeqMeasure ℕ`. -/
theorem indepFun_lowFreq_highFreq (N : ℕ) :
    IndepFun (Set.Iic N).domRestrict (Set.Ioi N).domRestrict (stdComplexGaussianSeqMeasure ℕ) :=
  TauCeti.Probability.indepFun_domRestrict_infinitePi _ (Set.Iic_disjoint_Ioi le_rfl)

/-- Quantitative sub-exponential complement-measure bound
$\mathbb{P}(E^c) \le \mathrm{ofReal}(C e^{-c R^\theta})$. -/
@[expose] def SubexpEventBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C c θ R : ℝ) (E : Set Ω) : Prop :=
  P Eᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * R ^ θ))

/-- Scale-uniform sub-exponential certainty predicate: there exist $C, c > 0$ such that
$\mathbb{P}(E_R^c) \le \mathrm{ofReal}(C e^{-c R^\theta})$ for all $R \ge 1$. -/
@[expose] def HoldsScaleCertainly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ : ℝ)
    (E : ℝ → Set Ω) : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ R : ℝ, 1 ≤ R → SubexpEventBound P C c θ R (E R)

/-- Upward closure of `SubexpEventBound` under event inclusion $E_1 \subseteq E_2$. -/
theorem subexpEventBound_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C c θ R : ℝ} {E₁ E₂ : Set Ω} (hsub : E₁ ⊆ E₂)
    (h₁ : SubexpEventBound P C c θ R E₁) :
    SubexpEventBound P C c θ R E₂ :=
  (measure_mono (Set.compl_subset_compl.2 hsub)).trans h₁

/-- Finite-intersection union bound for `SubexpEventBound`. -/
theorem subexpEventBound_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C₁ C₂ c θ R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {E₁ E₂ : Set Ω}
    (h₁ : SubexpEventBound P C₁ c θ R E₁) (h₂ : SubexpEventBound P C₂ c θ R E₂) :
    SubexpEventBound P (C₁ + C₂) c θ R (E₁ ∩ E₂) := by
  rw [SubexpEventBound, Set.compl_inter]
  refine (measure_union_le E₁ᶜ E₂ᶜ).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (Real.exp_nonneg _))
      (mul_nonneg hC₂ (Real.exp_nonneg _)), add_mul]

end SequenceMeasure

/-! ### 2. Almost-Sure Radial Sobolev Regularity and Induced Gaussian Measures -/

section RadialSobolevGaussian

/-- Power-weighted complex Gaussian Fourier coefficient
$c_\alpha(\omega)_k = (k + 1)^{-\alpha}\,\omega(k + 1)$ corresponding to mode $n = k + 1 \ge 1$. -/
@[expose] def weightedComplexGaussianCoeff (α : ℝ) (ω : ℕ → ℂ) (k : ℕ) : ℂ :=
  (((k + 1 : ℕ) : ℝ) ^ (-α) : ℝ) • ω (k + 1)

/-- Quotient representation $c_\alpha(\omega)_k = \omega(k + 1) / ((k + 1)^\alpha)$. -/
theorem weightedComplexGaussianCoeff_eq_div (α : ℝ) (ω : ℕ → ℂ) (k : ℕ) :
    weightedComplexGaussianCoeff α ω k = ω (k + 1) / ((((k + 1 : ℕ) : ℝ) ^ α : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [weightedComplexGaussianCoeff, Real.rpow_neg hpos.le, Complex.real_smul, Complex.ofReal_inv,
    div_eq_inv_mul]

/-- Random element in `RadialBallSobolev a s` associated with `weightedComplexGaussianCoeff α ω`.
-/
@[expose] def radialGaussianRandomElem (a α s : ℝ) (ω : ℕ → ℂ) : RadialBallSobolev a s := by
  classical
  exact if h : Memℓp (fun k : ℕ ↦ (radialBallFreqWeight a s (k + 1) : ℝ) •
      weightedComplexGaussianCoeff α ω k) 2
    then ⟨weightedComplexGaussianCoeff α ω, h⟩
    else 0

/-- Induced Borel measure $\mu_{a,\alpha,s}$ on `RadialBallSobolev a s`. -/
@[expose] def radialGaussianSobolevMeasure (a α s : ℝ) : Measure (RadialBallSobolev a s) :=
  (stdComplexGaussianSeqMeasure ℕ).map (radialGaussianRandomElem a α s)

private theorem summable_radialBallFreqWeight_rpow_neg (a : ℝ) {α s : ℝ} (hs : s < α - 1 / 2) :
    Summable (fun k : ℕ ↦
      (radialBallFreqWeight a s (k + 1) * (((k + 1 : ℕ) : ℝ) ^ (-α))) ^ 2) := by
  have hr : 0 < posScale a := posScale_pos a
  have hpi : 0 < Real.pi := Real.pi_pos
  set M : ℝ := max ((1 + Real.pi / posScale a) ^ (2 * s)) ((Real.pi / posScale a) ^ (2 * s))
  have hp : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 * s - 2 * α))) := by
    have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (2 * s - 2 * α)) :=
      Real.summable_nat_rpow.2 (by linarith)
    exact (summable_nat_add_iff 1).2 hbase
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hp.mul_left M)
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have hn1 : 1 ≤ n := by dsimp [n]; push_cast; linarith
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hsq : (radialBallFreqWeight a s (k + 1) * (n ^ (-α))) ^ 2 =
      japBracket (n * Real.pi / posScale a) ^ (2 * s) * n ^ (-(2 * α)) := by
    rw [mul_pow, radialBallFreqWeight_def, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (japBracket_nonneg _), ← Real.rpow_mul hn0.le]
    change japBracket (n * Real.pi / posScale a) ^ (s * (2 : ℕ)) * n ^ (-α * (2 : ℕ)) = _
    congr 2 <;> push_cast <;> ring
  rw [hsq]
  have hjap : japBracket (n * Real.pi / posScale a) ^ (2 * s) ≤ M * n ^ (2 * s) := by
    rcases le_or_gt 0 s with hs0 | hs0
    · have hle1 : japBracket (n * Real.pi / posScale a) ≤ (1 + Real.pi / posScale a) * n := by
        calc japBracket (n * Real.pi / posScale a)
            ≤ absBracket (n * Real.pi / posScale a) := japBracket_le_absBracket _
          _ = 1 + n * (Real.pi / posScale a) := by
              rw [absBracket_apply, abs_of_nonneg (by positivity)]; ring
          _ ≤ n + n * (Real.pi / posScale a) := by linarith
          _ = (1 + Real.pi / posScale a) * n := by ring
      calc japBracket (n * Real.pi / posScale a) ^ (2 * s)
          ≤ ((1 + Real.pi / posScale a) * n) ^ (2 * s) :=
            Real.rpow_le_rpow (japBracket_nonneg _) hle1 (by linarith)
        _ = (1 + Real.pi / posScale a) ^ (2 * s) * n ^ (2 * s) :=
            Real.mul_rpow (by positivity) hn0.le
        _ ≤ M * n ^ (2 * s) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn0.le _)
    · have hge : n * (Real.pi / posScale a) ≤ japBracket (n * Real.pi / posScale a) := by
        calc n * (Real.pi / posScale a)
            = |n * Real.pi / posScale a| := by
              rw [abs_of_nonneg (by positivity)]; ring
          _ ≤ japBracket (n * Real.pi / posScale a) := abs_le_japBracket _
      calc japBracket (n * Real.pi / posScale a) ^ (2 * s)
          ≤ (n * (Real.pi / posScale a)) ^ (2 * s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
        _ = (Real.pi / posScale a) ^ (2 * s) * n ^ (2 * s) := by
            rw [mul_comm n, Real.mul_rpow (by positivity) hn0.le]
        _ ≤ M * n ^ (2 * s) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn0.le _)
  calc japBracket (n * Real.pi / posScale a) ^ (2 * s) * n ^ (-(2 * α))
      ≤ (M * n ^ (2 * s)) * n ^ (-(2 * α)) :=
        mul_le_mul_of_nonneg_right hjap (Real.rpow_nonneg hn0.le _)
    _ = M * (n ^ (2 * s) * n ^ (-(2 * α))) := by ring
    _ = M * n ^ (2 * s - 2 * α) := by
        rw [← Real.rpow_add hn0, sub_eq_add_neg]

/-- Almost-sure radial Sobolev regularity: whenever $s < \alpha - 1 / 2$, for
`stdComplexGaussianSeqMeasure ℕ`-almost every $\omega$, the weighted Gaussian Fourier sequence
belongs to $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem ae_memℓp_weightedComplexGaussianCoeff (a : ℝ) {α s : ℝ} (hs : s < α - 1 / 2) :
    ∀ᵐ ω ∂stdComplexGaussianSeqMeasure ℕ,
      Memℓp (fun k : ℕ ↦ (radialBallFreqWeight a s (k + 1) : ℝ) •
        weightedComplexGaussianCoeff α ω k) 2 := by
  let c : ℕ → ℝ := fun k ↦ radialBallFreqWeight a s (k + 1) * (((k + 1 : ℕ) : ℝ) ^ (-α))
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦
    mul_nonneg (radialBallFreqWeight_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hc_sum : Summable (fun k : ℕ ↦ (c k) ^ 2) :=
    summable_radialBallFreqWeight_rpow_neg a hs
  let term : ℕ → (ℕ → ℂ) → ℝ≥0∞ := fun k ω ↦
    ENNReal.ofReal ((c k) ^ 2 * ‖complexGaussianCoord (k + 1) ω‖ ^ 2)
  have hterm_meas : ∀ k : ℕ, AEMeasurable (term k) (stdComplexGaussianSeqMeasure ℕ) := fun k ↦
    (((continuous_const.mul ((continuous_norm.pow 2).comp
      (continuous_apply (k + 1)))).measurable).ennreal_ofReal).aemeasurable
  have hlint : ∫⁻ ω : ℕ → ℂ, ∑' k : ℕ, term k ω ∂stdComplexGaussianSeqMeasure ℕ < ⊤ := by
    rw [lintegral_tsum hterm_meas]
    have hterm_int : ∀ k : ℕ,
        ∫⁻ ω : ℕ → ℂ, term k ω ∂stdComplexGaussianSeqMeasure ℕ =
          ENNReal.ofReal ((c k) ^ 2) := fun k ↦ by
      have hsplit : ∀ ω : ℕ → ℂ, term k ω =
          ENNReal.ofReal ((c k) ^ 2) *
            ENNReal.ofReal (‖complexGaussianCoord (k + 1) ω‖ ^ 2) := fun ω ↦
        ENNReal.ofReal_mul (sq_nonneg _)
      simp_rw [hsplit]
      have hm_coord : Measurable
          (fun ω : ℕ → ℂ ↦ ENNReal.ofReal (‖complexGaussianCoord (k + 1) ω‖ ^ 2)) := by
        dsimp only [complexGaussianCoord]; fun_prop
      rw [lintegral_const_mul _ hm_coord,
        lintegral_ofReal_norm_sq_complexGaussianCoord (k + 1), mul_one]
    simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hc_sum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂stdComplexGaussianSeqMeasure ℕ, (∑' k : ℕ, term k ω) < ⊤ :=
    ae_lt_top (Measurable.tsum fun k ↦
      ((continuous_const.mul ((continuous_norm.pow 2).comp
        (continuous_apply (k + 1)))).measurable).ennreal_ofReal) hlint.ne
  filter_upwards [hae_fin] with ω hω
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hnorm_eq : ∀ k : ℕ,
      ‖(radialBallFreqWeight a s (k + 1) : ℝ) • weightedComplexGaussianCoeff α ω k‖ ^ 2 =
        (c k) ^ 2 * ‖complexGaussianCoord (k + 1) ω‖ ^ 2 := fun k ↦ by
    dsimp only [weightedComplexGaussianCoeff, complexGaussianCoord, c]
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (hc_nonneg k), mul_pow]
  simp_rw [hnorm_eq]
  refine summable_of_sum_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (c := (∑' k : ℕ, term k ω).toReal) fun F ↦ ?_
  have hsum_le : ENNReal.ofReal (∑ k ∈ F, (c k) ^ 2 * ‖complexGaussianCoord (k + 1) ω‖ ^ 2) ≤
      ∑' k : ℕ, term k ω := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    exact sum_le_tsum F
  have htoReal := ENNReal.toReal_mono hω.ne hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _))] at htoReal

/-- Almost-everywhere Borel measurability of `radialGaussianRandomElem a α s` whenever
$s < \alpha - 1 / 2$. -/
theorem aemeasurable_radialGaussianRandomElem (a : ℝ) {α s : ℝ} (hs : s < α - 1 / 2) :
    AEMeasurable (radialGaussianRandomElem a α s) (stdComplexGaussianSeqMeasure ℕ) := by
  let approx : ℕ → (ℕ → ℂ) → RadialBallSobolev a s := fun N ω ↦
    ∑ k ∈ Finset.range N,
      RadialBallSobolev.single (a := a) (s := s) k (weightedComplexGaussianCoeff α ω k)
  have happrox_cont : ∀ N : ℕ, Continuous (approx N) := fun N ↦ by
    dsimp only [approx, weightedComplexGaussianCoeff]
    fun_prop
  refine aemeasurable_of_tendsto_metrizable_ae'
    (fun N ↦ (happrox_cont N).measurable.aemeasurable) ?_
  filter_upwards [ae_memℓp_weightedComplexGaussianCoeff a hs] with ω hω
  have heq : radialGaussianRandomElem a α s ω = ⟨weightedComplexGaussianCoeff α ω, hω⟩ := by
    dsimp only [radialGaussianRandomElem]
    split_ifs with h'
    · rfl
    · exact (h' hω).elim
  rw [heq]
  exact (RadialBallSobolev.hasSum_single ⟨weightedComplexGaussianCoeff α ω, hω⟩).tendsto_sum_nat

/-- For every $s < \alpha - 1 / 2$, `radialGaussianSobolevMeasure a α s` is a Borel probability
measure on `RadialBallSobolev a s`. -/
theorem isProbabilityMeasure_radialGaussianSobolevMeasure (a : ℝ) {α s : ℝ}
    (hs : s < α - 1 / 2) :
    IsProbabilityMeasure (radialGaussianSobolevMeasure a α s) :=
  ⟨by
    rw [radialGaussianSobolevMeasure,
      Measure.map_apply_of_aemeasurable (aemeasurable_radialGaussianRandomElem a hs)
        MeasurableSet.univ]
    simp⟩

end RadialSobolevGaussian

end ProbabilityTheory
