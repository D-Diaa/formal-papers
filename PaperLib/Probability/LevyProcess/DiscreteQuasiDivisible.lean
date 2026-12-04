/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BohrTorusLog
public import PaperLib.Probability.Independence.InfiniteConvolution.Purity
public import PaperLib.Probability.LevyProcess.QuasiInfiniteDivisibility

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Purely Atomic Quasi-Infinitely Divisible Laws and Bohr Recurrence

Formalizes the Bohr-compactification extension `ProbabilityTheory.bohrCharFun` of a purely
atomic characteristic function, the Alexeev–Khartov criterion for purely atomic rationally
(quasi-)infinitely divisible distributions on `ℝ` (including the `⟨X⟩`-supported discrete Lévy
representation), the Bohr almost-periodic recurrence lemma for purely atomic characteristic
functions, and the uniform lower second-difference `ψ`-ratio bound for class `Q`, all proved under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.bohrCharFun`, `ProbabilityTheory.continuous_bohrCharFun`,
  `ProbabilityTheory.bohrCharFun_realToBohr`, `ProbabilityTheory.bohrCharFun_one`,
  `ProbabilityTheory.bohrCharFun_inv`: continuous Bohr-compactification lift of a purely atomic
  characteristic function.
* `ProbabilityTheory.isLevyMeasure_sum_dirac`,
  `ProbabilityTheory.integral_levyKernel1D_sum_dirac`: countable atomic Lévy measures and their
  compensated `levyKernel1D` integrals.
* `ProbabilityTheory.isRationallyInfinitelyDivisible_of_discrete_levy`,
  `ProbabilityTheory.isRationallyInfinitelyDivisible_iff_discrete_levy`: Alexeev–Khartov criterion
  for purely atomic probability measures on `ℝ`, with discrete exponent support in `⟨X⟩`.
* `ProbabilityTheory.exists_near_charFun_of_isPurelyAtomicMeasure`: Bohr almost-periodic
  recurrence for finite purely atomic characteristic functions.
* `ProbabilityTheory.exists_pos_le_norm_charFun_sub_mul_add_div_sq`: uniform positive lower
  bound on `‖charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2‖` for `μ ∈ Q`.
-/

public section

noncomputable section

open Complex DiscreteConvolution Filter MeasureTheory PaperLib.DiscreteConvolution
  PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### 1. Purely atomic characteristic functions and Bohr compactification lift -/

section DiscreteCharFun

private lemma hasSum_real_singleton_of_isPurelyAtomic {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) :
    HasSum (fun x : ℝ ↦ μ.real {x}) (μ.real Set.univ) := by
  let S : Set ℝ := Measure.positiveSingletons μ
  have hSc : S.Countable := Measure.countable_positiveSingletons μ
  have : Countable S := hSc.to_subtype
  have hsum_meas : μ = Measure.sum fun x : S ↦ μ {x.1} • Measure.dirac x.1 := by
    conv_lhs => rw [hdisc.eq_atomicPart, Measure.atomicPart_eq_sum_dirac]
  have huniv : μ Set.univ = ∑' x : S, μ {x.1} := by
    conv_lhs => rw [hsum_meas, Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_congr fun x ↦ by simp [smul_eq_mul]
  have hreal_univ : μ.real Set.univ = ∑' x : S, μ.real {x.1} := by
    rw [measureReal_def, huniv, ENNReal.tsum_toReal_eq fun x ↦ measure_ne_top μ _]; rfl
  have hsum_sub : Summable fun x : S ↦ μ.real {x.1} :=
    ENNReal.summable_toReal (huniv ▸ measure_ne_top μ Set.univ)
  refine (hasSum_subtype_iff_of_support_subset (s := S) (f := fun x : ℝ ↦ μ.real {x}) ?_).mp
    (hreal_univ ▸ hsum_sub.hasSum)
  intro x hx
  simp only [Function.mem_support, ne_eq, measureReal_def] at hx
  by_contra hnot
  have h0 : μ {x} = 0 := by
    by_contra hne; exact hnot ((Measure.mem_positiveSingletons_iff μ x).mpr hne)
  exact hx (by simp [h0])

private lemma summable_real_singleton_of_isPurelyAtomic {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) : Summable fun x : ℝ ↦ μ.real {x} :=
  (hasSum_real_singleton_of_isPurelyAtomic hdisc).summable

private lemma charFun_eq_tsum_of_isPurelyAtomic {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) (t : ℝ) :
    charFun μ t = ∑' x : ℝ, (μ.real {x} : ℂ) * Complex.exp ((t * x : ℝ) * Complex.I) := by
  let S : Set ℝ := Measure.positiveSingletons μ
  have hSc : S.Countable := Measure.countable_positiveSingletons μ
  have : Countable S := hSc.to_subtype
  have hsum_meas : μ = Measure.sum fun x : S ↦ μ {x.1} • Measure.dirac x.1 := by
    conv_lhs => rw [hdisc.eq_atomicPart, Measure.atomicPart_eq_sum_dirac]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real]
  simp_rw [show ∀ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) from fun x ↦ by push_cast; ring_nf]
  conv_lhs => rw [hsum_meas]
  rw [MeasureTheory.integral_sum_measure (hsum_meas ▸ hint)]
  have hterm : (fun x : S ↦ ∫ y : ℝ, Complex.exp ((t * y : ℝ) * Complex.I)
        ∂(μ {x.1} • Measure.dirac x.1)) =
      fun x : S ↦ (μ.real {x.1} : ℂ) * Complex.exp ((t * x.1 : ℝ) * Complex.I) := by
    refine funext fun x ↦ ?_
    rw [integral_smul_measure, integral_dirac, Complex.real_smul]; rfl
  rw [hterm, tsum_subtype S fun x : ℝ ↦ (μ.real {x} : ℂ) * Complex.exp ((t * x : ℝ) * Complex.I)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx]
  · have h0 : μ.real {x} = 0 := by
      have h0' : μ {x} = 0 := by
        by_contra hne; exact hx ((Measure.mem_positiveSingletons_iff μ x).mpr hne)
      simp [measureReal_def, h0']
    simp [Set.indicator_of_notMem hx, h0]

/-- Bohr-compactification lift `χ ↦ ∑' x, μ({x}) χ(x)` of a purely atomic measure `μ` on `ℝ`. -/
def bohrCharFun (μ : Measure ℝ) (χ : BohrReal) : ℂ :=
  ∑' x : ℝ, (μ.real {x} : ℂ) * (χ x : ℂ)

/-- Unapplied definitional equality for `ProbabilityTheory.bohrCharFun`. -/
theorem bohrCharFun_def (μ : Measure ℝ) :
    bohrCharFun μ = fun χ ↦ ∑' x : ℝ, (μ.real {x} : ℂ) * (χ x : ℂ) := by
  ext χ; rw [bohrCharFun]

/-- Pointwise evaluation formula for `ProbabilityTheory.bohrCharFun`. -/
@[simp]
theorem bohrCharFun_apply (μ : Measure ℝ) (χ : BohrReal) :
    bohrCharFun μ χ = ∑' x : ℝ, (μ.real {x} : ℂ) * (χ x : ℂ) := by
  rw [bohrCharFun]

/-- Continuity of `bohrCharFun μ` on `BohrReal` for finite purely atomic measures `μ`. -/
theorem continuous_bohrCharFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) : Continuous (bohrCharFun μ) := by
  rw [bohrCharFun_def]
  exact continuous_tsum (fun x ↦ continuous_const.mul (continuous_subtype_val.comp
    (BohrReal.continuous_eval x))) (summable_real_singleton_of_isPurelyAtomic hdisc)
    (fun x χ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      Circle.norm_coe, mul_one])

/-- Agreement of `bohrCharFun μ` along the dense line embedding `BohrReal.realToBohr`. -/
theorem bohrCharFun_realToBohr {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) (t : ℝ) :
    bohrCharFun μ (BohrReal.realToBohr t) = charFun μ (2 * Real.pi * t) := by
  rw [bohrCharFun_apply, charFun_eq_tsum_of_isPurelyAtomic hdisc]
  refine tsum_congr fun x ↦ ?_
  congr 1; rw [BohrReal.realToBohr_apply, Real.fourierChar_apply]; congr 1; push_cast; ring

/-- Normalization `bohrCharFun μ 1 = 1` for purely atomic probability measures. -/
theorem bohrCharFun_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) : bohrCharFun μ 1 = 1 := by
  have h := bohrCharFun_realToBohr hdisc 0
  simpa using h

/-- Conjugate symmetry `bohrCharFun μ χ⁻¹ = star (bohrCharFun μ χ)`. -/
theorem bohrCharFun_inv (μ : Measure ℝ) (χ : BohrReal) :
    bohrCharFun μ χ⁻¹ = star (bohrCharFun μ χ) := by
  rw [bohrCharFun_apply, bohrCharFun_apply, Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [map_mul, Complex.conj_ofReal, BohrReal.inv_apply, Circle.coe_inv_eq_conj]

private lemma iInf_norm_charFun_le_norm_bohrCharFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) (χ : BohrReal) :
    (⨅ t : ℝ, ‖charFun μ t‖) ≤ ‖bohrCharFun μ χ‖ := by
  let S : Set BohrReal := {ψ : BohrReal | (⨅ t : ℝ, ‖charFun μ t‖) ≤ ‖bohrCharFun μ ψ‖}
  have hSc : IsClosed S := isClosed_le continuous_const (continuous_bohrCharFun hdisc).norm
  have hSub : Set.range BohrReal.realToBohr ⊆ S := by
    rintro _ ⟨t, rfl⟩
    change (⨅ s : ℝ, ‖charFun μ s‖) ≤ ‖bohrCharFun μ (BohrReal.realToBohr t)‖
    rw [bohrCharFun_realToBohr hdisc t]
    exact ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ (2 * Real.pi * t)
  exact hSc.closure_subset_iff.mpr hSub (BohrReal.denseRange_realToBohr χ)

private lemma iInf_norm_charFun_pos_of_isRationallyInfinitelyDivisible {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hdisc : IsPurelyAtomicMeasure μ)
    (hQ : IsRationallyInfinitelyDivisible μ) :
    0 < ⨅ t : ℝ, ‖charFun μ t‖ := by
  let F : BohrReal → ℂ := bohrCharFun μ
  have hFc : Continuous F := continuous_bohrCharFun hdisc
  let T : Set BohrReal := {χ : BohrReal | F χ ≠ 0}
  have hTo : IsOpen T := isOpen_ne.preimage hFc
  have hTd : Dense T := BohrReal.denseRange_realToBohr.mono (by
    rintro _ ⟨t, rfl⟩
    change bohrCharFun μ (BohrReal.realToBohr t) ≠ 0
    rw [bohrCharFun_realToBohr hdisc t]
    exact hQ.charFun_ne_zero (2 * Real.pi * t))
  have hne : ∀ χ : BohrReal, F χ ≠ 0 := by
    intro χ₀; by_contra h0
    let e₁ : BohrReal ≃ₜ BohrReal := (Homeomorph.inv BohrReal).trans (Homeomorph.mulLeft χ₀)
    let e₂ : BohrReal ≃ₜ BohrReal := Homeomorph.mulLeft χ₀
    have hU₁o : IsOpen (e₁ ⁻¹' T) := hTo.preimage e₁.continuous
    have hU₂o : IsOpen (e₂ ⁻¹' T) := hTo.preimage e₂.continuous
    have hUd : Dense ((e₁ ⁻¹' T) ∩ (e₂ ⁻¹' T)) :=
      (hTd.preimage e₁.isOpenMap).inter_of_isOpen_left (hTd.preimage e₂.isOpenMap) hU₁o
    obtain ⟨s, hs⟩ := BohrReal.denseRange_realToBohr.exists_mem_open (hU₁o.inter hU₂o) hUd.nonempty
    obtain ⟨C, -, hC⟩ := exists_bound_charFun_sub_mul_add_div_sq hQ (2 * Real.pi * s)
    have hbound_real : ∀ t : ℝ,
        ‖F (BohrReal.realToBohr t * (BohrReal.realToBohr s)⁻¹) *
            F (BohrReal.realToBohr t * BohrReal.realToBohr s)‖ ≤
          C * ‖F (BohrReal.realToBohr t)‖ ^ 2 := fun t ↦ by
      rw [← BohrReal.realToBohr_neg, ← BohrReal.realToBohr_add, ← BohrReal.realToBohr_add]
      change ‖bohrCharFun μ (BohrReal.realToBohr (t + -s)) *
          bohrCharFun μ (BohrReal.realToBohr (t + s))‖ ≤
        C * ‖bohrCharFun μ (BohrReal.realToBohr t)‖ ^ 2
      rw [bohrCharFun_realToBohr hdisc, bohrCharFun_realToBohr hdisc, bohrCharFun_realToBohr hdisc,
        show 2 * Real.pi * (t + -s) = 2 * Real.pi * t - 2 * Real.pi * s by ring,
        show 2 * Real.pi * (t + s) = 2 * Real.pi * t + 2 * Real.pi * s by ring]
      have hne0 := hQ.charFun_ne_zero (2 * Real.pi * t)
      have hratio := hC (2 * Real.pi * t)
      rwa [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hne0) 2)] at hratio
    have hclosed : IsClosed {χ : BohrReal |
        ‖F (χ * (BohrReal.realToBohr s)⁻¹) * F (χ * BohrReal.realToBohr s)‖ ≤
          C * ‖F χ‖ ^ 2} :=
      isClosed_le (((hFc.comp (continuous_id.mul continuous_const)).mul
        (hFc.comp (continuous_id.mul continuous_const))).norm)
        (continuous_const.mul (hFc.norm.pow 2))
    have hmem : Set.range BohrReal.realToBohr ⊆ {χ : BohrReal |
        ‖F (χ * (BohrReal.realToBohr s)⁻¹) * F (χ * BohrReal.realToBohr s)‖ ≤
          C * ‖F χ‖ ^ 2} := by
      rintro _ ⟨t, rfl⟩; exact hbound_real t
    have hbound_χ : ‖F (χ₀ * (BohrReal.realToBohr s)⁻¹) * F (χ₀ * BohrReal.realToBohr s)‖ ≤
        C * ‖F χ₀‖ ^ 2 :=
      hclosed.closure_subset_iff.mpr hmem (BohrReal.denseRange_realToBohr χ₀)
    rw [h0, norm_zero, sq, mul_zero, mul_zero] at hbound_χ
    have hpos : 0 < ‖F (χ₀ * (BohrReal.realToBohr s)⁻¹) * F (χ₀ * BohrReal.realToBohr s)‖ :=
      norm_pos_iff.mpr (mul_ne_zero hs.1 hs.2)
    linarith
  obtain ⟨χₘ, -, hχₘ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hFc.norm.continuousOn
  refine lt_of_lt_of_le (norm_pos_iff.mpr (hne χₘ)) (le_ciInf fun t ↦ ?_)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hEq : bohrCharFun μ (BohrReal.realToBohr (t / (2 * Real.pi))) = charFun μ t := by
    rw [bohrCharFun_realToBohr hdisc, mul_div_cancel₀ _ hpi]
  exact (hχₘ (Set.mem_univ _)).trans_eq (congrArg norm hEq)

end DiscreteCharFun

/-! ### 2. Alexeev–Khartov criterion and discrete Lévy representation -/

section AlexeevKhartov

/-- A summable nonnegative real weight function vanishing at `0` defines a finite real Lévy
measure as a countable sum of Dirac masses. -/
theorem isLevyMeasure_sum_dirac {w : ℝ → ℝ} (hw0 : ∀ u : ℝ, 0 ≤ w u)
    (hw00 : w 0 = 0) (hwsum : Summable w) :
    IsLevyMeasure (Measure.sum fun u : ℝ ↦ ENNReal.ofReal (w u) • Measure.dirac u) := by
  let ν : Measure ℝ := Measure.sum fun u : ℝ ↦ ENNReal.ofReal (w u) • Measure.dirac u
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (Measure.sum fun u : ℝ ↦ ENNReal.ofReal (w u) • Measure.dirac u) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hwsum]
    exact ENNReal.ofReal_lt_top
  have h0 : ν {0} = 0 := by
    change (Measure.sum fun u : ℝ ↦ ENNReal.ofReal (w u) • Measure.dirac u) {0} = 0
    rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine tsum_eq_zero_iff.mpr fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp [hw00]
    · simp [hu]
  exact isLevyMeasure_of_isFiniteMeasure h0

/-- Exact evaluation of `∫ x, levyKernel1D t x ∂ν` for a countable discrete Lévy measure
`ν = Measure.sum (fun u ↦ ENNReal.ofReal (w u) • Measure.dirac u)`. -/
theorem integral_levyKernel1D_sum_dirac {w : ℝ → ℝ} (hw0 : ∀ u : ℝ, 0 ≤ w u)
    (hw00 : w 0 = 0) (hwsum : Summable w) (t : ℝ) :
    ∫ x, levyKernel1D t x ∂(Measure.sum fun u : ℝ ↦ ENNReal.ofReal (w u) • Measure.dirac u) =
      ∑' u : ℝ, (w u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) -
        ((∑' u : ℝ, w u * (u / (1 + u ^ 2)) : ℝ) : ℂ) * (t : ℂ) * Complex.I := by
  let ν : Measure ℝ := Measure.sum fun u : ℝ ↦ ENNReal.ofReal (w u) • Measure.dirac u
  have hν := isLevyMeasure_sum_dirac hw0 hw00 hwsum
  have hint : Integrable (levyKernel1D t) ν := integrable_levyKernel1D hν t
  rw [MeasureTheory.integral_sum_measure hint]
  have hterm : (fun u : ℝ ↦ ∫ x, levyKernel1D t x ∂(ENNReal.ofReal (w u) • Measure.dirac u)) =
      fun u : ℝ ↦ (w u : ℂ) * levyKernel1D t u := funext fun u ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 u), Complex.real_smul]
  rw [hterm]
  have hsum_main : Summable fun u : ℝ ↦
      (w u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
    refine Summable.of_norm_bounded (hwsum.mul_left 2) fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 u), mul_comm 2 (w u)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (hw0 u)
  have hdiv_le (u : ℝ) : |u / (1 + u ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have hsum_drift_real : Summable fun u : ℝ ↦ w u * (u / (1 + u ^ 2)) := by
    refine Summable.of_norm_bounded hwsum fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 u)]
    exact mul_le_of_le_one_right (hw0 u) (hdiv_le u)
  have hsum_drift : Summable fun u : ℝ ↦
      (w u : ℂ) * (((t * (u / (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm_bounded (hwsum.mul_left |t|) fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 u), norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, mul_comm (w u)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg t) (hdiv_le u)) (hw0 u)
  have hsplit : (fun u : ℝ ↦ (w u : ℂ) * levyKernel1D t u) = fun u : ℝ ↦
      (w u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) -
        (w u : ℂ) * (((t * (u / (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I) := funext fun u ↦ by
    rw [levyKernel1D_def]; push_cast; ring
  rw [hsplit, hsum_main.tsum_sub hsum_drift]
  congr 1
  have hmap : ((∑' u : ℝ, w u * (u / (1 + u ^ 2)) : ℝ) : ℂ) * (t : ℂ) * Complex.I =
      ∑' u : ℝ, (w u : ℂ) * (((t * (u / (1 + u ^ 2)) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun u ↦ ?_
    simp only [Complex.ofReal_mul]; ring
  exact hmap.symm

/-- **Alexeev–Khartov sufficiency**: any probability measure on `ℝ` admitting a convergent discrete
exponential representation `exp (i t γ₀ + ∑' u, lam u (e^{itu} - 1))` with `lam 0 = 0` and
`Summable (fun u ↦ |lam u|)` is rationally infinitely divisible. -/
theorem isRationallyInfinitelyDivisible_of_discrete_levy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (γ₀ : ℝ) (lam : ℝ → ℝ) (hlam0 : lam 0 = 0)
    (hsum : Summable fun u ↦ |lam u|)
    (hcf : ∀ t : ℝ, charFun μ t = Complex.exp ((γ₀ : ℂ) * (t : ℂ) * Complex.I +
      ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1))) :
    IsRationallyInfinitelyDivisible μ := by
  let wp : ℝ → ℝ := fun u ↦ max (lam u) 0
  let wm : ℝ → ℝ := fun u ↦ max (-lam u) 0
  have hwp0 : ∀ u, 0 ≤ wp u := fun u ↦ le_max_right _ _
  have hwm0 : ∀ u, 0 ≤ wm u := fun u ↦ le_max_right _ _
  have hwp00 : wp 0 = 0 := by simp [wp, hlam0]
  have hwm00 : wm 0 = 0 := by simp [wm, hlam0]
  have hwp_sum : Summable wp :=
    Summable.of_nonneg_of_le hwp0 (fun u ↦ max_le (le_abs_self _) (abs_nonneg _)) hsum
  have hwm_sum : Summable wm :=
    Summable.of_nonneg_of_le hwm0 (fun u ↦ max_le (neg_le_abs _) (abs_nonneg _)) hsum
  let νp : Measure ℝ := Measure.sum fun u : ℝ ↦ ENNReal.ofReal (wp u) • Measure.dirac u
  let νm : Measure ℝ := Measure.sum fun u : ℝ ↦ ENNReal.ofReal (wm u) • Measure.dirac u
  have hνp := isLevyMeasure_sum_dirac hwp0 hwp00 hwp_sum
  have hνm := isLevyMeasure_sum_dirac hwm0 hwm00 hwm_sum
  let dp : ℝ := ∑' u : ℝ, wp u * (u / (1 + u ^ 2))
  let dm : ℝ := ∑' u : ℝ, wm u * (u / (1 + u ^ 2))
  refine (isRationallyInfinitelyDivisible_iff_levyExponent1D μ).mpr
    ⟨inferInstance, γ₀ + (dp - dm), 0, le_rfl, νp, νm, hνp, hνm, fun t ↦ ?_⟩
  rw [hcf t, levyExponent1D_def]
  simp only [integral_zero_measure, sub_self, mul_zero, add_zero]
  congr 1
  rw [integral_levyKernel1D_sum_dirac hwp0 hwp00 hwp_sum t,
    integral_levyKernel1D_sum_dirac hwm0 hwm00 hwm_sum t]
  have hsum_p : Summable fun u : ℝ ↦
      (wp u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
    refine Summable.of_norm_bounded (hwp_sum.mul_left 2) fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwp0 u), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (hwp0 u)
  have hsum_m : Summable fun u : ℝ ↦
      (wm u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
    refine Summable.of_norm_bounded (hwm_sum.mul_left 2) fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwm0 u), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by
      rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)) (hwm0 u)
  have hsub_tsum : (∑' u : ℝ, (wp u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) -
      (∑' u : ℝ, (wm u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) =
      ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [← hsum_p.tsum_sub hsum_m]
    refine tsum_congr fun u ↦ ?_
    have hw_eq : wp u - wm u = lam u := by
      rcases le_or_gt 0 (lam u) with hu | hu
      · simp [wp, wm, max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)]
      · simp [wp, wm, max_eq_right hu.le, max_eq_left (neg_pos.mpr hu).le]
    rw [← hw_eq, Complex.ofReal_sub]; ring
  have hcomp : ((γ₀ + (dp - dm) : ℝ) : ℂ) * (t : ℂ) * Complex.I -
      (1 / 2 : ℂ) * ((0 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
      ((∑' u : ℝ, (wp u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) -
          (dp : ℂ) * (t : ℂ) * Complex.I) -
        (∑' u : ℝ, (wm u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) -
          (dm : ℂ) * (t : ℂ) * Complex.I)) =
      (γ₀ : ℂ) * (t : ℂ) * Complex.I +
        ((∑' u : ℝ, (wp u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) -
          (∑' u : ℝ, (wm u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1))) := by
    push_cast; ring
  rw [hcomp, hsub_tsum]

private lemma isUnit_of_norm_sub_one_lt_one_alg {A : Type*} [NormedRing A] [CompleteSpace A]
    {u : A} (hu : ‖u - 1‖ < 1) : IsUnit u := by
  have hx : ‖(1 : A) - u‖ < 1 := by simpa only [norm_sub_rev] using hu
  simpa [sub_sub_cancel] using (Units.oneSub (1 - u) hx).isUnit

private lemma tendsto_cesaro_exp_mul_I (c : ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, Complex.exp (((t * c : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (if c = 0 then (1 : ℂ) else 0)) := by
  by_cases hc : c = 0
  · subst hc
    simp only [ite_true, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hT0 : ((2 * T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * T ≠ 0)
    rw [show (T - -T : ℝ) = 2 * T by ring, Complex.real_smul]
    field_simp [hT0]
  · simp only [hc, ite_false]
    have hic : (Complex.I * (c : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
    have heq (T : ℝ) : ∫ t in (-T)..T, Complex.exp (((t * c : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((Complex.I * (c : ℂ)) * T) -
          Complex.exp ((Complex.I * (c : ℂ)) * (-T : ℝ))) / (Complex.I * (c : ℂ)) := by
      have hfun : (fun t : ℝ ↦ Complex.exp (((t * c : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp ((Complex.I * (c : ℂ)) * t) := funext fun t ↦ by
        congr 1; push_cast; ring
      rw [hfun]
      exact integral_exp_mul_complex hic
    simp_rw [heq]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ T : ℝ in atTop,
        ‖((2 * T : ℝ) : ℂ)⁻¹ *
            ((Complex.exp ((Complex.I * (c : ℂ)) * T) -
              Complex.exp ((Complex.I * (c : ℂ)) * (-T : ℝ))) / (Complex.I * (c : ℂ)))‖ ≤
          (|c| * T)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have h1 : Complex.exp ((Complex.I * (c : ℂ)) * T) =
          Complex.exp (((c * T : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
      have h2 : Complex.exp ((Complex.I * (c : ℂ)) * (-T : ℝ)) =
          Complex.exp (((c * (-T) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * T),
        norm_div, h1, h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnum : ‖Complex.exp (((c * T : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((c * (-T) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by
          rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)
      have hc0 : 0 < |c| := abs_pos.mpr hc
      calc (2 * T)⁻¹ * (‖Complex.exp (((c * T : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((c * (-T) : ℝ) : ℂ) * Complex.I)‖ / |c|)
          ≤ (2 * T)⁻¹ * (2 / |c|) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hc0.le) (by positivity)
        _ = (|c| * T)⁻¹ := by field_simp [hc0.ne', hT.ne']
    have h0 : Tendsto (fun T : ℝ ↦ (|c| * T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (abs_pos.mpr hc))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd

private lemma countable_closure_positiveSingletons (μ : Measure ℝ) [SFinite μ] :
    Countable (AddSubgroup.closure {x : ℝ | μ {x} ≠ 0}) := by
  have hSc : ({x : ℝ | μ {x} ≠ 0}).Countable := by
    have heq : {x : ℝ | μ {x} ≠ 0} = Measure.positiveSingletons μ := by
      ext x; simp [Measure.mem_positiveSingletons_iff]
    rw [heq]; exact Measure.countable_positiveSingletons μ
  have : Countable ({x : ℝ | μ {x} ≠ 0}) := hSc.to_subtype
  let flist : List ({x : ℝ | μ {x} ≠ 0} × Bool) → ℝ :=
    List.foldr (fun p acc ↦ if p.2 then (p.1 : ℝ) + acc else -(p.1 : ℝ) + acc) 0
  have hfl_add (l₁ l₂ : List _) : flist (l₁ ++ l₂) = flist l₁ + flist l₂ := by
    induction l₁ with
    | nil => simp [flist]
    | cons hd tl ih =>
      dsimp only [flist, List.cons_append, List.foldr_cons] at ih ⊢; split_ifs <;> linarith
  have hfl_neg (l : List _) : flist (l.reverse.map fun p ↦ (p.1, !p.2)) = -flist l := by
    induction l with
    | nil => simp [flist]
    | cons hd tl ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hfl_add, ih]
      dsimp only [flist, List.foldr_cons, List.foldr_nil]; cases hd.2 <;> simp
  have hsub : (AddSubgroup.closure {x : ℝ | μ {x} ≠ 0} : Set ℝ) ⊆ Set.range flist := fun x hx ↦ by
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨[⟨⟨y, hy⟩, true⟩], by simp [flist]⟩
    | zero => exact ⟨[], by simp [flist]⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨l₁, rfl⟩ := ha; obtain ⟨l₂, rfl⟩ := hb; exact ⟨_, hfl_add l₁ l₂⟩
    | neg _ _ ha => obtain ⟨l, rfl⟩ := ha; exact ⟨_, hfl_neg l⟩
  exact (Set.countable_range flist).mono hsub |>.to_subtype

private lemma discrete_levy_of_iInf_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) (hinf : 0 < ⨅ t : ℝ, ‖charFun μ t‖) :
    ∃ γ₀ ∈ AddSubgroup.closure {x : ℝ | μ {x} ≠ 0},
      ∃ lam : ℝ → ℝ,
        (∀ u ∉ (AddSubgroup.closure {x : ℝ | μ {x} ≠ 0} : Set ℝ) \ {0}, lam u = 0) ∧
        Summable (fun u ↦ |lam u|) ∧
        ∀ t : ℝ, charFun μ t = Complex.exp ((γ₀ : ℂ) * (t : ℂ) * Complex.I +
          ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1)) := by
  classical
  let G : AddSubgroup ℝ := AddSubgroup.closure {x : ℝ | μ {x} ≠ 0}
  have hsum_univ := hasSum_real_singleton_of_isPurelyAtomic hdisc
  have hG_mem : Memℓp (fun g : G ↦ (μ.real {g.1} : ℂ)) 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg
      measureReal_nonneg]
    exact hsum_univ.summable.subtype (· ∈ G)
  let a : AddLpOneAlgebra G := AddLpOneAlgebra.toConv ⟨fun g : G ↦ (μ.real {g.1} : ℂ), hG_mem⟩
  have hbohr_a (χ : BohrReal) : bohrCharAlgHom G χ a = bohrCharFun μ χ := by
    rw [bohrCharAlgHom_apply]
    change (∑' g : G, (μ.real {g.1} : ℂ) * (χ g.1 : ℂ)) =
      ∑' x : ℝ, (μ.real {x} : ℂ) * (χ x : ℂ)
    refine tsum_subtype_eq_of_support_subset
      (f := fun x : ℝ ↦ (μ.real {x} : ℂ) * (χ x : ℂ)) (s := (G : Set ℝ)) ?_
    intro x hx
    simp only [Function.mem_support, ne_eq, mul_eq_zero] at hx
    refine AddSubgroup.subset_closure ?_
    intro h0; exact hx (Or.inl (by simp [measureReal_def, h0]))
  have ha_unit : IsUnit a := by
    by_contra hnot
    obtain ⟨f, hf⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnot
    let φ := WeakDual.CharacterSpace.equivAlgHom f
    have hnorm1 (g : G) : ‖φ (AddLpOneAlgebra.single g 1)‖ = 1 := by
      have h1 : φ (AddLpOneAlgebra.single g 1) * φ (AddLpOneAlgebra.single (-g) 1) = 1 := by
        rw [← map_mul, AddLpOneAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddLpOneAlgebra.one_def, map_one]
      have hl1 : ‖φ (AddLpOneAlgebra.single g 1)‖ ≤ 1 :=
        (AddLpOneAlgebra.norm_algHom_le φ _).trans_eq (by simp [AddLpOneAlgebra.norm_single])
      have hl2 : ‖φ (AddLpOneAlgebra.single (-g) 1)‖ ≤ 1 :=
        (AddLpOneAlgebra.norm_algHom_le φ _).trans_eq (by simp [AddLpOneAlgebra.norm_single])
      have hprod : ‖φ (AddLpOneAlgebra.single g 1)‖ * ‖φ (AddLpOneAlgebra.single (-g) 1)‖ = 1 := by
        rw [← norm_mul, h1, norm_one]
      nlinarith [norm_nonneg (φ (AddLpOneAlgebra.single g 1)),
        norm_nonneg (φ (AddLpOneAlgebra.single (-g) 1))]
    let ψ : Multiplicative G →* Circle :=
      { toFun g := ⟨φ (AddLpOneAlgebra.single g.toAdd 1),
          mem_sphere_zero_iff_norm.mpr (hnorm1 g.toAdd)⟩
        map_one' := Subtype.ext <| by
          change φ (AddLpOneAlgebra.single (0 : G) 1) = 1
          rw [← AddLpOneAlgebra.one_def, map_one]
        map_mul' g h := Subtype.ext <| by
          change φ (AddLpOneAlgebra.single (g.toAdd + h.toAdd) 1) =
            φ (AddLpOneAlgebra.single g.toAdd 1) * φ (AddLpOneAlgebra.single h.toAdd 1)
          rw [← map_mul, AddLpOneAlgebra.single_mul_single, mul_one] }
    obtain ⟨χ, hχ⟩ := BohrReal.exists_extension G ψ
    have hφ_eq : φ a = bohrCharAlgHom G χ a := by
      let φCLM : AddLpOneAlgebra G →L[ℂ] ℂ :=
        φ.toLinearMap.mkContinuous 1 fun b ↦ by simpa using AddLpOneAlgebra.norm_algHom_le φ b
      have hsum := (AddLpOneAlgebra.hasSum_single a).mapL φCLM
      have hterm : (fun g : G ↦ φCLM (AddLpOneAlgebra.single g (a.ofConv g))) =
          fun g : G ↦ a.ofConv g * (χ g.1 : ℂ) := funext fun g ↦ by
        change φ (AddLpOneAlgebra.single g (a.ofConv g)) = _
        rw [show AddLpOneAlgebra.single g (a.ofConv g) =
            a.ofConv g • AddLpOneAlgebra.single g 1 by
            rw [← AddLpOneAlgebra.single_smul, mul_one],
          AlgHom.map_smul_of_tower, smul_eq_mul, hχ g.1 g.2]
        rfl
      rw [hterm] at hsum
      rw [bohrCharAlgHom_apply]
      exact hsum.tsum_eq.symm
    have h0 : bohrCharAlgHom G χ a = 0 := by
      rw [← hφ_eq]; change (WeakDual.CharacterSpace.equivAlgHom f) a = 0; exact hf
    rw [hbohr_a χ] at h0
    have hge := iInf_norm_charFun_le_norm_bohrCharFun hdisc χ
    rw [h0, norm_zero] at hge
    linarith
  let au := ha_unit.unit
  let aInv : AddLpOneAlgebra G := (au⁻¹ : (AddLpOneAlgebra G)ˣ)
  let μ₀ : ℝ := ⨅ t : ℝ, ‖charFun μ t‖
  let ε : ℝ := min (μ₀ / 2) (1 / (2 * (‖aInv‖ + 1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have htend : Tendsto (fun F : Finset G ↦ ∑ g ∈ F, AddLpOneAlgebra.single g (a.ofConv g))
      atTop (𝓝 a) := AddLpOneAlgebra.hasSum_single a
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  let p₀ : AddLpOneAlgebra G := ∑ g ∈ F₀, AddLpOneAlgebra.single g (a.ofConv g)
  have hp₀_dist : ‖p₀ - a‖ < ε := by
    have := hF₀ F₀ le_rfl
    simpa only [dist_eq_norm] using this
  have hp₀_inv : ‖p₀ * aInv - 1‖ < 1 := by
    have hmul : p₀ * aInv - 1 = (p₀ - a) * aInv := by
      rw [sub_mul, show a * aInv = 1 from au.mul_inv]
    rw [hmul]
    calc ‖(p₀ - a) * aInv‖ ≤ ‖p₀ - a‖ * ‖aInv‖ := AddLpOneAlgebra.norm_mul_le _ _
      _ ≤ ε * ‖aInv‖ := mul_le_mul_of_nonneg_right hp₀_dist.le (norm_nonneg _)
      _ ≤ (1 / (2 * (‖aInv‖ + 1))) * ‖aInv‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = ‖aInv‖ / (2 * (‖aInv‖ + 1)) := by ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith [norm_nonneg aInv]
  let Φ : ℝ → AddLpOneAlgebra G := fun t ↦ (1 - t : ℂ) • 1 + (t : ℂ) • (p₀ * aInv)
  have hΦ_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (Φ t) := fun t ht ↦
    isUnit_of_norm_sub_one_lt_one_alg <| by
      dsimp only [Φ]
      have heq : ((1 - t : ℂ) • (1 : AddLpOneAlgebra G) + (t : ℂ) • (p₀ * aInv)) - 1 =
          (t : ℂ) • (p₀ * aInv - 1) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp₀_inv
  let AlgebraQ : Algebra ℚ (AddLpOneAlgebra G) := Algebra.restrictScalars ℚ ℂ _
  let ScalarQ : IsScalarTower ℚ ℂ (AddLpOneAlgebra G) := IsScalarTower.restrictScalars ℚ ℂ _
  let NormedQ : NormedAlgebra ℚ (AddLpOneAlgebra G) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hΦ1 := NormedSpace.mem_range_exp_of_isPreconnected (convex_Icc (0 : ℝ) 1).isPreconnected
    ((continuous_const.sub continuous_ofReal).smul continuous_const |>.add
      (continuous_ofReal.smul continuous_const)).continuousOn
    hΦ_unit (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
    ⟨0, by simp [NormedSpace.exp_zero]⟩
  have hΦ1' : p₀ * aInv ∈ Set.range (NormedSpace.exp :
      AddLpOneAlgebra G → AddLpOneAlgebra G) := by simpa [Φ] using hΦ1
  obtain ⟨c, hc⟩ := hΦ1'
  have ha_p₀ : a = p₀ * NormedSpace.exp (-c) := by
    have h1 : p₀ = NormedSpace.exp c * a := by
      calc p₀ = p₀ * (aInv * a) := by rw [show aInv * a = 1 from au.inv_mul, mul_one]
        _ = (p₀ * aInv) * a := by rw [mul_assoc]
        _ = NormedSpace.exp c * a := by rw [hc]
    calc a = (NormedSpace.exp (-c) * NormedSpace.exp c) * a := by
          rw [← NormedSpace.exp_add_of_commute (Commute.all (-c) c), neg_add_cancel,
            NormedSpace.exp_zero, one_mul]
      _ = NormedSpace.exp (-c) * (NormedSpace.exp c * a) := by rw [mul_assoc]
      _ = p₀ * NormedSpace.exp (-c) := by rw [← h1, mul_comm]
  let S₀ : Finset ℝ := F₀.image Subtype.val
  let K : Submodule ℤ ℝ := Submodule.span ℤ (S₀ : Set ℝ)
  have hK_fin : Module.Finite ℤ K := Module.Finite.span_of_finite ℤ S₀.finite_toSet
  have hK_tf : Module.IsTorsionFree ℤ K := ⟨fun _ hr _ _ hxy ↦ Subtype.ext <|
    (Module.IsTorsionFree.isSMulRegular (R := ℤ) (M := ℝ) hr) (congrArg Subtype.val hxy)⟩
  have hK_free : Module.Free ℤ K := Module.free_iff_isTorsionFree.mpr hK_tf
  let ι := Module.Free.ChooseBasisIndex ℤ K
  let bK := Module.Free.chooseBasis ℤ K
  let d : ℕ := Fintype.card ι
  let eι : ι ≃ Fin d := Fintype.equivFin ι
  let κ : (Fin d → ℤ) ≃+ K :=
    { toFun := fun v ↦ ∑ i : ι, (v (eι i)) • bK i
      invFun := fun x j ↦ bK.repr x (eι.symm j)
      left_inv := fun v ↦ funext fun j ↦ by
        dsimp only
        rw [show (∑ i : ι, v (eι i) • bK i) = ∑ i : ι, (v ∘ eι) i • bK i from rfl,
          bK.repr_sum_self]
        simp
      right_inv := fun x ↦ by
        have hx := bK.sum_repr x
        conv_rhs => rw [← hx]
        refine Finset.sum_congr (by ext i; simp) fun i _ ↦ ?_
        simp
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  have hKG : K ≤ G.toIntSubmodule := Submodule.span_le.mpr <| by
    intro x hx; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx; exact g.2
  let incl : K →+ G :=
    { toFun := fun x ↦ ⟨x.1, hKG x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let e : (Fin d → ℤ) →+ G := incl.comp κ.toAddMonoidHom
  let pZ : AddLpOneAlgebra (Fin d → ℤ) := F₀.attach.sum fun g ↦ AddLpOneAlgebra.single
    (κ.symm ⟨g.1.1, Submodule.subset_span (Finset.mem_image_of_mem _ g.2)⟩) (a.ofConv g.1)
  have hpZ_map : AddLpOneAlgebra.mapAddMonoidHom e pZ = p₀ := by
    dsimp only [pZ, p₀]
    rw [map_sum, ← F₀.sum_attach]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [AddLpOneAlgebra.mapAddMonoidHom_single]
    congr 1; apply Subtype.ext
    change (κ (κ.symm ⟨g.1.1, _⟩)).1 = g.1.1
    rw [κ.apply_symm_apply]
  have hpZ_ne : ∀ ξ : EuclideanSpace ℝ (Fin d), torusFourierEval pZ ξ ≠ 0 := fun ξ ↦ by
    let φK : Multiplicative K.toAddSubgroup →* Circle :=
      { toFun := fun x ↦ Circle.exp (inner ℝ (intVec (κ.symm ⟨x.toAdd.1, x.toAdd.2⟩)) ξ)
        map_one' := by
          change Circle.exp (inner ℝ (intVec (κ.symm (0 : K))) ξ) = 1
          rw [map_zero, intVec_zero, inner_zero_left, Circle.exp_zero]
        map_mul' := fun x y ↦ by
          have hadd : (⟨(x.toAdd + y.toAdd).1,
              K.toAddSubgroup.add_mem x.toAdd.2 y.toAdd.2⟩ : K) =
              ⟨x.toAdd.1, x.toAdd.2⟩ + ⟨y.toAdd.1, y.toAdd.2⟩ := rfl
          change Circle.exp (inner ℝ (intVec (κ.symm ⟨(x.toAdd + y.toAdd).1, _⟩)) ξ) = _
          rw [hadd, map_add, intVec_add, inner_add_left, Circle.exp_add] }
    obtain ⟨χ, hχ⟩ := BohrReal.exists_extension K.toAddSubgroup φK
    have heval_eq : bohrCharAlgHom G χ p₀ = torusFourierEval pZ ξ := by
      dsimp only [p₀, pZ]
      rw [map_sum, ← torusFourierEvalStarAlgHom_apply, map_sum, ← F₀.sum_attach]
      simp only [torusFourierEvalStarAlgHom_apply]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [bohrCharAlgHom_single, torusFourierEval_single]
      have hgK : g.1.1 ∈ K.toAddSubgroup :=
        Submodule.subset_span (Finset.mem_image_of_mem _ g.2)
      rw [hχ g.1.1 hgK]
      change _ * (Circle.exp (inner ℝ (intVec (κ.symm ⟨g.1.1, hgK⟩)) ξ) : ℂ) = _
      rw [Circle.coe_exp]
      congr 1; congr 1; ring
    have hnorm_pos : 0 < ‖bohrCharAlgHom G χ p₀‖ := by
      have hge := iInf_norm_charFun_le_norm_bohrCharFun hdisc χ
      rw [← hbohr_a χ] at hge
      have hsub : ‖bohrCharAlgHom G χ a‖ ≤
          ‖bohrCharAlgHom G χ p₀‖ + ‖bohrCharAlgHom G χ (p₀ - a)‖ := by
        calc ‖bohrCharAlgHom G χ a‖
            = ‖bohrCharAlgHom G χ p₀ - bohrCharAlgHom G χ (p₀ - a)‖ := by
                rw [← map_sub, sub_sub_cancel]
          _ ≤ ‖bohrCharAlgHom G χ p₀‖ + ‖bohrCharAlgHom G χ (p₀ - a)‖ := norm_sub_le _ _
      have hdiff : ‖bohrCharAlgHom G χ (p₀ - a)‖ ≤ ‖p₀ - a‖ :=
        norm_bohrCharAlgHom_le G χ (p₀ - a)
      have hlt : ‖p₀ - a‖ < μ₀ / 2 := hp₀_dist.trans_le (min_le_left _ _)
      change μ₀ ≤ ‖bohrCharAlgHom G χ a‖ at hge
      linarith
    rw [← heval_eq]
    exact norm_pos_iff.mp hnorm_pos
  let k := torusWinding pZ
  obtain ⟨aZ, haZ, -⟩ := exists_eq_single_mul_exp_of_forall_torusFourierEval_ne_zero hpZ_ne
  let γ₀ : G := e k
  let b₁ : AddLpOneAlgebra G := AddLpOneAlgebra.mapAddMonoidHom e aZ - c
  have ha_exp : a = AddLpOneAlgebra.single γ₀ 1 * NormedSpace.exp b₁ := by
    have hp₀_exp : p₀ = AddLpOneAlgebra.single γ₀ 1 *
        NormedSpace.exp (AddLpOneAlgebra.mapAddMonoidHom e aZ) := by
      calc p₀ = AddLpOneAlgebra.mapAddMonoidHom e pZ := hpZ_map.symm
        _ = AddLpOneAlgebra.mapAddMonoidHom e (AddLpOneAlgebra.single k 1) *
              AddLpOneAlgebra.mapAddMonoidHom e (NormedSpace.exp aZ) := by rw [haZ, map_mul]
        _ = AddLpOneAlgebra.single γ₀ 1 *
              NormedSpace.exp (AddLpOneAlgebra.mapAddMonoidHom e aZ) := by
            rw [AddLpOneAlgebra.mapAddMonoidHom_single, AddLpOneAlgebra.mapAddMonoidHom_exp]
    calc a = p₀ * NormedSpace.exp (-c) := ha_p₀
      _ = AddLpOneAlgebra.single γ₀ 1 *
            (NormedSpace.exp (AddLpOneAlgebra.mapAddMonoidHom e aZ) * NormedSpace.exp (-c)) := by
          rw [hp₀_exp, mul_assoc]
      _ = AddLpOneAlgebra.single γ₀ 1 * NormedSpace.exp b₁ := by
          rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), ← sub_eq_add_neg]
  have hbohr_eq (χ : BohrReal) :
      bohrCharAlgHom G χ a =
        (χ γ₀.1 : ℂ) * Complex.exp (bohrCharAlgHom G χ b₁) := by
    conv_lhs => rw [ha_exp]
    rw [map_mul, bohrCharAlgHom_single, one_mul,
      NormedSpace.map_exp (bohrCharAlgHom G χ)
        (AddMonoidHomClass.continuous_of_bound (bohrCharAlgHom G χ).toAddMonoidHom 1
          (fun x ↦ (norm_bohrCharAlgHom_le G χ x).trans_eq (one_mul _).symm)) b₁,
      ← Complex.exp_eq_exp_ℂ]
  have hsum_im : Summable fun g : G ↦ |(b₁.ofConv g).im| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun g ↦ Complex.abs_im_le_norm (b₁.ofConv g)) b₁.summable_norm_ofConv
  have him0 : ∀ g₀ : G, g₀ ≠ 0 → (b₁.ofConv g₀).im = 0 := by
    let ψ : ℝ → ℂ := fun t ↦
      ∑' g : G, ((b₁.ofConv g).im : ℂ) * Complex.exp (((t * g.1 : ℝ) : ℂ) * Complex.I)
    have hψ_cont : Continuous ψ := continuous_tsum
      (fun g ↦ continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)))
      hsum_im (fun g t ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hψ_exp (t : ℝ) : Complex.exp (2 * Complex.I * ψ t) = 1 := by
      let χ : BohrReal := (BohrReal.realToBohr (t / (2 * Real.pi)))⁻¹
      have hχ_inv : χ⁻¹ = BohrReal.realToBohr (t / (2 * Real.pi)) := inv_inv _
      have hinv : bohrCharAlgHom G χ⁻¹ a = star (bohrCharAlgHom G χ a) := by
        rw [hbohr_a, hbohr_a, bohrCharFun_inv]
      rw [hbohr_eq χ⁻¹, hbohr_eq χ, star_mul, Complex.star_def, ← Complex.exp_conj] at hinv
      have hunit : (χ⁻¹ γ₀.1 : ℂ) = starRingEnd ℂ (χ γ₀.1 : ℂ) := by
        rw [BohrReal.inv_apply, Circle.coe_inv_eq_conj]
      have hne0 : (χ⁻¹ γ₀.1 : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have hexp_eq : Complex.exp (bohrCharAlgHom G χ⁻¹ b₁) =
          Complex.exp (star (bohrCharAlgHom G χ b₁)) := by
        rw [← hunit, mul_comm (Complex.exp _)] at hinv
        rw [Complex.star_def]
        exact mul_left_cancel₀ hne0 hinv
      have hexp_sub : Complex.exp (bohrCharAlgHom G χ⁻¹ b₁ - star (bohrCharAlgHom G χ b₁)) = 1 := by
        rw [Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
      have hdiff : bohrCharAlgHom G χ⁻¹ b₁ - star (bohrCharAlgHom G χ b₁) =
          2 * Complex.I * ψ t := by
        have hs1 : Summable fun g : G ↦ b₁.ofConv g * (χ⁻¹ g.1 : ℂ) := by
          refine Summable.of_norm_bounded b₁.summable_norm_ofConv fun g ↦ ?_
          rw [norm_mul, Circle.norm_coe, mul_one]
        have hs2 : Summable fun g : G ↦ star (b₁.ofConv g) * (χ⁻¹ g.1 : ℂ) := by
          refine Summable.of_norm_bounded b₁.summable_norm_ofConv fun g ↦ ?_
          rw [norm_mul, Circle.norm_coe, mul_one, norm_star]
        rw [bohrCharAlgHom_apply, bohrCharAlgHom_apply, Complex.star_def, Complex.conj_tsum]
        have hconj_eq : (∑' g : G, starRingEnd ℂ (b₁.ofConv g * (χ g.1 : ℂ))) =
            ∑' g : G, star (b₁.ofConv g) * (χ⁻¹ g.1 : ℂ) := by
          refine tsum_congr fun g ↦ ?_
          rw [map_mul]
          refine congrArg₂ (· * ·) (congrFun Complex.star_def _).symm ?_
          rw [← Circle.coe_inv_eq_conj, ← BohrReal.inv_apply]
        rw [hconj_eq, ← hs1.tsum_sub hs2]
        dsimp only [ψ]
        rw [← tsum_mul_left]
        refine tsum_congr fun g ↦ ?_
        have hχg : (χ⁻¹ g.1 : ℂ) = Complex.exp (((t * g.1 : ℝ) : ℂ) * Complex.I) := by
          rw [hχ_inv, BohrReal.realToBohr_apply, Real.fourierChar_apply]
          push_cast
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp [hpi]
        have hzim (z : ℂ) : z - star z = 2 * Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> [simp; (simp; ring)]
        rw [← hχg, ← sub_mul, hzim, mul_assoc]
      rwa [← hdiff]
    have hψ_const : ∀ t : ℝ, ψ t = ψ 0 := by
      have hre_int : ∀ t : ℝ, ∃ m : ℤ, (ψ t).re = (m : ℝ) * Real.pi ∧ (ψ t).im = 0 := fun t ↦ by
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hψ_exp t)
        have hpsi : ψ t = (m : ℂ) * (Real.pi : ℂ) := by
          have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
          apply mul_left_cancel₀ h2I
          linear_combination hm
        exact ⟨m, by simp [hpsi], by simp [hpsi]⟩
      have hre_const : ∀ t : ℝ, (ψ t).re = (ψ 0).re := fun t ↦ by
        by_contra hne
        obtain ⟨m₀, hm₀, _⟩ := hre_int 0
        obtain ⟨mt, hmt, _⟩ := hre_int t
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm_lt : mt < m₀ := by
            by_contra hge; push Not at hge
            have : (m₀ : ℝ) * Real.pi ≤ (mt : ℝ) * Real.pi :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
            linarith
          have hmem : (ψ 0).re - Real.pi / 2 ∈ Set.Icc (ψ t).re (ψ 0).re := by
            have : (mt : ℝ) + 1 ≤ m₀ := by exact_mod_cast (by omega : mt + 1 ≤ m₀)
            have hstep : (mt : ℝ) * Real.pi + Real.pi ≤ (m₀ : ℝ) * Real.pi := by
              nlinarith [Real.pi_pos]
            constructor <;> linarith [Real.pi_pos]
          obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t)
            (Complex.continuous_re.comp hψ_cont).continuousOn (Set.Icc_subset_uIcc' hmem)
          obtain ⟨ms, hms, _⟩ := hre_int s
          have hdiff : ((ms - m₀ : ℤ) : ℝ) * Real.pi = -(Real.pi / 2) := by
            change (ψ s).re = (ψ 0).re - Real.pi / 2 at hs
            push_cast; linarith
          have hhalf : ((ms - m₀ : ℤ) : ℝ) = -(1 / 2 : ℝ) := by
            apply mul_right_cancel₀ Real.pi_pos.ne'; linarith
          have h2 : 2 * (ms - m₀) = -1 := by
            exact_mod_cast (by linarith : (2 * (ms - m₀ : ℤ) : ℝ) = -1)
          omega
        · have hm_lt : m₀ < mt := by
            by_contra hge; push Not at hge
            have : (mt : ℝ) * Real.pi ≤ (m₀ : ℝ) * Real.pi :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
            linarith
          have hmem : (ψ 0).re + Real.pi / 2 ∈ Set.Icc (ψ 0).re (ψ t).re := by
            have : (m₀ : ℝ) + 1 ≤ mt := by exact_mod_cast (by omega : m₀ + 1 ≤ mt)
            have hstep : (m₀ : ℝ) * Real.pi + Real.pi ≤ (mt : ℝ) * Real.pi := by
              nlinarith [Real.pi_pos]
            constructor <;> linarith [Real.pi_pos]
          obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t)
            (Complex.continuous_re.comp hψ_cont).continuousOn (Set.Icc_subset_uIcc hmem)
          obtain ⟨ms, hms, _⟩ := hre_int s
          have hdiff : ((ms - m₀ : ℤ) : ℝ) * Real.pi = Real.pi / 2 := by
            change (ψ s).re = (ψ 0).re + Real.pi / 2 at hs
            push_cast; linarith
          have hhalf : ((ms - m₀ : ℤ) : ℝ) = 1 / 2 := by
            apply mul_right_cancel₀ Real.pi_pos.ne'; linarith
          have h2 : 2 * (ms - m₀) = 1 := by
            exact_mod_cast (by linarith : (2 * (ms - m₀ : ℤ) : ℝ) = 1)
          omega
      intro t
      exact Complex.ext (hre_const t)
        ((hre_int t).choose_spec.2.trans (hre_int 0).choose_spec.2.symm)
    intro g₀ hg₀
    have hg₀_ne : g₀.1 ≠ 0 := fun h ↦ hg₀ (Subtype.ext h)
    have htend_lhs : Tendsto (fun T : ℝ ↦ ((2 * T : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, ψ t * Complex.exp (((t * (-g₀.1) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have heq (T : ℝ) : ((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, ψ t * Complex.exp (((t * (-g₀.1) : ℝ) : ℂ) * Complex.I) =
          ψ 0 * (((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ t in (-T)..T, Complex.exp (((t * (-g₀.1) : ℝ) : ℂ) * Complex.I)) := by
        simp_rw [hψ_const]
        rw [intervalIntegral.integral_const_mul]; ring
      simp_rw [heq]
      have h0 := (tendsto_cesaro_exp_mul_I (-g₀.1)).const_mul (ψ 0)
      simpa [neg_eq_zero.not.mpr hg₀_ne] using h0
    let F_term : G → ℝ → ℂ := fun g t ↦
      ((b₁.ofConv g).im : ℂ) * Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)
    have hint_eq (T : ℝ) (hT : 0 < T) :
        ((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ t in (-T)..T, ψ t * Complex.exp (((t * (-g₀.1) : ℝ) : ℂ) * Complex.I) =
          ∑' g : G, ((b₁.ofConv g).im : ℂ) * (((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)) := by
      have hfun (t : ℝ) : ψ t * Complex.exp (((t * (-g₀.1) : ℝ) : ℂ) * Complex.I) =
          ∑' g : G, F_term g t := by
        dsimp only [ψ, F_term]
        rw [← tsum_mul_right]
        refine tsum_congr fun g ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hfun]
      have : Countable G := countable_closure_positiveSingletons μ
      let νT : Measure ℝ := volume.restrict (Set.Ioc (-T) T)
      have hνT_fin : IsFiniteMeasure νT := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hF_int (g : G) : Integrable (F_term g) νT :=
        Integrable.of_bound (by fun_prop) |(b₁.ofConv g).im| (ae_of_all _ fun t ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_exp_ofReal_mul_I, mul_one])
      have hF_sum : Summable fun g : G ↦ ∫ t, ‖F_term g t‖ ∂νT := by
        have hnorm_eq (g : G) : ∫ t, ‖F_term g t‖ ∂νT = |(b₁.ofConv g).im| * (2 * T) := by
          have hconst' : (fun t : ℝ ↦ ‖F_term g t‖) = fun _ ↦ |(b₁.ofConv g).im| :=
            funext fun t ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_exp_ofReal_mul_I, mul_one]
          rw [hconst', integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), mul_comm]; congr 1; ring
        simp_rw [hnorm_eq]
        exact hsum_im.mul_right (2 * T)
      rw [intervalIntegral.integral_of_le (by linarith)]
      change ((2 * T : ℝ) : ℂ)⁻¹ * (∫ t, ∑' g : G, F_term g t ∂νT) = _
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
      refine tsum_congr fun g ↦ ?_
      have hI : ∫ t, F_term g t ∂νT = ((b₁.ofConv g).im : ℂ) *
          ∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
          ← intervalIntegral.integral_const_mul]
      rw [hI]; ring
    have htend_rhs : Tendsto (fun T : ℝ ↦ ∑' g : G, ((b₁.ofConv g).im : ℂ) *
        (((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 ((b₁.ofConv g₀).im : ℂ)) := by
      have hlim : Tendsto (fun T : ℝ ↦ ∑' g : G, ((b₁.ofConv g).im : ℂ) *
          (((2 * T : ℝ) : ℂ)⁻¹ *
            ∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 (∑' g : G, ((b₁.ofConv g).im : ℂ) *
            (if g.1 - g₀.1 = 0 then (1 : ℂ) else 0))) := by
        refine tendsto_tsum_of_dominated_convergence hsum_im
          (fun g ↦ (tendsto_cesaro_exp_mul_I (g.1 - g₀.1)).const_mul _) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT g
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * T)]
        have hint_bd :
            ‖∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)‖ ≤
              2 * T := by
          calc ‖∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)‖
              ≤ 1 * |T - -T| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
                  (Complex.norm_exp_ofReal_mul_I _).le
            _ = 2 * T := by
                rw [one_mul, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
        calc |(b₁.ofConv g).im| * ((2 * T)⁻¹ *
                ‖∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)‖)
            ≤ |(b₁.ofConv g).im| * ((2 * T)⁻¹ * (2 * T)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hint_bd (by positivity)) (abs_nonneg _)
          _ = |(b₁.ofConv g).im| := by field_simp [hT.ne']
      have hsum_eq :
          ∑' g : G, ((b₁.ofConv g).im : ℂ) * (if g.1 - g₀.1 = 0 then (1 : ℂ) else 0) =
            ((b₁.ofConv g₀).im : ℂ) := by
        rw [tsum_eq_single g₀ (fun g hg ↦ by
          have hne : g.1 - g₀.1 ≠ 0 := fun h ↦ hg (Subtype.ext (sub_eq_zero.mp h))
          simp [hne])]
        simp
      exact hsum_eq ▸ hlim
    have htend_lhs' : Tendsto (fun T : ℝ ↦ ∑' g : G, ((b₁.ofConv g).im : ℂ) *
        (((2 * T : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, Complex.exp (((t * (g.1 - g₀.1) : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 0) :=
      htend_lhs.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ hint_eq T hT)
    have heq0 : ((b₁.ofConv g₀).im : ℂ) = 0 := tendsto_nhds_unique htend_rhs htend_lhs'
    exact Complex.ofReal_eq_zero.mp heq0
  let lam : ℝ → ℝ := fun u ↦ if h : u ∈ (G : Set ℝ) \ {0} then (b₁.ofConv ⟨u, h.1⟩).re else 0
  have hsupp : ∀ u ∉ (G : Set ℝ) \ {0}, lam u = 0 :=
    fun u hu ↦ dite_eq_right_of_eq_false (eq_false hu)
  have hsum_lam : Summable fun u ↦ |lam u| := by
    let fG : G → ℝ := fun g ↦ if g = 0 then 0 else |(b₁.ofConv g).re|
    have hfG : Summable fG := by
      refine Summable.of_nonneg_of_le (fun g ↦ by dsimp [fG]; split_ifs <;> positivity)
        (fun g ↦ ?_) b₁.summable_norm_ofConv
      dsimp only [fG]; split_ifs
      · exact norm_nonneg _
      · exact Complex.abs_re_le_norm _
    have hcomp : (fun g : G ↦ |lam g.1|) = fG := funext fun g ↦ by
      dsimp only [lam, fG]
      by_cases hg0 : g = 0
      · subst hg0; simp
      · have hmem : g.1 ∈ (G : Set ℝ) \ {0} := ⟨g.2, fun h ↦ hg0 (Subtype.ext h)⟩
        rw [dite_eq_left_of_eq_true (eq_true hmem), ite_eq_right_iff.mpr fun h ↦ (hg0 h).elim]
    have hind : (G : Set ℝ).indicator (fun u : ℝ ↦ |lam u|) = fun u : ℝ ↦ |lam u| :=
        funext fun u ↦ by
      by_cases hu : u ∈ (G : Set ℝ)
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, hsupp u (fun h ↦ hu h.1), abs_zero]
    rw [← hind]
    exact (summable_subtype_iff_indicator (s := (G : Set ℝ)) (f := fun u : ℝ ↦ |lam u|)).mp
      (show Summable (fun g : G ↦ |lam g.1|) from hcomp ▸ hfG)
  have hbohr_rep (χ : BohrReal) :
      bohrCharAlgHom G χ b₁ = b₁.ofConv 0 + ∑' u : ℝ, (lam u : ℂ) * (χ u : ℂ) := by
    rw [bohrCharAlgHom_apply]
    have hsplit : (∑' g : G, b₁.ofConv g * (χ g.1 : ℂ)) =
        b₁.ofConv 0 + ∑' g : G, (if g = 0 then (0 : ℂ) else b₁.ofConv g * (χ g.1 : ℂ)) := by
      have hs : Summable fun g : G ↦ b₁.ofConv g * (χ g.1 : ℂ) := by
        refine Summable.of_norm_bounded b₁.summable_norm_ofConv fun g ↦ ?_
        rw [norm_mul, Circle.norm_coe, mul_one]
      rw [hs.tsum_eq_add_tsum_ite (0 : G), ZeroMemClass.coe_zero, χ.map_zero, Circle.coe_one,
        mul_one]
    rw [hsplit]; congr 1
    have hterm_g (g : G) : (if g = 0 then (0 : ℂ) else b₁.ofConv g * (χ g.1 : ℂ)) =
        (lam g.1 : ℂ) * (χ g.1 : ℂ) := by
      by_cases hg : g = 0
      · subst hg; simp [lam]
      · have hm : g.1 ∈ (G : Set ℝ) \ {0} := ⟨g.2, fun h ↦ hg (Subtype.ext h)⟩
        simp only [hg, ↓reduceIte, lam, hm, ↓reduceDIte]
        have him := him0 g hg
        conv_lhs =>
          rw [show b₁.ofConv g = ((b₁.ofConv g).re : ℂ) from Complex.ext rfl (by simpa using him)]
    simp_rw [hterm_g]
    refine tsum_subtype_eq_of_support_subset
      (f := fun u : ℝ ↦ (lam u : ℂ) * (χ u : ℂ)) (s := (G : Set ℝ)) fun u hu ↦ ?_
    by_contra hnot
    apply hu; simp [hsupp u (fun h ↦ hnot h.1)]
  have hsum_lamC : Summable fun u : ℝ ↦ (lam u : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.summable
      (Summable.of_norm_bounded hsum_lam fun u ↦ (Real.norm_eq_abs _).le)
  have h0_exp : Complex.exp (b₁.ofConv 0 + ∑' u : ℝ, (lam u : ℂ)) = 1 := by
    have h1 := hbohr_eq 1
    rw [hbohr_a 1, bohrCharFun_one hdisc, BohrReal.one_apply, Circle.coe_one, one_mul,
      hbohr_rep 1] at h1
    simpa using h1.symm
  refine ⟨γ₀.1, γ₀.2, lam, hsupp, hsum_lam, fun t ↦ ?_⟩
  let χ := BohrReal.realToBohr (t / (2 * Real.pi))
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hchar : charFun μ t = bohrCharAlgHom G χ a := by
    rw [hbohr_a χ, bohrCharFun_realToBohr hdisc, mul_div_cancel₀ _ hpi]
  rw [hchar, hbohr_eq χ, hbohr_rep χ]
  have hχ_eval (u : ℝ) : (χ u : ℂ) = Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
    rw [BohrReal.realToBohr_apply, Real.fourierChar_apply]
    push_cast; field_simp [hpi]
  simp_rw [hχ_eval]
  have hsum_t :
      Summable fun u : ℝ ↦ (lam u : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm_bounded hsum_lam fun u ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp_eq : b₁.ofConv 0 + ∑' u : ℝ, (lam u : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) =
      (b₁.ofConv 0 + ∑' u : ℝ, (lam u : ℂ)) +
        ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
    have hsub : ∑' u : ℝ, (lam u : ℂ) * Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) -
        ∑' u : ℝ, (lam u : ℂ) =
        ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [← hsum_t.tsum_sub hsum_lamC]
      refine tsum_congr fun u ↦ ?_; ring
    linear_combination hsub
  rw [hexp_eq, Complex.exp_add, h0_exp, one_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Alexeev–Khartov criterion**: a purely atomic probability measure `μ` on `ℝ` belongs to `Q`
if and only if `0 < ⨅ t : ℝ, ‖charFun μ t‖`, in which case it admits a convergent discrete Lévy
representation supported in `AddSubgroup.closure {x : ℝ | μ {x} ≠ 0}`. -/
theorem isRationallyInfinitelyDivisible_iff_discrete_levy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hdisc : IsPurelyAtomicMeasure μ) :
    (IsRationallyInfinitelyDivisible μ ↔ 0 < ⨅ t : ℝ, ‖charFun μ t‖) ∧
      (IsRationallyInfinitelyDivisible μ →
        ∃ γ₀ ∈ AddSubgroup.closure {x : ℝ | μ {x} ≠ 0},
          ∃ lam : ℝ → ℝ,
            (∀ u ∉ (AddSubgroup.closure {x : ℝ | μ {x} ≠ 0} : Set ℝ) \ {0}, lam u = 0) ∧
            Summable (fun u ↦ |lam u|) ∧
            ∀ t : ℝ, charFun μ t = Complex.exp ((γ₀ : ℂ) * (t : ℂ) * Complex.I +
              ∑' u : ℝ, (lam u : ℂ) * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) - 1))) := by
  have hrep : 0 < ⨅ t : ℝ, ‖charFun μ t‖ → IsRationallyInfinitelyDivisible μ := fun hinf ↦ by
    obtain ⟨γ₀, _, lam, hsupp, hsum, hcf⟩ := discrete_levy_of_iInf_pos hdisc hinf
    exact isRationallyInfinitelyDivisible_of_discrete_levy γ₀ lam
      (hsupp 0 (fun h ↦ h.2 rfl)) hsum hcf
  have hiff : IsRationallyInfinitelyDivisible μ ↔ 0 < ⨅ t : ℝ, ‖charFun μ t‖ :=
    ⟨iInf_norm_charFun_pos_of_isRationallyInfinitelyDivisible hdisc, hrep⟩
  exact ⟨hiff, fun hQ ↦ discrete_levy_of_iInf_pos hdisc (hiff.mp hQ)⟩

end AlexeevKhartov

/-! ### 3. Bohr almost-periodic recurrence and second-difference lower bound -/

section BohrRecurrenceAndLowerBound

/-- Any open neighborhood in `BohrReal` is visited arbitrarily far to the right by
`BohrReal.realToBohr`. -/
theorem exists_gt_realToBohr_mem (χ : BohrReal) {U : Set BohrReal} (hUo : IsOpen U)
    (hUχ : χ ∈ U) (R : ℝ) : ∃ t > R, BohrReal.realToBohr t ∈ U := by
  obtain ⟨t₀, ht₀⟩ := BohrReal.denseRange_realToBohr.exists_mem_open hUo ⟨χ, hUχ⟩
  let V : Set BohrReal := {ψ : BohrReal | ψ * BohrReal.realToBohr t₀ ∈ U}
  have hVo : IsOpen V := hUo.preimage (continuous_id.mul continuous_const)
  have hV1 : (1 : BohrReal) ∈ V := by simpa [V] using ht₀
  obtain ⟨W₀, hW₀o, hW₀1, hW₀mul⟩ := exists_open_nhds_one_mul_subset (hVo.mem_nhds hV1)
  let W : Set BohrReal := W₀ ∩ (Inv.inv ⁻¹' W₀)
  have hWo : IsOpen W := hW₀o.inter (hW₀o.preimage continuous_inv)
  have hW1 : (1 : BohrReal) ∈ W := ⟨hW₀1, by simpa using hW₀1⟩
  let cover : BohrReal → Set BohrReal := fun ψ ↦ (fun y ↦ ψ * y) '' W
  have hcov_open (ψ : BohrReal) : IsOpen (cover ψ) :=
    (Homeomorph.mulLeft ψ).isOpenMap W hWo
  have hcov_univ : Set.univ ⊆ ⋃ ψ : BohrReal, cover ψ := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, 1, hW1, mul_one y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover cover hcov_open hcov_univ
  let step : ℝ := max 0 (R - t₀) + 1
  have hstep : 0 < step := by positivity
  let idx : Fin (s.card + 1) → s := fun n ↦
    let hn : BohrReal.realToBohr ((n.1 : ℝ) * step) ∈ ⋃ ψ ∈ s, cover ψ := hs (Set.mem_univ _)
    ⟨(Set.mem_iUnion₂.mp hn).choose, (Set.mem_iUnion₂.mp hn).choose_spec.1⟩
  have hlt : Fintype.card s < Fintype.card (Fin (s.card + 1)) := by simp
  obtain ⟨m, n, hmn, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have hm_mem : BohrReal.realToBohr ((m.1 : ℝ) * step) ∈ cover (idx m).1 :=
    (Set.mem_iUnion₂.mp (hs (Set.mem_univ _))).choose_spec.2
  have hn_mem : BohrReal.realToBohr ((n.1 : ℝ) * step) ∈ cover (idx n).1 :=
    (Set.mem_iUnion₂.mp (hs (Set.mem_univ _))).choose_spec.2
  rw [← hidx] at hn_mem
  have hpair (a b : ℕ) (hab : a < b)
      (ha : BohrReal.realToBohr ((a : ℝ) * step) ∈ cover (idx m).1)
      (hb : BohrReal.realToBohr ((b : ℝ) * step) ∈ cover (idx m).1) :
      ∃ t > R, BohrReal.realToBohr t ∈ U := by
    rcases ha with ⟨wa, hwa, hwa_eq⟩
    rcases hb with ⟨wb, hwb, hwb_eq⟩
    let s' : ℝ := ((b - a : ℕ) : ℝ) * step
    have hs'_gt : R - t₀ < s' := by
      have hba : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a)
      calc R - t₀ ≤ max 0 (R - t₀) := le_max_right _ _
        _ < step := lt_add_one _
        _ = 1 * step := (one_mul step).symm
        _ ≤ s' := mul_le_mul_of_nonneg_right hba hstep.le
    have hbohr_s' : BohrReal.realToBohr s' = wb * wa⁻¹ := by
      have hs'_eq : s' = (b : ℝ) * step + -((a : ℝ) * step) := by
        dsimp [s']; rw [Nat.cast_sub hab.le]; ring
      rw [hs'_eq, BohrReal.realToBohr_add, BohrReal.realToBohr_neg, ← hwb_eq, ← hwa_eq]
      rw [mul_inv, mul_comm (idx m).1⁻¹ wa⁻¹, ← mul_assoc, mul_assoc (idx m).1 wb _,
        mul_inv_cancel_comm]
    have hs'_V : BohrReal.realToBohr s' ∈ V := by
      rw [hbohr_s']
      exact hW₀mul ⟨wb, hwb.1, wa⁻¹, hwa.2, rfl⟩
    refine ⟨s' + t₀, by linarith, ?_⟩
    rw [BohrReal.realToBohr_add]
    exact hs'_V
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hpair m.1 n.1 hlt hm_mem hn_mem
  · exact hpair n.1 m.1 hgt hn_mem hm_mem

/-- **Bohr almost-periodic recurrence for purely atomic characteristic functions**: for any finite
purely atomic measure `μd` on `ℝ`, any reference point `t₀ : ℝ`, any finite set of shifts `S`,
any `ε > 0`, and any `R : ℝ`, there exists `t > R` such that
`‖charFun μd (t + s) - charFun μd (t₀ + s)‖ < ε` for all `s ∈ S`. -/
theorem exists_near_charFun_of_isPurelyAtomicMeasure {μd : Measure ℝ} [IsFiniteMeasure μd]
    (hdisc : IsPurelyAtomicMeasure μd) (S : Finset ℝ) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ t > R, ∀ s ∈ S, ‖charFun μd (t + s) - charFun μd (t₀ + s)‖ < ε := by
  let hpi : ℝ := 2 * Real.pi
  have hhpi : 0 < hpi := by positivity
  let U : Set BohrReal :=
    ⋂ s ∈ S, {χ : BohrReal | ‖bohrCharFun μd (χ * BohrReal.realToBohr (s / hpi)) -
      charFun μd (t₀ + s)‖ < ε}
  have hUo : IsOpen U := isOpen_biInter_finset fun s _ ↦ isOpen_lt
    ((continuous_bohrCharFun hdisc).comp (continuous_id.mul continuous_const) |>.sub
      continuous_const |>.norm) continuous_const
  have hUmem : BohrReal.realToBohr (t₀ / hpi) ∈ U := by
    rw [Set.mem_iInter₂]; intro s _
    change ‖bohrCharFun μd (BohrReal.realToBohr (t₀ / hpi) * BohrReal.realToBohr (s / hpi)) -
      charFun μd (t₀ + s)‖ < ε
    rw [← BohrReal.realToBohr_add, bohrCharFun_realToBohr hdisc,
      show hpi * (t₀ / hpi + s / hpi) = t₀ + s by field_simp [hhpi.ne']]
    simpa using hε
  obtain ⟨q, hq_gt, hq_mem⟩ := exists_gt_realToBohr_mem (BohrReal.realToBohr (t₀ / hpi))
    hUo hUmem (R / hpi)
  refine ⟨hpi * q, by rw [← mul_div_cancel₀ R hhpi.ne']; exact mul_lt_mul_of_pos_left hq_gt hhpi,
    fun s hs ↦ ?_⟩
  have hqs := Set.mem_iInter₂.mp hq_mem s hs
  change ‖bohrCharFun μd (BohrReal.realToBohr q * BohrReal.realToBohr (s / hpi)) -
    charFun μd (t₀ + s)‖ < ε at hqs
  rwa [← BohrReal.realToBohr_add, bohrCharFun_realToBohr hdisc,
    show hpi * (q + s / hpi) = hpi * q + s by field_simp [hhpi.ne']] at hqs

/-- **Lower second-difference ratio bound for `Q`**: if `μ ∈ Q` and `τ : ℝ`, there exists `c > 0`
such that `c ≤ ‖charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2‖` for all `t : ℝ`. -/
theorem exists_pos_le_norm_charFun_sub_mul_add_div_sq {μ : Measure ℝ}
    (hμ : IsRationallyInfinitelyDivisible μ) (τ : ℝ) :
    ∃ c > 0, ∀ t : ℝ,
      c ≤ ‖charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2‖ := by
  obtain ⟨-, γ, σSq, hσ, νp, νm, hνp, hνm, hcf⟩ :=
    (isRationallyInfinitelyDivisible_iff_levyExponent1D μ).mp hμ
  let M : ℝ := max 4 (τ ^ 2)
  have hM : 0 ≤ M := by positivity
  let R : ℝ := σSq * τ ^ 2 + M * ((∫ x : ℝ, min (1 : ℝ) (x ^ 2) ∂νp) +
    ∫ x : ℝ, min (1 : ℝ) (x ^ 2) ∂νm)
  refine ⟨Real.exp (-R), Real.exp_pos (-R), fun t ↦ ?_⟩
  let E : ℝ → ℂ := levyExponent1D (γ : ℂ) (σSq : ℂ) νp νm 0 0
  have hratio : charFun μ (t - τ) * charFun μ (t + τ) / (charFun μ t) ^ 2 =
      Complex.exp (E (t + τ) - 2 * E t + E (t - τ)) := by
    rw [hcf (t - τ), hcf (t + τ), hcf t, ← Complex.exp_add, ← Complex.exp_nat_mul,
      ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hker_id (x : ℝ) :
      levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x =
        Complex.exp (((t + τ : ℝ) * x : ℂ) * Complex.I) -
          2 * Complex.exp (((t : ℝ) * x : ℂ) * Complex.I) +
          Complex.exp (((t - τ : ℝ) * x : ℂ) * Complex.I) := by
    rw [levyKernel1D_def, levyKernel1D_def, levyKernel1D_def]; push_cast; ring
  have hker_bd (x : ℝ) :
      ‖levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x‖ ≤
        M * min (1 : ℝ) (x ^ 2) := by
    rw [hker_id x]
    have hfac : Complex.exp (((t + τ : ℝ) * x : ℂ) * Complex.I) -
          2 * Complex.exp (((t : ℝ) * x : ℂ) * Complex.I) +
          Complex.exp (((t - τ : ℝ) * x : ℂ) * Complex.I) =
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((τ * x : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-(τ * x) : ℝ) : ℂ) * Complex.I) - 2) := by
      rw [mul_sub, mul_add, ← Complex.exp_add, ← Complex.exp_add]
      push_cast; ring_nf
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcos : Complex.exp (((τ * x : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-(τ * x) : ℝ) : ℂ) * Complex.I) - 2 =
        ((2 * Real.cos (τ * x) - 2 : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hcos, Complex.norm_real, Real.norm_eq_abs,
      show |2 * Real.cos (τ * x) - 2| = 2 * (1 - Real.cos (τ * x)) by
        rw [← abs_neg, show -(2 * Real.cos (τ * x) - 2) = 2 * (1 - Real.cos (τ * x)) by ring]
        exact abs_of_nonneg (by linarith [Real.cos_le_one (τ * x)])]
    rcases le_or_gt (x ^ 2) 1 with hx1 | hx1
    · rw [min_eq_right hx1]
      have hsin : 1 - Real.cos (τ * x) = 2 * Real.sin (τ * x / 2) ^ 2 := by
        have := Real.cos_sq_add_sin_sq (τ * x / 2)
        have h2 := Real.cos_two_mul (τ * x / 2)
        rw [show 2 * (τ * x / 2) = τ * x by ring] at h2
        linarith
      have hle_sin : |Real.sin (τ * x / 2)| ≤ |τ * x / 2| := Real.abs_sin_le_abs
      have hsq_sin : Real.sin (τ * x / 2) ^ 2 ≤ (τ * x / 2) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle_sin 2
      calc 2 * (1 - Real.cos (τ * x)) = 4 * Real.sin (τ * x / 2) ^ 2 := by linarith
        _ ≤ 4 * (τ * x / 2) ^ 2 := by linarith
        _ = τ ^ 2 * x ^ 2 := by ring
        _ ≤ M * x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · rw [min_eq_left hx1.le]
      calc 2 * (1 - Real.cos (τ * x)) ≤ 2 * (1 - (-1)) := by linarith [Real.neg_one_le_cos (τ * x)]
        _ = 4 := by norm_num
        _ ≤ M * 1 := by rw [mul_one]; exact le_max_left _ _
  have hint_bd {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
      ‖∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x) ∂ν‖ ≤
        M * ∫ x : ℝ, min (1 : ℝ) (x ^ 2) ∂ν := by
    have hi1 := integrable_levyKernel1D hν (t + τ)
    have hi2 := (integrable_levyKernel1D hν t).const_mul 2
    have hi3 := integrable_levyKernel1D hν (t - τ)
    have hmin : Integrable (fun x : ℝ ↦ min (1 : ℝ) (x ^ 2)) ν := by
      simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_min_one_norm_sq
    calc ‖∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x) ∂ν‖
        ≤ ∫ x, ‖levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * min (1 : ℝ) (x ^ 2) ∂ν :=
          integral_mono ((hi1.sub hi2).add hi3).norm (hmin.const_mul M) hker_bd
      _ = M * ∫ x : ℝ, min (1 : ℝ) (x ^ 2) ∂ν := integral_const_mul M _
  have hint_comb {ν : Measure ℝ} (hν : IsLevyMeasure ν) :
      ∫ x, levyKernel1D (t + τ) x ∂ν - 2 * ∫ x, levyKernel1D t x ∂ν +
          ∫ x, levyKernel1D (t - τ) x ∂ν =
        ∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x) ∂ν := by
    have hi1 := integrable_levyKernel1D hν (t + τ)
    have hi2 := (integrable_levyKernel1D hν t).const_mul 2
    have hi3 := integrable_levyKernel1D hν (t - τ)
    symm
    calc ∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x) ∂ν
        = ∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x) ∂ν +
            ∫ x, levyKernel1D (t - τ) x ∂ν := integral_add (hi1.sub hi2) hi3
      _ = (∫ x, levyKernel1D (t + τ) x ∂ν - ∫ x, 2 * levyKernel1D t x ∂ν) +
            ∫ x, levyKernel1D (t - τ) x ∂ν := by rw [integral_sub hi1 hi2]
      _ = ∫ x, levyKernel1D (t + τ) x ∂ν - 2 * ∫ x, levyKernel1D t x ∂ν +
            ∫ x, levyKernel1D (t - τ) x ∂ν := by rw [integral_const_mul]
  have hE_eq : E (t + τ) - 2 * E t + E (t - τ) =
      -((σSq : ℂ) * (τ : ℂ) ^ 2) +
        ((∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x) ∂νp) -
         (∫ x, (levyKernel1D (t + τ) x - 2 * levyKernel1D t x + levyKernel1D (t - τ) x) ∂νm)) := by
    dsimp only [E]
    simp only [levyExponent1D_def, integral_zero_measure, sub_self, mul_zero, add_zero]
    rw [← hint_comb hνp, ← hint_comb hνm]
    push_cast; ring
  have hre : -R ≤ (E (t + τ) - 2 * E t + E (t - τ)).re := by
    rw [hE_eq, Complex.add_re, Complex.neg_re, Complex.sub_re]
    have hσ_re : ((σSq : ℂ) * (τ : ℂ) ^ 2).re = σSq * τ ^ 2 := by
      rw [show (σSq : ℂ) * (τ : ℂ) ^ 2 = ((σSq * τ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hp := neg_le_of_neg_le <| (abs_le.mp ((Complex.abs_re_le_norm _).trans (hint_bd hνp))).1
    have hm := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hint_bd hνm))).2
    dsimp only [R]; rw [hσ_re]; linarith
  rw [hratio, Complex.norm_exp]
  exact Real.exp_le_exp.mpr hre

end BohrRecurrenceAndLowerBound

end ProbabilityTheory
