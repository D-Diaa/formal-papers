module

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fourier Sine Hilbert Basis of $L^2(\mathrm{timeMeasure}\ T)$ and Independent Wiener Modes

For any positive finite horizon `T : ℝ≥0` (`0 < T`), the normalized Fourier sine functions
`fourierSineMode T k s = √(2 / T) * sin ((k + 1) * π * s / T)` form a complete orthonormal
`HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))`. Pushing `timeMeasure T` forward along
`(↑) : ℝ≥0 → ℝ` to `volume.restrict (Ioc 0 (T : ℝ))` and pulling back along `Real.toNNReal`
transfers $L^2$ orthogonality to `TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`.

Transporting this Hilbert basis through the Paley–Wiener–Zygmund linear isometry
`IsPreBrownianReal.wienerIntegralL2 T` produces a sequence `hB.wienerSineMode T k` of mutually
independent standard normal $\mathcal{N}(0, 1)$ random variables under `P`, together with the
unconditionally $L^2(P)$-convergent expansion of `hB.wienerIntegralL2 T f` and Parseval's
variance identity.

## Main declarations

* `ProbabilityTheory.fourierSineMode`, `ProbabilityTheory.fourierSineMode_def`,
  `ProbabilityTheory.fourierSineMode_apply`, `ProbabilityTheory.continuous_fourierSineMode`,
  `ProbabilityTheory.memLp_fourierSineMode`, `ProbabilityTheory.fourierSineModeLp`,
  `ProbabilityTheory.fourierSineModeLp_def`, `ProbabilityTheory.coeFn_fourierSineModeLp`:
  $L^2(\mathrm{timeMeasure}\ T)$-normalized Fourier sine modes on `[0, T]`.
* `ProbabilityTheory.inner_fourierSineModeLp`: exact orthonormality of `fourierSineModeLp T`.
* `ProbabilityTheory.fourierSineHilbertBasis`, `ProbabilityTheory.fourierSineHilbertBasis_apply`,
  `ProbabilityTheory.coeFn_fourierSineHilbertBasis`,
  `ProbabilityTheory.hasSum_fourierSineHilbertBasis`: complete orthonormal
  `HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))` and unconditional `L²` basis expansion.
* `ProbabilityTheory.IsPreBrownianReal.wienerSineMode`,
  `ProbabilityTheory.IsPreBrownianReal.wienerSineMode_def`,
  `ProbabilityTheory.IsPreBrownianReal.inner_wienerSineMode`,
  `ProbabilityTheory.IsPreBrownianReal.covariance_wienerSineMode`,
  `ProbabilityTheory.IsPreBrownianReal.hasLaw_wienerSineMode`: Wiener-integral Fourier sine
  modes, orthonormality, covariance, and standard normal law `gaussianReal 0 1`.
* `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess_wienerIntegralL2`,
  `ProbabilityTheory.IsPreBrownianReal.iIndepFun_wienerIntegralL2_of_pairwise_inner_eq_zero`,
  `ProbabilityTheory.IsPreBrownianReal.iIndepFun_wienerSineMode`: joint Gaussianity of finite
  collections of Wiener integrals and mutual independence of `hB.wienerSineMode T`.
* `ProbabilityTheory.IsPreBrownianReal.hasSum_wienerIntegralL2_fourierSine`,
  `ProbabilityTheory.IsPreBrownianReal.hasSum_sq_inner_eq_variance_wienerIntegralL2`:
  unconditional $L^2(P)$ Fourier–Wiener series expansion and Parseval variance identity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Real

namespace ProbabilityTheory

/-! ### Measure-preserving correspondence between `timeMeasure T` and `Ioc 0 (T : ℝ)` -/

section TimeMeasureBridge

private lemma map_timeMeasure_coe (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun u hu ↦ mem_Ici.mpr hu.1.le
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]

private lemma measurePreserving_coe_timeMeasure (T : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Ioc (0 : ℝ) T)) :=
  ⟨NNReal.continuous_coe.measurable, map_timeMeasure_coe T⟩

private lemma measurePreserving_toNNReal_volume_Ioc (T : ℝ≥0) :
    MeasurePreserving Real.toNNReal (volume.restrict (Ioc (0 : ℝ) T)) (timeMeasure T) := by
  refine ⟨continuous_real_toNNReal.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_real_toNNReal.measurable hs,
    Measure.restrict_apply (continuous_real_toNNReal.measurable hs),
    timeMeasure_apply T hs]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_image]
  constructor
  · rintro ⟨hu_s, hu_pos, hu_le⟩
    refine ⟨u.toNNReal, ⟨hu_s, Real.toNNReal_pos.mpr hu_pos, ?_⟩, Real.coe_toNNReal u hu_pos.le⟩
    exact Real.toNNReal_le_iff_le_coe.mpr hu_le
  · rintro ⟨x, ⟨hx_s, hx_pos, hx_le⟩, rfl⟩
    refine ⟨?_, by exact_mod_cast hx_pos, by exact_mod_cast hx_le⟩
    simpa [Real.toNNReal_coe] using hx_s

end TimeMeasureBridge

/-! ### Fourier sine modes and Hilbert basis of `Lp ℝ 2 (timeMeasure T)` -/

section FourierSineBasis

/-- Normalized $L^2(\mathrm{timeMeasure}\ T)$ Fourier sine mode of index `k : ℕ`, given on
`ℝ≥0` by `s ↦ √(2 / T) * sin ((k + 1) * π * s / T)`. -/
def fourierSineMode (T : ℝ≥0) (k : ℕ) (s : ℝ≥0) : ℝ :=
  Real.sqrt (2 / (T : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ))

/-- Definitional expansion of `fourierSineMode`. -/
lemma fourierSineMode_def (T : ℝ≥0) (k : ℕ) :
    fourierSineMode T k = fun s : ℝ≥0 ↦
      Real.sqrt (2 / (T : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `fourierSineMode`. -/
@[simp, grind =]
lemma fourierSineMode_apply (T : ℝ≥0) (k : ℕ) (s : ℝ≥0) :
    fourierSineMode T k s =
      Real.sqrt (2 / (T : ℝ)) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ)) :=
  (rfl)

/-- Continuity of `fourierSineMode T k` on `ℝ≥0`. -/
lemma continuous_fourierSineMode (T : ℝ≥0) (k : ℕ) : Continuous (fourierSineMode T k) := by
  rw [fourierSineMode_def]
  fun_prop

/-- Every Fourier sine mode `fourierSineMode T k` belongs to `MemLp · 2 (timeMeasure T)`. -/
lemma memLp_fourierSineMode (T : ℝ≥0) (k : ℕ) :
    MemLp (fourierSineMode T k) 2 (timeMeasure T) :=
  MemLp.of_bound (continuous_fourierSineMode T k).aestronglyMeasurable
    (Real.sqrt (2 / (T : ℝ)))
    (Eventually.of_forall fun s ↦ by
      rw [fourierSineMode_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))

/-- The `Lp ℝ 2 (timeMeasure T)` class of the Fourier sine mode `fourierSineMode T k`. -/
def fourierSineModeLp (T : ℝ≥0) (k : ℕ) : Lp ℝ 2 (timeMeasure T) :=
  (memLp_fourierSineMode T k).toLp (fourierSineMode T k)

/-- Definitional expansion of `fourierSineModeLp`. -/
lemma fourierSineModeLp_def (T : ℝ≥0) (k : ℕ) :
    fourierSineModeLp T k = (memLp_fourierSineMode T k).toLp (fourierSineMode T k) :=
  (rfl)

/-- Almost-everywhere representative of `fourierSineModeLp T k` under `timeMeasure T`. -/
lemma coeFn_fourierSineModeLp (T : ℝ≥0) (k : ℕ) :
    ⇑(fourierSineModeLp T k) =ᵐ[timeMeasure T] fourierSineMode T k :=
  (memLp_fourierSineMode T k).coeFn_toLp

/-- **Orthonormality of Fourier sine modes**: for `0 < T`,
`⟪fourierSineModeLp T j, fourierSineModeLp T k⟫_ℝ = if j = k then 1 else 0`. -/
theorem inner_fourierSineModeLp {T : ℝ≥0} (hT : 0 < T) (j k : ℕ) :
    ⟪fourierSineModeLp T j, fourierSineModeLp T k⟫_ℝ = if j = k then 1 else 0 := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [L2.inner_def]
  have hae : (fun s ↦ inner ℝ (fourierSineModeLp T j s) (fourierSineModeLp T k s)) =ᵐ[timeMeasure T]
      fun s : ℝ≥0 ↦ (2 / (T : ℝ)) *
        (Real.sin (((j : ℝ) + 1) * (Real.pi / (T : ℝ) * (s : ℝ))) *
          Real.sin (((k : ℝ) + 1) * (Real.pi / (T : ℝ) * (s : ℝ)))) := by
    filter_upwards [coeFn_fourierSineModeLp T j, coeFn_fourierSineModeLp T k] with s hj hk
    rw [RCLike.inner_apply, conj_trivial, hj, hk, fourierSineMode_apply, fourierSineMode_apply]
    have hsq : Real.sqrt (2 / (T : ℝ)) * Real.sqrt (2 / (T : ℝ)) = 2 / (T : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    push_cast
    calc
      Real.sqrt (2 / (T : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi * (s : ℝ) / (T : ℝ)) *
          (Real.sqrt (2 / (T : ℝ)) * Real.sin (((j : ℝ) + 1) * Real.pi * (s : ℝ) / (T : ℝ)))
        = (Real.sqrt (2 / (T : ℝ)) * Real.sqrt (2 / (T : ℝ))) *
            (Real.sin (((j : ℝ) + 1) * Real.pi * (s : ℝ) / (T : ℝ)) *
              Real.sin (((k : ℝ) + 1) * Real.pi * (s : ℝ) / (T : ℝ))) := by ring
      _ = (2 / (T : ℝ)) *
            (Real.sin (((j : ℝ) + 1) * (Real.pi / (T : ℝ) * (s : ℝ))) *
              Real.sin (((k : ℝ) + 1) * (Real.pi / (T : ℝ) * (s : ℝ)))) := by
          rw [hsq,
            show ((j : ℝ) + 1) * Real.pi * (s : ℝ) / (T : ℝ) =
              ((j : ℝ) + 1) * (Real.pi / (T : ℝ) * (s : ℝ)) by ring,
            show ((k : ℝ) + 1) * Real.pi * (s : ℝ) / (T : ℝ) =
              ((k : ℝ) + 1) * (Real.pi / (T : ℝ) * (s : ℝ)) by ring]
  rw [integral_congr_ae hae, integral_const_mul]
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((j : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ)
  have hcomp :
      ∫ s : ℝ≥0, g (Real.pi / (T : ℝ) * (s : ℝ)) ∂timeMeasure T =
        ∫ u in Ioc (0 : ℝ) T, g (Real.pi / (T : ℝ) * u) :=
    (measurePreserving_coe_timeMeasure T).integral_comp
      NNReal.isClosedEmbedding_coe.measurableEmbedding (fun u ↦ g (Real.pi / (T : ℝ) * u))
  change (2 / (T : ℝ)) * ∫ s : ℝ≥0, g (Real.pi / (T : ℝ) * (s : ℝ)) ∂timeMeasure T = _
  rw [hcomp, ← intervalIntegral.integral_of_le T.coe_nonneg]
  have hsub := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := (T : ℝ))
    (div_ne_zero Real.pi_ne_zero hT_pos.ne')
  rw [mul_zero, div_mul_cancel₀ _ hT_pos.ne', smul_eq_mul, inv_div] at hsub
  rw [hsub, ← mul_assoc, div_mul_div_cancel₀ hT_pos.ne']
  simpa only [g] using TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ j k

private lemma orthogonal_span_fourierSineModeLp_eq_bot {T : ℝ≥0} (hT : 0 < T) :
    (Submodule.span ℝ (Set.range (fourierSineModeLp T)))ᗮ = ⊥ := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsqrt_ne : Real.sqrt (2 / (T : ℝ)) ≠ 0 := by positivity
  rw [Submodule.eq_bot_iff]
  intro f hf
  let g : ℝ → ℝ := fun u ↦ f u.toNNReal
  have hg_memLp : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) T)) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_toNNReal_volume_Ioc T)
  have hg_orth : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..(T : ℝ), g x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / ((T : ℝ) - 0)) =
        0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hin : ⟪fourierSineModeLp T m, f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨m, rfl⟩)
    rw [L2.inner_def] at hin
    have hmul0 : Real.sqrt (2 / (T : ℝ)) *
        ∫ s : ℝ≥0, f s * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ))
          ∂timeMeasure T = 0 := by
      rw [← integral_const_mul]
      refine (integral_congr_ae ((coeFn_fourierSineModeLp T m).mono fun s hs ↦ ?_)).trans hin
      rw [RCLike.inner_apply, conj_trivial, hs, fourierSineMode_apply]
      ring
    have hs_zero :
        ∫ s : ℝ≥0, f s * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ))
          ∂timeMeasure T = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hsqrt_ne
    have hpush :
        ∫ x in Ioc (0 : ℝ) T, g x * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x / (T : ℝ)) =
          ∫ s : ℝ≥0, g (s : ℝ) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ))
            ∂timeMeasure T :=
      ((measurePreserving_coe_timeMeasure T).integral_comp
        NNReal.isClosedEmbedding_coe.measurableEmbedding
        (fun x ↦ g x * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * x / (T : ℝ)))).symm
    have hg_coe : (fun s : ℝ≥0 ↦ g (s : ℝ) *
          Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ))) =
        fun s : ℝ≥0 ↦ f s * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * (s : ℝ) / (T : ℝ)) := by
      ext s
      simp [g, Real.toNNReal_coe]
    simp only [sub_zero]
    rw [intervalIntegral.integral_of_le T.coe_nonneg, hpush, hg_coe, hs_zero]
  have hg_zero : g =ᵐ[volume.restrict (Ioc (0 : ℝ) T)] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hg_memLp.integrable one_le_two) hg_orth
  have hf_zero : ⇑f =ᵐ[timeMeasure T] (0 : Lp ℝ 2 (timeMeasure T)) := by
    have hcomp := (measurePreserving_coe_timeMeasure T).quasiMeasurePreserving.ae_eq_comp hg_zero
    filter_upwards [hcomp, Lp.coeFn_zero ℝ 2 (timeMeasure T)] with s hs1 hs2
    simp only [Function.comp_apply, g, Real.toNNReal_coe, Pi.zero_apply] at hs1
    rw [hs1, hs2, Pi.zero_apply]
  exact Lp.ext hf_zero

/-- Complete orthonormal Fourier sine `HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))` on `(0, T]`
for every positive horizon `T > 0`. -/
def fourierSineHilbertBasis (T : ℝ≥0) (hT : 0 < T) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fourierSineModeLp T)
    (orthonormal_iff_ite.mpr (inner_fourierSineModeLp hT))
    (orthogonal_span_fourierSineModeLp_eq_bot hT)

/-- Every basis element of `fourierSineHilbertBasis T hT` equals `fourierSineModeLp T k`. -/
@[simp]
lemma fourierSineHilbertBasis_apply {T : ℝ≥0} (hT : 0 < T) (k : ℕ) :
    fourierSineHilbertBasis T hT k = fourierSineModeLp T k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- Almost-everywhere representative of `fourierSineHilbertBasis T hT k` under `timeMeasure T`. -/
lemma coeFn_fourierSineHilbertBasis {T : ℝ≥0} (hT : 0 < T) (k : ℕ) :
    ⇑(fourierSineHilbertBasis T hT k) =ᵐ[timeMeasure T] fourierSineMode T k := by
  rw [fourierSineHilbertBasis_apply]
  exact coeFn_fourierSineModeLp T k

/-- Unconditional $L^2(\mathrm{timeMeasure}\ T)$ Fourier sine expansion for every
`f : Lp ℝ 2 (timeMeasure T)` when `0 < T`. -/
theorem hasSum_fourierSineHilbertBasis {T : ℝ≥0} (hT : 0 < T) (f : Lp ℝ 2 (timeMeasure T)) :
    HasSum (fun k ↦ ⟪fourierSineHilbertBasis T hT k, f⟫_ℝ • fourierSineHilbertBasis T hT k) f := by
  simpa only [HilbertBasis.repr_apply_apply] using (fourierSineHilbertBasis T hT).hasSum_repr f

end FourierSineBasis

/-! ### Independent standard Gaussian Wiener sine modes and series expansion -/

namespace IsPreBrownianReal

section WienerSineModes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The `k`-th Paley–Wiener–Zygmund Fourier sine mode of a pre-Brownian motion `B` on `(0, T]`,
defined as `hB.wienerIntegralL2 T (fourierSineModeLp T k)`. -/
def wienerSineMode (hB : IsPreBrownianReal B P) (T : ℝ≥0) (k : ℕ) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 T (fourierSineModeLp T k)

/-- Definitional expansion of `wienerSineMode`. -/
lemma wienerSineMode_def (hB : IsPreBrownianReal B P) (T : ℝ≥0) (k : ℕ) :
    hB.wienerSineMode T k = hB.wienerIntegralL2 T (fourierSineModeLp T k) :=
  (rfl)

/-- Orthonormality of the Wiener sine modes in `Lp ℝ 2 P` for `0 < T`. -/
theorem inner_wienerSineMode (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) (j k : ℕ) :
    ⟪hB.wienerSineMode T j, hB.wienerSineMode T k⟫_ℝ = if j = k then 1 else 0 := by
  rw [wienerSineMode_def, wienerSineMode_def, hB.inner_wienerIntegralL2,
    inner_fourierSineModeLp hT j k]

/-- Covariance of the Wiener sine modes under `P` for `0 < T`. -/
@[simp, grind =]
theorem covariance_wienerSineMode (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : 0 < T)
    (j k : ℕ) :
    cov[hB.wienerSineMode T j, hB.wienerSineMode T k; P] = if j = k then 1 else 0 := by
  rw [wienerSineMode_def, wienerSineMode_def, hB.covariance_wienerIntegralL2,
    inner_fourierSineModeLp hT j k]

/-- For `0 < T`, each Wiener sine mode `hB.wienerSineMode T k` has standard normal distribution
`gaussianReal 0 1` under `P`. -/
theorem hasLaw_wienerSineMode (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) (k : ℕ) :
    HasLaw (hB.wienerSineMode T k) (gaussianReal 0 1) P := by
  have hnorm_sq : ‖fourierSineModeLp T k‖₊ ^ 2 = (1 : ℝ≥0) := by
    ext
    rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq,
      inner_fourierSineModeLp hT k k]
    simp
  simpa only [wienerSineMode_def, hnorm_sq] using
    hB.hasLaw_wienerIntegralL2 T (fourierSineModeLp T k)

/-- Any indexed family of deterministic Wiener integrals
`i ↦ hB.wienerIntegralL2 T (f i)` forms a centered Gaussian process under `P`. -/
theorem isGaussianProcess_wienerIntegralL2 (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    {ι : Type*} (f : ι → Lp ℝ 2 (timeMeasure T)) :
    IsGaussianProcess (fun i ω ↦ hB.wienerIntegralL2 T (f i) ω) P where
  hasGaussianLaw I := by
    classical
    have := hB.isGaussianProcess.isProbabilityMeasure
    have haemeas : AEMeasurable
        (fun ω ↦ I.restrict (fun i ↦ hB.wienerIntegralL2 T (f i) ω)) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
    refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i (1 : ℝ))
    have hL_apply (x : I → ℝ) : L x = ∑ i : I, x i * c i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eq_mul, c]
    let h : Lp ℝ 2 (timeMeasure T) := ∑ i : I, c i • f i.1
    refine ⟨0, ‖h‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
    have hlin : hB.wienerIntegralL2 T h = ∑ i : I, c i • hB.wienerIntegralL2 T (f i.1) := by
      simp [h, map_sum, map_smul]
    have hae :
        L ∘ (fun ω ↦ I.restrict (fun i ↦ hB.wienerIntegralL2 T (f i) ω)) =ᵐ[P]
          hB.wienerIntegralL2 T h := by
      rw [hlin]
      have hcoe_sum := Lp.coeFn_finsetSum (s := (Finset.univ : Finset I))
        (fun i ↦ c i • hB.wienerIntegralL2 T (f i.1))
      have hcoe_smul : ∀ᵐ ω ∂P, ∀ i : I,
          (c i • hB.wienerIntegralL2 T (f i.1) : Lp ℝ 2 P) ω =
            c i * hB.wienerIntegralL2 T (f i.1) ω :=
        ae_all_iff.mpr fun i ↦ (Lp.coeFn_smul (c i) (hB.wienerIntegralL2 T (f i.1))).mono
          fun ω hω ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hω
      filter_upwards [hcoe_sum, hcoe_smul] with ω hsum hsmul
      simp only [Function.comp_apply, hL_apply, Finset.restrict_def]
      rw [hsum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsmul i, mul_comm]
    rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 T h).map_eq]

/-- Any pairwise orthogonal family `f : ι → Lp ℝ 2 (timeMeasure T)` produces mutually
independent deterministic Wiener integrals `fun i ω ↦ hB.wienerIntegralL2 T (f i) ω`. -/
theorem iIndepFun_wienerIntegralL2_of_pairwise_inner_eq_zero (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {ι : Type*} {f : ι → Lp ℝ 2 (timeMeasure T)}
    (hf : Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0) :
    iIndepFun (fun i ω ↦ hB.wienerIntegralL2 T (f i) ω) P := by
  have hgp : IsGaussianProcess (fun (p : (i : ι) × Unit) ω ↦
      hB.wienerIntegralL2 T (f p.1) ω) P :=
    (hB.isGaussianProcess_wienerIntegralL2 T f).comp_right Sigma.fst
  have hind : iIndepFun (fun i ω (_ : Unit) ↦ hB.wienerIntegralL2 T (f i) ω) P :=
    hgp.iIndepFun_of_covariance_eq_zero
      (fun i _ ↦ (Lp.stronglyMeasurable _).aemeasurable)
      fun i j hij _ _ ↦ by rw [hB.covariance_wienerIntegralL2, hf hij]
  exact hind.comp (fun _ g ↦ g ()) (fun _ ↦ measurable_pi_apply ())

/-- **Mutual independence of the Wiener sine modes**: for `0 < T`, the sequence of standard
Gaussian random variables `k ↦ hB.wienerSineMode T k` is mutually independent under `P`. -/
theorem iIndepFun_wienerSineMode (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) :
    iIndepFun (fun k ω ↦ hB.wienerSineMode T k ω) P :=
  hB.iIndepFun_wienerIntegralL2_of_pairwise_inner_eq_zero T fun j k hjk ↦ by
    dsimp only; rw [inner_fourierSineModeLp hT j k, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

/-- **Fourier–Wiener series expansion in `Lp ℝ 2 P`**: for `0 < T` and every
`f : Lp ℝ 2 (timeMeasure T)`, the Paley–Wiener–Zygmund integral `hB.wienerIntegralL2 T f` is the
unconditional `L²(P)` sum of `⟪fourierSineHilbertBasis T hT k, f⟫_ℝ • hB.wienerSineMode T k`. -/
theorem hasSum_wienerIntegralL2_fourierSine (hB : IsPreBrownianReal B P) {T : ℝ≥0} (hT : 0 < T)
    (f : Lp ℝ 2 (timeMeasure T)) :
    HasSum (fun k ↦ ⟪fourierSineHilbertBasis T hT k, f⟫_ℝ • hB.wienerSineMode T k)
      (hB.wienerIntegralL2 T f) := by
  have hsum := (hB.wienerIntegralL2 T).toContinuousLinearMap.hasSum
    (hasSum_fourierSineHilbertBasis hT f)
  refine hsum.congr_fun fun k ↦ ?_
  simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, fourierSineHilbertBasis_apply,
    wienerSineMode_def]

/-- **Parseval variance expansion for deterministic Wiener integrals**: for `0 < T` and
`f : Lp ℝ 2 (timeMeasure T)`, the squares of the Fourier sine coefficients of `f` sum to
`Var[hB.wienerIntegralL2 T f; P]`. -/
theorem hasSum_sq_inner_eq_variance_wienerIntegralL2 (hB : IsPreBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) (f : Lp ℝ 2 (timeMeasure T)) :
    HasSum (fun k ↦ ⟪fourierSineHilbertBasis T hT k, f⟫_ℝ ^ 2)
      Var[hB.wienerIntegralL2 T f; P] := by
  have hsum := (fourierSineHilbertBasis T hT).hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq, ← hB.variance_wienerIntegralL2 T f] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [real_inner_comm f _, sq]

end WienerSineModes

end IsPreBrownianReal

end ProbabilityTheory
