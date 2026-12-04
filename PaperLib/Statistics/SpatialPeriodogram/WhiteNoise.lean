module

public import PaperLib.Statistics.SpatialPeriodogram.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Independence.Integration

/-!
# Fourth-Moment Spatial White Noise, Cumulant Identities, and Tapered Periodogram Covariance

This module establishes the exact fourth-moment and finite-sample covariance theory for spatial
periodograms of independent spatial white noise and real Isserlis (fourth-moment Wick) random fields
over `[Fintype d]`:

1. **Fourth-moment spatial white noise (`IsSpatialWhiteNoiseL4`)**: exact four-site moment identity
   with excess fourth cumulant `μ₄ - 3 σ⁴`, finite-sample covariance of `spatialTaperedPeriodogram`,
   Fourier-grid covariance `(μ₄ - 3 σ⁴) / ∏ i, N i`, and asymptotic variance dichotomy (`2 σ⁴` at
   self-conjugate frequencies `2 x = 0` vs. `σ⁴` when `2 x ≠ 0`).
2. **Real Isserlis random fields (`IsIsserlisField`)**: exact finite-sample tapered covariance and
   variance identities in terms of `spatialTaperedDFT`, universal finite-sample variance lower bound
   `(𝔼[I_{D, h}(X; x)])² ≤ Var[I_{D, h}(X; x); P]`, and bridge from vanishing-cumulant white noise.

## Main declarations

* `UnitAddTorus.tendsto_inv_prod_sum_mFourier_spatialBox`
* `ProbabilityTheory.IsSpatialWhiteNoiseL4`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.integral_mul_four`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.memLp_spatialTaperedPeriodogram`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.integral_spatialTaperedPeriodogram`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.covariance_spatialTaperedPeriodogram`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.covariance_mPeriodogram_fourierGridFreq`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.tendsto_variance_mPeriodogram`
* `ProbabilityTheory.IsIsserlisField`,
  `ProbabilityTheory.IsSpatialWhiteNoiseL4.isIsserlisField_of_eq`,
  `ProbabilityTheory.IsIsserlisField.memLp_spatialTaperedPeriodogram`,
  `ProbabilityTheory.IsIsserlisField.integral_spatialTaperedDFT_mul_conj`,
  `ProbabilityTheory.IsIsserlisField.covariance_spatialTaperedPeriodogram`,
  `ProbabilityTheory.IsIsserlisField.variance_spatialTaperedPeriodogram`,
  `ProbabilityTheory.IsIsserlisField.sq_integral_le_variance_spatialTaperedPeriodogram`
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus PaperLib.UnitAddTorus
open scoped ComplexConjugate ENNReal Finset ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Internal Lp, quadruple-moment, and harmonic-analytic helpers -/

private lemma memLp_two_spatialTaperedPeriodogram_of_memLp_four {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] {P : Measure Ω} {X : (d → ℤ) → Ω → ℝ} (hL4 : ∀ s, MemLp (X s) 4 P)
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    MemLp (fun ω ↦
      spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x) 2 P := by
  have hdft : MemLp (fun ω ↦ spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x)
      4 P := by
    simp_rw [spatialTaperedDFT_def]
    exact (memLp_finsetSum D fun s _ ↦
      (((Complex.ofRealCLM.comp_memLp' (hL4 s)).const_mul (h s : ℂ)).mul_const _)).const_mul _
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa only [spatialTaperedPeriodogram_eq_norm_spatialTaperedDFT_sq, sq] using
    hdft.norm.fun_mul hdft.norm

private lemma integral_spatialTaperedDFT_mul_conj_of_memLp_four {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] {P : Measure Ω} [IsFiniteMeasure P] {X : (d → ℤ) → Ω → ℝ}
    (hL4 : ∀ s, MemLp (X s) 4 P) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ) (x y : UnitAddTorus d) :
    ∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
        conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y) ∂P =
      ((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D,
        ((h p.1 * h p.2 : ℝ) : ℂ) * (mFourier (-p.1) x * conj (mFourier (-p.2) y)) *
          ((∫ ω, X p.1 ω * X p.2 ω ∂P : ℝ) : ℂ) := by
  set hc : (d → ℤ) → ℂ := fun s ↦ (h s : ℂ)
  set H2 : ℝ := taperEnergy D hc
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hmul (p : (d → ℤ) × (d → ℤ)) : Integrable (fun ω ↦ X p.1 ω * X p.2 ω) P :=
    ((hL4 p.1).fun_mul (hL4 p.2)).integrable one_le_two
  have hsqrt : ((Real.sqrt H2)⁻¹ : ℂ) * ((Real.sqrt H2)⁻¹ : ℂ) = (H2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (taperEnergy_nonneg D hc), Complex.ofReal_inv]
  have hpt (ω : Ω) : spatialTaperedDFT D hc (fun s ↦ (X s ω : ℂ)) x *
      conj (spatialTaperedDFT D hc (fun s ↦ (X s ω : ℂ)) y) = (H2⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D,
        ((h p.1 * h p.2 : ℝ) : ℂ) * (mFourier (-p.1) x * conj (mFourier (-p.2) y)) *
          ((X p.1 ω * X p.2 ω : ℝ) : ℂ) := by
    rw [spatialTaperedDFT_def, spatialTaperedDFT_def, map_mul, map_inv₀, Complex.conj_ofReal,
      map_sum, mul_mul_mul_comm, hsqrt, Finset.sum_mul_sum, ← Finset.sum_product']
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hc, map_mul, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦
    ((hmul p).ofReal).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ (integral_const_mul _ _).trans ?_
  exact congrArg (_ * ·) (Complex.ofRealCLM.integral_comp_comm (hmul p))

private lemma integral_ofReal_spatialTaperedPeriodogram_eq_prod_sum {Ω d : Type*}
    [MeasurableSpace Ω] [Fintype d] {P : Measure Ω} [IsFiniteMeasure P] {X : (d → ℤ) → Ω → ℝ}
    (hL4 : ∀ s, MemLp (X s) 4 P) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ) (z : UnitAddTorus d) :
    ((∫ ω, spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) z ∂P : ℝ) : ℂ) =
      ((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D,
        ((h p.1 * h p.2 : ℝ) : ℂ) * mFourier (-(p.1 - p.2)) z *
          ((∫ ω, X p.1 ω * X p.2 ω ∂P : ℝ) : ℂ) := by
  rw [← integral_spatialTaperedDFT_mul_conj_self D _
      ((memLp_two_spatialTaperedPeriodogram_of_memLp_four hL4 D h z).integrable one_le_two),
    integral_spatialTaperedDFT_mul_conj_of_memLp_four hL4 D h z z]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mFourier_neg_mul_conj_neg]

private lemma covariance_spatialTaperedPeriodogram_wick_decomp {Ω d : Type*} [MeasurableSpace Ω]
    [Fintype d] {P : Measure Ω} [IsProbabilityMeasure P] {X : (d → ℤ) → Ω → ℝ}
    (hL4 : ∀ s, MemLp (X s) 4 P) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ) (x y : UnitAddTorus d) :
    ((cov[fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x,
          fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y; P] : ℝ) :
        ℂ) =
      ((‖∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
          conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y) ∂P‖ ^ 2 +
        ‖∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
          spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y ∂P‖ ^ 2 : ℝ) : ℂ) +
        (((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ ^ 2 : ℝ) : ℂ) *
          ∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
            ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
              (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
              (((∫ ω, X q.1.1 ω * X q.1.2 ω * X q.2.1 ω * X q.2.2 ω ∂P) -
                ((∫ ω, X q.1.1 ω * X q.1.2 ω ∂P) * (∫ ω, X q.2.1 ω * X q.2.2 ω ∂P) +
                  (∫ ω, X q.1.1 ω * X q.2.1 ω ∂P) * (∫ ω, X q.1.2 ω * X q.2.2 ω ∂P) +
                  (∫ ω, X q.1.1 ω * X q.2.2 ω ∂P) * (∫ ω, X q.1.2 ω * X q.2.1 ω ∂P)) : ℝ) : ℂ) := by
  set hc : (d → ℤ) → ℂ := fun s ↦ (h s : ℂ)
  set H2 : ℝ := taperEnergy D hc
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hint4 (a b c e : d → ℤ) : Integrable (fun ω ↦ X a ω * X b ω * X c ω * X e ω) P :=
    (((hL4 a).fun_mul (r := 2) (hL4 b)).integrable_mul
      ((hL4 c).fun_mul (r := 2) (hL4 e))).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hprod_sum (f₁ f₂ : (d → ℤ) × (d → ℤ) → ℂ) :
      ((H2⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D, f₁ p) * ((H2⁻¹ : ℂ) * ∑ r ∈ D ×ˢ D, f₂ r) =
        ((H2⁻¹ ^ 2 : ℝ) : ℂ) * ∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D), f₁ q.1 * f₂ q.2 := by
    rw [show ((H2⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D, f₁ p) * ((H2⁻¹ : ℂ) * ∑ r ∈ D ×ˢ D, f₂ r) =
      ((H2⁻¹ ^ 2 : ℝ) : ℂ) * ((∑ p ∈ D ×ˢ D, f₁ p) * ∑ r ∈ D ×ˢ D, f₂ r) by push_cast; ring,
      Finset.sum_mul_sum, ← Finset.sum_product']
  have hI_prod : ((∫ ω, spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x *
        spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y ∂P : ℝ) : ℂ) =
      ((H2⁻¹ ^ 2 : ℝ) : ℂ) * ∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
        ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
          (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
          ((∫ ω, X q.1.1 ω * X q.1.2 ω * X q.2.1 ω * X q.2.2 ω ∂P : ℝ) : ℂ) := by
    have hint_p := (memLp_two_spatialTaperedPeriodogram_of_memLp_four hL4 D h x).integrable_mul
      (memLp_two_spatialTaperedPeriodogram_of_memLp_four hL4 D h y)
    rw [show (((∫ ω, spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x *
          spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y ∂P : ℝ) : ℂ)) =
        ∫ ω, Complex.ofRealCLM (spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x *
          spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y) ∂P from
      (Complex.ofRealCLM.integral_comp_comm hint_p).symm]
    have hnorm_sq (ω : Ω) (z : UnitAddTorus d) :
        ((‖∑ s ∈ D, hc s * (X s ω : ℂ) * mFourier (-s) z‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ D ×ˢ D, ((h p.1 * h p.2 * (X p.1 ω * X p.2 ω) : ℝ) : ℂ) *
            mFourier (-(p.1 - p.2)) z := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
        ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [hc, map_mul, Complex.conj_ofReal]
      rw [show (h p.1 : ℂ) * (X p.1 ω : ℂ) * mFourier (-p.1) z *
          ((h p.2 : ℂ) * (X p.2 ω : ℂ) * conj (mFourier (-p.2) z)) =
          ((h p.1 * h p.2 * (X p.1 ω * X p.2 ω) : ℝ) : ℂ) *
            (mFourier (-p.1) z * conj (mFourier (-p.2) z)) by push_cast; ring,
        mFourier_neg_mul_conj_neg]
    have hpt (ω : Ω) : Complex.ofRealCLM (spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x *
          spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y) =
        ((H2⁻¹ ^ 2 : ℝ) : ℂ) * ∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
          ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
            (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
            ((X q.1.1 ω * X q.1.2 ω * X q.2.1 ω * X q.2.2 ω : ℝ) : ℂ) := by
      rw [Complex.ofRealCLM_apply, spatialTaperedPeriodogram_def, spatialTaperedPeriodogram_def,
        show taperEnergy D hc = H2 from rfl, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_inv, hnorm_sq ω x, hnorm_sq ω y, hprod_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    simp_rw [hpt]; rw [integral_const_mul, integral_finsetSum _ fun q _ ↦
      (Complex.ofRealCLM.integrable_comp (hint4 q.1.1 q.1.2 q.2.1 q.2.2)).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ (integral_const_mul _ _).trans ?_
    exact congrArg (_ * ·) (Complex.ofRealCLM.integral_comp_comm (hint4 q.1.1 q.1.2 q.2.1 q.2.2))
  have hdft_mul : ∫ ω, spatialTaperedDFT D hc (fun s ↦ (X s ω : ℂ)) x *
        spatialTaperedDFT D hc (fun s ↦ (X s ω : ℂ)) y ∂P =
      (H2⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D, ((h p.1 * h p.2 : ℝ) : ℂ) *
        (mFourier (-p.1) x * mFourier (-p.2) y) * ((∫ ω, X p.1 ω * X p.2 ω ∂P : ℝ) : ℂ) := by
    simp_rw [show ∀ ω, spatialTaperedDFT D hc (fun s ↦ (X s ω : ℂ)) y =
      conj (spatialTaperedDFT D hc (fun s ↦ (X s ω : ℂ)) (-y)) from fun _ ↦ by
        rw [spatialTaperedDFT_neg_of_real, Complex.conj_conj]]
    rw [integral_spatialTaperedDFT_mul_conj_of_memLp_four hL4 D h x (-y)]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mFourier_neg_apply_neg, Complex.conj_conj]
  rw [covariance_eq_sub (memLp_two_spatialTaperedPeriodogram_of_memLp_four hL4 D h x)
      (memLp_two_spatialTaperedPeriodogram_of_memLp_four hL4 D h y),
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.mul_conj',
    integral_spatialTaperedDFT_mul_conj_of_memLp_four hL4 D h x y, hdft_mul,
    show (((∫ ω, ((fun ω ↦ spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x) *
      fun ω ↦ spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y) ω ∂P) : ℝ) : ℂ) =
      ((∫ ω, spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x *
        spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y ∂P : ℝ) : ℂ) from rfl, hI_prod,
    show (((P[fun ω ↦ spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x] : ℝ) : ℂ)) =
      ((∫ ω, spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) x ∂P : ℝ) : ℂ) from rfl,
    show (((P[fun ω ↦ spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y] : ℝ) : ℂ)) =
      ((∫ ω, spatialTaperedPeriodogram D hc (fun s ↦ (X s ω : ℂ)) y ∂P : ℝ) : ℂ) from rfl,
    integral_ofReal_spatialTaperedPeriodogram_eq_prod_sum hL4 D h x,
    integral_ofReal_spatialTaperedPeriodogram_eq_prod_sum hL4 D h y,
    map_mul, map_inv₀, Complex.conj_ofReal, map_sum, map_mul, map_inv₀, Complex.conj_ofReal,
    map_sum]
  rw [hprod_sum, hprod_sum, hprod_sum]
  have hre2 : (∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
      (((h q.1.1 * h q.1.2 : ℝ) : ℂ) * (mFourier (-q.1.1) x * conj (mFourier (-q.1.2) y)) *
        ((∫ ω, X q.1.1 ω * X q.1.2 ω ∂P : ℝ) : ℂ)) *
      conj (((h q.2.1 * h q.2.2 : ℝ) : ℂ) * (mFourier (-q.2.1) x * conj (mFourier (-q.2.2) y)) *
        ((∫ ω, X q.2.1 ω * X q.2.2 ω ∂P : ℝ) : ℂ))) =
      ∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
        ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
          (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
          (((∫ ω, X q.1.1 ω * X q.2.2 ω ∂P) * (∫ ω, X q.1.2 ω * X q.2.1 ω ∂P) : ℝ) : ℂ) := by
    refine Finset.sum_nbij' (fun q ↦ ((q.1.1, q.2.1), (q.2.2, q.1.2)))
      (fun q ↦ ((q.1.1, q.2.2), (q.1.2, q.2.1)))
      (fun _ hq ↦ by simp only [Finset.mem_product] at hq ⊢; tauto)
      (fun _ hq ↦ by simp only [Finset.mem_product] at hq ⊢; tauto)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [← mFourier_neg_mul_conj_neg q.1.1 q.2.1 x,
      ← mFourier_neg_mul_conj_neg q.2.2 q.1.2 y]; push_cast; ring
  have hre3 : (∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
      (((h q.1.1 * h q.1.2 : ℝ) : ℂ) * (mFourier (-q.1.1) x * mFourier (-q.1.2) y) *
        ((∫ ω, X q.1.1 ω * X q.1.2 ω ∂P : ℝ) : ℂ)) *
      conj (((h q.2.1 * h q.2.2 : ℝ) : ℂ) * (mFourier (-q.2.1) x * mFourier (-q.2.2) y) *
        ((∫ ω, X q.2.1 ω * X q.2.2 ω ∂P : ℝ) : ℂ))) =
      ∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
        ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
          (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
          (((∫ ω, X q.1.1 ω * X q.2.1 ω ∂P) * (∫ ω, X q.1.2 ω * X q.2.2 ω ∂P) : ℝ) : ℂ) := by
    refine Finset.sum_nbij' (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      (fun _ hq ↦ by simp only [Finset.mem_product] at hq ⊢; tauto)
      (fun _ hq ↦ by simp only [Finset.mem_product] at hq ⊢; tauto)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal]
    rw [← mFourier_neg_mul_conj_neg q.1.1 q.2.1 x,
      ← mFourier_neg_mul_conj_neg q.1.2 q.2.2 y]; push_cast; ring
  rw [hre2, hre3, ← mul_sub, ← mul_add, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

/-- Normalized exponential sums `((∏ i, N i)⁻¹) * ∑ s ∈ spatialBox N, mFourier (-s) δ` converge
along `Filter.pi fun _ ↦ atTop` to `1` at `δ = 0` and to `0` at `δ ≠ 0`. -/
theorem _root_.UnitAddTorus.tendsto_inv_prod_sum_mFourier_spatialBox {d : Type*} [Fintype d]
    (δ : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦ ((∏ i : d, (N i : ℂ))⁻¹) * ∑ s ∈ spatialBox N, mFourier (-s) δ)
      (Filter.pi fun _ ↦ atTop)
      (nhds (({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℂ) δ)) := by
  classical
  have hev_pos : ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop), ∀ i : d, 0 < N i :=
    eventually_all.mpr fun i ↦ (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)
  by_cases hδ : δ = 0
  · subst hδ; simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_pos] with N hN
    simp_rw [show ∀ s : d → ℤ, mFourier (-s) (0 : UnitAddTorus d) = 1 by intro s; simp [mFourier]]
    rw [Finset.sum_const, card_spatialBox, nsmul_eq_mul, mul_one, Nat.cast_prod,
      inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hN i).ne')]
  · simp only [Set.mem_singleton_iff, hδ, not_false_eq_true, Set.indicator_of_notMem]
    obtain ⟨i₀, hi₀⟩ : ∃ i, δ i ≠ 0 := by by_contra hall; push Not at hall; exact hδ (funext hall)
    have hne : fourier (-1 : ℤ) (δ i₀) ≠ 1 := by
      intro h
      rw [fourier_apply, neg_one_zsmul] at h
      exact hi₀ (neg_eq_zero.mp (AddCircle.injective_toCircle one_ne_zero
        (Subtype.ext (by simpa using h))))
    have hnorm_pos : 0 < ‖1 - fourier (-1 : ℤ) (δ i₀)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun N : d → ℕ ↦ (2 / ‖1 - fourier (-1 : ℤ) (δ i₀)‖) * (N i₀ : ℝ)⁻¹) ?_
      (by simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_pi.mp tendsto_id i₀))).const_mul
        (2 / ‖1 - fourier (-1 : ℤ) (δ i₀)‖)))
    filter_upwards [hev_pos] with N hN
    have hpow (i : d) (r : ℕ) : fourier (-(r : ℤ)) (δ i) = (fourier (-1 : ℤ) (δ i)) ^ r := by
      rw [fourier_apply, fourier_apply, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul,
        neg_one_zsmul, smul_neg, ← natCast_zsmul, neg_smul]
    have hfac : (∑ s ∈ spatialBox N, mFourier (-s) δ) =
        ∏ i : d, ∑ r ∈ Finset.range (N i), (fourier (-1 : ℤ) (δ i)) ^ r := by
      rw [sum_spatialBox]
      simp_rw [show ∀ m : d → ℕ, mFourier (-(fun i ↦ (m i : ℤ))) δ =
          ∏ i : d, (fourier (-1 : ℤ) (δ i)) ^ m i from fun m ↦
        Finset.prod_congr rfl fun i _ ↦ hpow i (m i)]
      rw [Finset.prod_univ_sum]
    rw [hfac, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, norm_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hgeom : ‖(N i₀ : ℂ)⁻¹ * ∑ r ∈ Finset.range (N i₀), (fourier (-1 : ℤ) (δ i₀)) ^ r‖ ≤
        (2 / ‖1 - fourier (-1 : ℤ) (δ i₀)‖) * (N i₀ : ℝ)⁻¹ := by
      set q := fourier (-1 : ℤ) (δ i₀)
      have hsum_norm : ‖∑ r ∈ Finset.range (N i₀), q ^ r‖ ≤ 2 / ‖1 - q‖ := by
        rw [le_div_iff₀ hnorm_pos, ← norm_mul, geom_sum_mul_neg]
        exact (norm_sub_le _ _).trans_eq (by
          rw [norm_one, norm_pow, show ‖q‖ = 1 by simp [q, fourier_apply], one_pow]; norm_num)
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right hsum_norm (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hrest : ∏ i ∈ Finset.univ.erase i₀,
        ‖(N i : ℂ)⁻¹ * ∑ r ∈ Finset.range (N i), (fourier (-1 : ℤ) (δ i)) ^ r‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_mul, norm_inv, Complex.norm_natCast,
          inv_mul_le_iff₀ (Nat.cast_pos.mpr (hN i)), mul_one]
        exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, fourier_apply])
    exact (mul_le_mul hgeom hrest (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)).trans_eq (mul_one _)

/-! ### 1. Fourth-moment spatial white noise and tapered periodogram covariance -/

section SpatialWhiteNoiseL4

variable {Ω d : Type*} [MeasurableSpace Ω]

/-- **Fourth-moment spatial white noise**: a mutually independent family `X : (d → ℤ) → Ω → ℝ` of
real-valued random variables in `L⁴(P)` with zero expectation, second moment `σSq`, and fourth
moment `μ4` at every lattice site `s : d → ℤ`. -/
def IsSpatialWhiteNoiseL4 (X : (d → ℤ) → Ω → ℝ) (P : Measure Ω) (σSq μ4 : ℝ) : Prop :=
  iIndepFun X P ∧ (∀ s, MemLp (X s) 4 P) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
    (∀ s, ∫ ω, (X s ω) ^ 2 ∂P = σSq) ∧ (∀ s, ∫ ω, (X s ω) ^ 4 ∂P = μ4)

/-- Definitional unfolding of `IsSpatialWhiteNoiseL4`. -/
theorem isSpatialWhiteNoiseL4_def (X : (d → ℤ) → Ω → ℝ) (P : Measure Ω) (σSq μ4 : ℝ) :
    IsSpatialWhiteNoiseL4 X P σSq μ4 =
      (iIndepFun X P ∧ (∀ s, MemLp (X s) 4 P) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
        (∀ s, ∫ ω, (X s ω) ^ 2 ∂P = σSq) ∧ (∀ s, ∫ ω, (X s ω) ^ 4 ∂P = μ4)) := by rfl

/-- Characterization of `IsSpatialWhiteNoiseL4` by mutual independence, `L⁴` membership, and
site-uniform first, second, and fourth moments. -/
@[simp, grind =]
theorem isSpatialWhiteNoiseL4_iff {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} {σSq μ4 : ℝ} :
    IsSpatialWhiteNoiseL4 X P σSq μ4 ↔
      iIndepFun X P ∧ (∀ s, MemLp (X s) 4 P) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
        (∀ s, ∫ ω, (X s ω) ^ 2 ∂P = σSq) ∧ (∀ s, ∫ ω, (X s ω) ^ 4 ∂P = μ4) := Iff.rfl

/-- Mutual independence projection for `IsSpatialWhiteNoiseL4`. -/
theorem IsSpatialWhiteNoiseL4.iIndepFun {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} {σSq μ4 : ℝ}
    (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) : iIndepFun X P := hX.1

/-- Fourth-moment `MemLp` projection for `IsSpatialWhiteNoiseL4`. -/
theorem IsSpatialWhiteNoiseL4.memLp_four {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} {σSq μ4 : ℝ}
    (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (s : d → ℤ) : MemLp (X s) 4 P := hX.2.1 s

/-- Zero-mean projection for `IsSpatialWhiteNoiseL4`. -/
theorem IsSpatialWhiteNoiseL4.integral_eq_zero {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} {σSq μ4 : ℝ}
    (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (s : d → ℤ) : ∫ ω, X s ω ∂P = 0 := hX.2.2.1 s

/-- Second-moment projection for `IsSpatialWhiteNoiseL4`. -/
theorem IsSpatialWhiteNoiseL4.integral_sq_eq {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} {σSq μ4 : ℝ}
    (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (s : d → ℤ) : ∫ ω, (X s ω) ^ 2 ∂P = σSq :=
  hX.2.2.2.1 s

/-- Fourth-moment projection for `IsSpatialWhiteNoiseL4`. -/
theorem IsSpatialWhiteNoiseL4.integral_pow_four_eq {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (s : d → ℤ) :
    ∫ ω, (X s ω) ^ 4 ∂P = μ4 := hX.2.2.2.2 s

/-- On a probability space, every coordinate of `IsSpatialWhiteNoiseL4` belongs to `L²(P)`. -/
theorem IsSpatialWhiteNoiseL4.memLp_two {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (s : d → ℤ) :
    MemLp (X s) 2 P := (hX.memLp_four s).mono_exponent (by norm_num)

/-- Pairwise second-moment Kronecker delta identity for `IsSpatialWhiteNoiseL4`. -/
theorem IsSpatialWhiteNoiseL4.integral_mul_two {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (s t : d → ℤ) :
    ∫ ω, X s ω * X t ω ∂P = ({t} : Set (d → ℤ)).indicator (fun _ ↦ σSq) s := by
  by_cases hst : s = t
  · subst hst; simp only [Set.mem_singleton_iff, Set.indicator_of_mem, ← sq]
    exact hX.integral_sq_eq s
  · simp only [Set.mem_singleton_iff, hst, not_false_eq_true, Set.indicator_of_notMem]
    rw [(hX.iIndepFun.indepFun hst).integral_fun_mul_eq_mul_integral
      (hX.memLp_four s).aestronglyMeasurable (hX.memLp_four t).aestronglyMeasurable,
      hX.integral_eq_zero s, zero_mul]

private lemma IsSpatialWhiteNoiseL4.integral_mul_two_mul_eq_indicator {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (a b c e : d → ℤ) :
    (∫ ω, X a ω * X b ω ∂P) * (∫ ω, X c ω * X e ω ∂P) =
      σSq ^ 2 * ({p : (d → ℤ) × (d → ℤ) | p.1 = b ∧ p.2 = e}.indicator 1 (a, c)) := by
  rw [hX.integral_mul_two, hX.integral_mul_two]
  by_cases hab : a = b <;> by_cases hce : c = e <;> simp [hab, hce, sq]

/-- **Exact four-site moment identity**: for fourth-moment spatial white noise with excess fourth
cumulant `μ4 - 3 * σSq ^ 2`, `𝔼[X_s X_t X_u X_v]` decomposes into the three Gaussian pair products
plus `(μ4 - 3 * σSq ^ 2)` on the full four-site diagonal `s = t = u = v`. -/
theorem IsSpatialWhiteNoiseL4.integral_mul_four {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4)
    (s t u v : d → ℤ) :
    ∫ ω, X s ω * X t ω * X u ω * X v ω ∂P =
      σSq ^ 2 * (({p : (d → ℤ) × (d → ℤ) | p.1 = t ∧ p.2 = v}.indicator 1 (s, u)) +
          ({p : (d → ℤ) × (d → ℤ) | p.1 = u ∧ p.2 = v}.indicator 1 (s, t)) +
          ({p : (d → ℤ) × (d → ℤ) | p.1 = v ∧ p.2 = u}.indicator 1 (s, t))) +
        (μ4 - 3 * σSq ^ 2) *
          ({q : ((d → ℤ) × (d → ℤ)) × (d → ℤ) | q.1.1 = t ∧ q.1.2 = u ∧ q.2 = v}.indicator 1
            ((s, t), u)) := by
  classical
  have hm : ∀ a, AEMeasurable (X a) P := fun a ↦ (hX.memLp_four a).aestronglyMeasurable.aemeasurable
  have hsingle (a b c e : d → ℤ) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
      ∫ ω, X a ω * (X b ω * X c ω * X e ω) ∂P = 0 := by
    let S : Finset (d → ℤ) := {a}; let T : Finset (d → ℤ) := {b, c, e}
    have hφ : Measurable (fun f : S → ℝ ↦ f ⟨a, by simp [S]⟩) := measurable_pi_apply _
    have hψ : Measurable (fun g : T → ℝ ↦
        g ⟨b, by simp [T]⟩ * g ⟨c, by simp [T]⟩ * g ⟨e, by simp [T]⟩) := by fun_prop
    have hind := (hX.iIndepFun.indepFun_finset₀ S T (by simp [S, T, hab, hac, hae]) hm).comp hφ hψ
    have hcomp := hind.integral_fun_mul_eq_mul_integral (hX.memLp_four a).aestronglyMeasurable
      (((hX.memLp_four b).aestronglyMeasurable.mul (hX.memLp_four c).aestronglyMeasurable).mul
        (hX.memLp_four e).aestronglyMeasurable)
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp, hX.integral_eq_zero a, zero_mul]
  have hpair (a b : d → ℤ) (hab : a ≠ b) : ∫ ω, (X a ω) ^ 2 * (X b ω) ^ 2 ∂P = σSq ^ 2 := by
    have hind := (hX.iIndepFun.indepFun hab).comp (φ := fun r : ℝ ↦ r ^ 2) (ψ := fun r : ℝ ↦ r ^ 2)
      (by fun_prop) (by fun_prop)
    have hcomp := hind.integral_fun_mul_eq_mul_integral
      ((hX.memLp_four a).aestronglyMeasurable.pow 2) ((hX.memLp_four b).aestronglyMeasurable.pow 2)
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp, hX.integral_sq_eq a, hX.integral_sq_eq b, sq]
  by_cases hs : s ∉ ({t, u, v} : Finset (d → ℤ))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rw [show (fun ω ↦ X s ω * X t ω * X u ω * X v ω) =
        fun ω ↦ X s ω * (X t ω * X u ω * X v ω) by ext; ring,
      hsingle s t u v hs.1 hs.2.1 hs.2.2]; simp [hs.1, hs.2.1, hs.2.2]
  · by_cases ht : t ∉ ({s, u, v} : Finset (d → ℤ))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      rw [show (fun ω ↦ X s ω * X t ω * X u ω * X v ω) =
          fun ω ↦ X t ω * (X s ω * X u ω * X v ω) by ext; ring,
        hsingle t s u v ht.1 ht.2.1 ht.2.2]; simp [Ne.symm ht.1, ht.2.1, ht.2.2]
    · by_cases hu : u ∉ ({s, t, v} : Finset (d → ℤ))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [show (fun ω ↦ X s ω * X t ω * X u ω * X v ω) =
            fun ω ↦ X u ω * (X s ω * X t ω * X v ω) by ext; ring,
          hsingle u s t v hu.1 hu.2.1 hu.2.2]; simp [Ne.symm hu.1, Ne.symm hu.2.1, hu.2.2]
      · by_cases hv : v ∉ ({s, t, u} : Finset (d → ℤ))
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [show (fun ω ↦ X s ω * X t ω * X u ω * X v ω) =
              fun ω ↦ X v ω * (X s ω * X t ω * X u ω) by ext; ring,
            hsingle v s t u hv.1 hv.2.1 hv.2.2]; simp [Ne.symm hv.1, Ne.symm hv.2.1, Ne.symm hv.2.2]
        · push Not at hs ht hu hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht hu hv
          by_cases hst : s = t
          · subst hst; by_cases hsu : s = u
            · subst hsu
              have hsv : s = v := by rcases hv with rfl | rfl | rfl <;> rfl
              subst hsv; simp only [Set.mem_ofPred_eq, and_self, Set.indicator_of_mem, Pi.one_apply]
              rw [show (fun ω ↦ X s ω * X s ω * X s ω * X s ω) =
                  fun ω ↦ (X s ω) ^ 4 by ext; ring, hX.integral_pow_four_eq s]; ring
            · have huv : u = v := by
                rcases hu with h | h | h
                · exact absurd h.symm hsu
                · exact absurd h.symm hsu
                · exact h
              subst huv; rw [show (fun ω ↦ X s ω * X s ω * X u ω * X u ω) =
                  fun ω ↦ (X s ω) ^ 2 * (X u ω) ^ 2 by ext; ring, hpair s u hsu]; simp [hsu]
          · rcases hs with h | hsu | hsv
            · exact absurd h hst
            · subst hsu
              have htv : t = v := by
                rcases ht with h | h | h
                · exact absurd h.symm hst
                · exact absurd h.symm hst
                · exact h
              subst htv; rw [show (fun ω ↦ X s ω * X t ω * X s ω * X t ω) =
                  fun ω ↦ (X s ω) ^ 2 * (X t ω) ^ 2 by ext; ring, hpair s t hst]
              simp [hst, Ne.symm hst]
            · subst hsv
              have htu : t = u := by
                rcases ht with h | h | h
                · exact absurd h.symm hst
                · exact h
                · exact absurd h.symm hst
              subst htu; rw [show (fun ω ↦ X s ω * X t ω * X t ω * X s ω) =
                  fun ω ↦ (X s ω) ^ 2 * (X t ω) ^ 2 by ext; ring, hpair s t hst]
              simp [hst, Ne.symm hst]

end SpatialWhiteNoiseL4

section SpatialWhiteNoisePeriodogram

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]

/-- For fourth-moment spatial white noise, every tapered spatial periodogram ordinate belongs to
`L²(P)`. -/
theorem IsSpatialWhiteNoiseL4.memLp_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4) (D : Finset (d → ℤ))
    (h : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    MemLp (fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x) 2 P :=
  memLp_two_spatialTaperedPeriodogram_of_memLp_four hX.memLp_four D h x

/-- For fourth-moment spatial white noise and positive taper energy `0 < H_2(D, h)`, the expected
tapered spatial periodogram equals `σSq` at every frequency `x : UnitAddTorus d`. -/
theorem IsSpatialWhiteNoiseL4.integral_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4)
    {D : Finset (d → ℤ)} {h : (d → ℤ) → ℝ}
    (hpos : 0 < taperEnergy D (fun s ↦ (h s : ℂ))) (x : UnitAddTorus d) :
    ∫ ω, spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x ∂P = σSq := by
  classical
  apply Complex.ofReal_injective
  rw [integral_ofReal_spatialTaperedPeriodogram_eq_prod_sum hX.memLp_four D h x,
    Finset.sum_product]
  have hdiag (s : d → ℤ) (hs : s ∈ D) :
      (∑ t ∈ D, ((h s * h t : ℝ) : ℂ) * mFourier (-(s - t)) x *
        ((∫ ω, X s ω * X t ω ∂P : ℝ) : ℂ)) = ((h s ^ 2 : ℝ) : ℂ) * (σSq : ℂ) := by
    simp_rw [hX.integral_mul_two]
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts.symm]) (fun hs' ↦ absurd hs hs')]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, sub_self, neg_zero, mFourier_zero,
      ContinuousMap.one_apply, mul_one]
    push_cast; ring
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul,
    show ∑ s ∈ D, ((h s ^ 2 : ℝ) : ℂ) = (taperEnergy D (fun s ↦ (h s : ℂ)) : ℂ) by
      simp only [taperEnergy_def, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; rfl,
    ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]

/-- **Exact finite-sample tapered periodogram covariance for fourth-moment spatial white noise**:
for every finite domain `D ⊂ ℤ^d`, real taper `h`, and frequencies `x, y ∈ UnitAddTorus d`,
`cov[I_{D, h}(X; x), I_{D, h}(X; y); P]` decomposes into the two squared tapered Fourier sums at
`x - y` and `x + y` plus the fourth-cumulant taper-energy term. -/
theorem IsSpatialWhiteNoiseL4.covariance_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4)
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ) (x y : UnitAddTorus d) :
    cov[fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x,
        fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y; P] =
      σSq ^ 2 * ‖((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) *
          ∑ s ∈ D, ((h s ^ 2 : ℝ) : ℂ) * mFourier (-s) (x - y)‖ ^ 2 +
        σSq ^ 2 * ‖((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) *
          ∑ s ∈ D, ((h s ^ 2 : ℝ) : ℂ) * mFourier (-s) (x + y)‖ ^ 2 +
        (μ4 - 3 * σSq ^ 2) * (taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ ^ 2 * ∑ s ∈ D, h s ^ 4 := by
  classical
  have hdft_conj (z : UnitAddTorus d) :
      ∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
          conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) z) ∂P =
        (σSq : ℂ) * (((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) *
          ∑ s ∈ D, ((h s ^ 2 : ℝ) : ℂ) * mFourier (-s) (x - z)) := by
    rw [integral_spatialTaperedDFT_mul_conj_of_memLp_four hX.memLp_four D h x z, Finset.sum_product]
    have hdiag (s : d → ℤ) (hs : s ∈ D) :
        (∑ v ∈ D, ((h s * h v : ℝ) : ℂ) * (mFourier (-s) x * conj (mFourier (-v) z)) *
          ((∫ ω, X s ω * X v ω ∂P : ℝ) : ℂ)) =
        (σSq : ℂ) * (((h s ^ 2 : ℝ) : ℂ) * mFourier (-s) (x - z)) := by
      simp_rw [hX.integral_mul_two]
      rw [Finset.sum_eq_single s (fun v _ hvs ↦ by simp [hvs.symm]) (fun hs' ↦ absurd hs hs')]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, ← mFourier_neg_sub]; push_cast; ring
    rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum]; ring
  have hdft_mul :
      ∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
          spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y ∂P =
        (σSq : ℂ) * (((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) *
          ∑ s ∈ D, ((h s ^ 2 : ℝ) : ℂ) * mFourier (-s) (x + y)) := by
    simp_rw [show ∀ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y =
      conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) (-y)) from fun _ ↦ by
        rw [spatialTaperedDFT_neg_of_real, Complex.conj_conj]]
    rw [hdft_conj (-y), sub_neg_eq_add]
  have hcum (s t u v : d → ℤ) :
      (∫ ω, X s ω * X t ω * X u ω * X v ω ∂P) -
        ((∫ ω, X s ω * X t ω ∂P) * (∫ ω, X u ω * X v ω ∂P) +
          (∫ ω, X s ω * X u ω ∂P) * (∫ ω, X t ω * X v ω ∂P) +
          (∫ ω, X s ω * X v ω ∂P) * (∫ ω, X t ω * X u ω ∂P)) =
      (μ4 - 3 * σSq ^ 2) * (if s = t ∧ t = u ∧ u = v then 1 else 0) := by
    have h4eq : ({q : ((d → ℤ) × (d → ℤ)) × (d → ℤ) | q.1.1 = t ∧ q.1.2 = u ∧ q.2 = v}.indicator
        (1 : ((d → ℤ) × (d → ℤ)) × (d → ℤ) → ℝ) ((s, t), u)) =
        if s = t ∧ t = u ∧ u = v then 1 else 0 := by
      by_cases hq : s = t ∧ t = u ∧ u = v
      · obtain ⟨rfl, rfl, rfl⟩ := hq; simp [Set.mem_ofPred_eq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, Set.indicator_of_notMem]
        intro hmem; rw [Set.mem_ofPred_eq] at hmem; exact hq hmem
    rw [hX.integral_mul_four, hX.integral_mul_two_mul_eq_indicator s t u v,
      hX.integral_mul_two_mul_eq_indicator s u t v, hX.integral_mul_two_mul_eq_indicator s v t u,
      h4eq]
    ring
  apply Complex.ofReal_injective
  rw [covariance_spatialTaperedPeriodogram_wick_decomp hX.memLp_four D h x y, hdft_conj y,
    hdft_mul]
  have hnorm_c (z : ℂ) : ‖(σSq : ℂ) * z‖ ^ 2 = σSq ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_c, hnorm_c]
  simp_rw [hcum]
  have h4 : (∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
      ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
        (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
        (((μ4 - 3 * σSq ^ 2) * (if q.1.1 = q.1.2 ∧ q.1.2 = q.2.1 ∧ q.2.1 = q.2.2 then 1 else 0) :
          ℝ) : ℂ)) =
      ((μ4 - 3 * σSq ^ 2 : ℝ) : ℂ) * ∑ s ∈ D, ((h s ^ 4 : ℝ) : ℂ) := by
    have hflt : (∑ q ∈ (D ×ˢ D) ×ˢ (D ×ˢ D),
        ((h q.1.1 * h q.1.2 * h q.2.1 * h q.2.2 : ℝ) : ℂ) *
          (mFourier (-(q.1.1 - q.1.2)) x * mFourier (-(q.2.1 - q.2.2)) y) *
          (((μ4 - 3 * σSq ^ 2) * (if q.1.1 = q.1.2 ∧ q.1.2 = q.2.1 ∧ q.2.1 = q.2.2 then 1 else 0) :
            ℝ) : ℂ)) =
        ∑ q ∈ ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter
          (fun q ↦ q.1.1 = q.1.2 ∧ q.1.2 = q.2.1 ∧ q.2.1 = q.2.2),
          ((μ4 - 3 * σSq ^ 2 : ℝ) : ℂ) * ((h q.1.1 ^ 4 : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with hq
      · rcases q with ⟨⟨s, t⟩, ⟨u, v⟩⟩
        dsimp only at hq ⊢
        obtain ⟨rfl, rfl, rfl⟩ := hq
        simp only [sub_self, neg_zero, mFourier_zero, ContinuousMap.one_apply, mul_one]
        push_cast; ring
      · simp
    rw [hflt, Finset.mul_sum]
    refine Finset.sum_nbij' (fun q ↦ q.1.1) (fun s : d → ℤ ↦ ((s, s), (s, s)))
      (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).1)
      (fun s hs ↦ by simp [hs])
      (fun ⟨⟨s, t⟩, ⟨u, v⟩⟩ hq ↦ by
        have hq' := (Finset.mem_filter.mp hq).2
        dsimp only at hq' ⊢
        obtain ⟨rfl, rfl, rfl⟩ := hq'; rfl)
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
  rw [h4]
  push_cast; ring

/-- **Fourier-grid covariance of the untapered spatial white-noise periodogram**: on `spatialBox N`
(`∀ i, 0 < N i`) at two Fourier grid frequencies satisfying `ω_m ≠ ω_{m'}` and `ω_m + ω_{m'} ≠ 0`,
`cov[I_{Λ_N, 1}(X; ω_m), I_{Λ_N, 1}(X; ω_{m'}); P] = (μ4 - 3 * σSq ^ 2) / ∏ i, N i`. -/
theorem IsSpatialWhiteNoiseL4.covariance_mPeriodogram_fourierGridFreq {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4)
    {N : d → ℕ} (hN : ∀ i, 0 < N i) {m m' : ∀ i, ZMod (N i)}
    (hne : fourierGridFreq N m ≠ fourierGridFreq N m')
    (hadd : fourierGridFreq N m + fourierGridFreq N m' ≠ 0) :
    cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) (fourierGridFreq N m),
        fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) (fourierGridFreq N m'); P] =
      (μ4 - 3 * σSq ^ 2) / ∏ i : d, (N i : ℝ) := by
  let _ : ∀ i, NeZero (N i) := fun i ↦ ⟨(hN i).ne'⟩
  have hprod_pos : (0 : ℝ) < ∏ i : d, (N i : ℝ) := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hN i)
  have hf_sub : fourierGridFreq N m - fourierGridFreq N m' = fourierGridFreq N (m - m') :=
    funext fun i ↦ by
      simp only [Pi.sub_apply, fourierGridFreq_apply, ← ZMod.toAddCircle_apply, map_sub]
  have hf_add : fourierGridFreq N m + fourierGridFreq N m' = fourierGridFreq N (m + m') :=
    funext fun i ↦ by
      simp only [Pi.add_apply, fourierGridFreq_apply, ← ZMod.toAddCircle_apply, map_add]
  simp_rw [← spatialTaperedPeriodogram_spatialBox_const_one,
    show (fun _ : d → ℤ ↦ (1 : ℂ)) = fun _ ↦ ((1 : ℝ) : ℂ) by rfl]
  rw [hX.covariance_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1)]
  have h1 : (∑ s ∈ spatialBox N, (((1 : ℝ) ^ 2 : ℝ) : ℂ) *
        mFourier (-s) (fourierGridFreq N m - fourierGridFreq N m')) = 0 := by
    simp only [one_pow, Complex.ofReal_one, one_mul, hf_sub]
    exact sum_mFourier_spatialBox_fourierGridFreq_eq_zero hN fun h0 ↦
      hne (sub_eq_zero.mp (by rw [hf_sub, h0, fourierGridFreq_zero]))
  have h2 : (∑ s ∈ spatialBox N, (((1 : ℝ) ^ 2 : ℝ) : ℂ) *
        mFourier (-s) (fourierGridFreq N m + fourierGridFreq N m')) = 0 := by
    simp only [one_pow, Complex.ofReal_one, one_mul, hf_add]
    exact sum_mFourier_spatialBox_fourierGridFreq_eq_zero hN fun h0 ↦
      hadd (by rw [hf_add, h0, fourierGridFreq_zero])
  rw [h1, h2]
  simp only [Complex.ofReal_one, taperEnergy_spatialBox_const_one, mul_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, one_pow,
    Finset.sum_const, card_spatialBox, nsmul_eq_mul, mul_one, Nat.cast_prod]
  field_simp [hprod_pos.ne']

/-- **Asymptotic variance dichotomy for spatial white-noise periodograms**: on `[Nonempty d]`, as
`N i → ∞` independently along `Filter.pi fun _ ↦ atTop`, `Var[mPeriodogram N (X · ω) x; P]`
converges to `(1 + ({0} : Set (UnitAddTorus d)).indicator 1 ((2 : ℕ) • x)) * σSq ^ 2` (`2 * σSq ^ 2`
when `(2 : ℕ) • x = 0` and `σSq ^ 2` when `(2 : ℕ) • x ≠ 0`). -/
theorem IsSpatialWhiteNoiseL4.tendsto_variance_mPeriodogram [Nonempty d] {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4)
    (x : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦ Var[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) x; P])
      (Filter.pi fun _ ↦ atTop)
      (nhds ((1 + ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ)
        ((2 : ℕ) • x)) * σSq ^ 2)) := by
  classical
  have hev_eq : (fun N : d → ℕ ↦ Var[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) x; P]) =ᶠ[
      Filter.pi fun _ ↦ atTop] fun N : d → ℕ ↦ σSq ^ 2 +
        σSq ^ 2 * ‖((∏ i : d, (N i : ℂ))⁻¹) * ∑ s ∈ spatialBox N, mFourier (-s) ((2 : ℕ) • x)‖ ^ 2 +
        (μ4 - 3 * σSq ^ 2) * (∏ i : d, (N i : ℝ))⁻¹ := by
    filter_upwards [eventually_all.mpr fun i ↦
      (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)] with N hN
    have hprod_pos : (0 : ℝ) < ∏ i : d, (N i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hN i)
    simp_rw [← spatialTaperedPeriodogram_spatialBox_const_one,
      show (fun _ : d → ℤ ↦ (1 : ℂ)) = fun _ ↦ ((1 : ℝ) : ℂ) by rfl]
    rw [← covariance_self
        (hX.memLp_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) x).aemeasurable,
      hX.covariance_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) x x]
    have hzero : (∑ s ∈ spatialBox N, mFourier (-s) (x - x)) = ∏ i : d, (N i : ℂ) := by
      simp [sub_self, show ∀ s : d → ℤ, mFourier (-s) (0 : UnitAddTorus d) = 1 by
        intro s; simp [mFourier], card_spatialBox]
    simp only [Complex.ofReal_one, taperEnergy_spatialBox_const_one, one_pow, one_mul,
      Finset.sum_const, card_spatialBox, nsmul_eq_mul, mul_one, Nat.cast_prod,
      Complex.ofReal_prod, Complex.ofReal_natCast, hzero, two_nsmul]
    rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hN i).ne'),
      norm_one, one_pow, mul_one]
    field_simp [hprod_pos.ne']
  refine Tendsto.congr' hev_eq.symm ?_
  have hinv : Tendsto (fun N : d → ℕ ↦ (∏ i : d, (N i : ℝ))⁻¹)
      (Filter.pi fun _ ↦ atTop) (nhds 0) := by
    simpa only [Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
      zero_pow Fintype.card_ne_zero, Function.comp_apply, id_eq] using
      tendsto_finsetProd (Finset.univ : Finset d) fun i _ ↦
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_pi.mp tendsto_id i))
  have hlim_total := (tendsto_const_nhds (x := σSq ^ 2).add
    (((tendsto_inv_prod_sum_mFourier_spatialBox ((2 : ℕ) • x)).norm.pow 2).const_mul (σSq ^ 2))).add
    (hinv.const_mul (μ4 - 3 * σSq ^ 2))
  have hval : σSq ^ 2 +
      σSq ^ 2 * ‖({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℂ)
        ((2 : ℕ) • x)‖ ^ 2 +
      (μ4 - 3 * σSq ^ 2) * 0 =
      (1 + ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ)
        ((2 : ℕ) • x)) * σSq ^ 2 := by
    by_cases h2x : (2 : ℕ) • x = 0 <;> simp [h2x, add_mul]
  rwa [hval] at hlim_total

end SpatialWhiteNoisePeriodogram

/-! ### 2. Real Isserlis random fields and finite-sample tapered covariance -/

section IsserlisField

variable {Ω d : Type*} [MeasurableSpace Ω]

/-- **Real Isserlis (fourth-moment Wick) random field**: a zero-mean real-valued random field
`X : (d → ℤ) → Ω → ℝ` in `L⁴(P)` satisfying Wick's four-point identity
`𝔼[X_s X_t X_u X_v] = R(s, t) R(u, v) + R(s, u) R(t, v) + R(s, v) R(t, u)` for all
`s, t, u, v : d → ℤ`, where `R(a, b) = ∫ ω, X a ω * X b ω ∂P`. -/
def IsIsserlisField (X : (d → ℤ) → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ s, MemLp (X s) 4 P) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
    (∀ s t u v, ∫ ω, X s ω * X t ω * X u ω * X v ω ∂P =
      (∫ ω, X s ω * X t ω ∂P) * (∫ ω, X u ω * X v ω ∂P) +
        (∫ ω, X s ω * X u ω ∂P) * (∫ ω, X t ω * X v ω ∂P) +
        (∫ ω, X s ω * X v ω ∂P) * (∫ ω, X t ω * X u ω ∂P))

/-- Definitional unfolding of `IsIsserlisField`. -/
theorem isIsserlisField_def (X : (d → ℤ) → Ω → ℝ) (P : Measure Ω) :
    IsIsserlisField X P =
      ((∀ s, MemLp (X s) 4 P) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
        (∀ s t u v, ∫ ω, X s ω * X t ω * X u ω * X v ω ∂P =
          (∫ ω, X s ω * X t ω ∂P) * (∫ ω, X u ω * X v ω ∂P) +
            (∫ ω, X s ω * X u ω ∂P) * (∫ ω, X t ω * X v ω ∂P) +
            (∫ ω, X s ω * X v ω ∂P) * (∫ ω, X t ω * X u ω ∂P))) := by rfl

/-- Characterization of `IsIsserlisField` by `L⁴` membership, zero mean, and Wick's four-point
moment identity. -/
@[simp, grind =]
theorem isIsserlisField_iff {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} :
    IsIsserlisField X P ↔
      (∀ s, MemLp (X s) 4 P) ∧ (∀ s, ∫ ω, X s ω ∂P = 0) ∧
        (∀ s t u v, ∫ ω, X s ω * X t ω * X u ω * X v ω ∂P =
          (∫ ω, X s ω * X t ω ∂P) * (∫ ω, X u ω * X v ω ∂P) +
            (∫ ω, X s ω * X u ω ∂P) * (∫ ω, X t ω * X v ω ∂P) +
            (∫ ω, X s ω * X v ω ∂P) * (∫ ω, X t ω * X u ω ∂P)) := Iff.rfl

/-- Fourth-moment `MemLp` projection for `IsIsserlisField`. -/
theorem IsIsserlisField.memLp_four {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    (hX : IsIsserlisField X P) (s : d → ℤ) : MemLp (X s) 4 P := hX.1 s

/-- Zero-mean projection for `IsIsserlisField`. -/
theorem IsIsserlisField.integral_eq_zero {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    (hX : IsIsserlisField X P) (s : d → ℤ) : ∫ ω, X s ω ∂P = 0 := hX.2.1 s

/-- Wick four-point moment projection for `IsIsserlisField`. -/
theorem IsIsserlisField.integral_mul_four {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    (hX : IsIsserlisField X P) (s t u v : d → ℤ) :
    ∫ ω, X s ω * X t ω * X u ω * X v ω ∂P =
      (∫ ω, X s ω * X t ω ∂P) * (∫ ω, X u ω * X v ω ∂P) +
        (∫ ω, X s ω * X u ω ∂P) * (∫ ω, X t ω * X v ω ∂P) +
        (∫ ω, X s ω * X v ω ∂P) * (∫ ω, X t ω * X u ω ∂P) := hX.2.2 s t u v

/-- Pairwise product `MemLp` projection (`L²(P)`) for `IsIsserlisField`. -/
theorem IsIsserlisField.memLp_two_mul {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    (hX : IsIsserlisField X P) (s t : d → ℤ) : MemLp (fun ω ↦ X s ω * X t ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact (hX.memLp_four s).fun_mul (hX.memLp_four t)

/-- Fourth-moment spatial white noise with vanishing excess fourth cumulant (`μ4 = 3 * σSq ^ 2`)
satisfies `IsIsserlisField`. -/
theorem IsSpatialWhiteNoiseL4.isIsserlisField_of_eq {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    {σSq μ4 : ℝ} (hX : IsSpatialWhiteNoiseL4 X P σSq μ4)
    (hμ4 : μ4 = 3 * σSq ^ 2) : IsIsserlisField X P := by
  classical
  refine ⟨hX.memLp_four, hX.integral_eq_zero, fun s t u v ↦ ?_⟩
  rw [hX.integral_mul_four s t u v, hμ4, sub_self, zero_mul, add_zero,
    hX.integral_mul_two_mul_eq_indicator s t u v, hX.integral_mul_two_mul_eq_indicator s u t v,
    hX.integral_mul_two_mul_eq_indicator s v t u]
  ring

end IsserlisField

section IsserlisTaperedCovariance

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]

/-- Cross-frequency second-moment expansion of `spatialTaperedDFT` for an `IsIsserlisField`. -/
theorem IsIsserlisField.integral_spatialTaperedDFT_mul_conj {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsIsserlisField X P) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ)
    (x y : UnitAddTorus d) :
    ∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
        conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y) ∂P =
      ((taperEnergy D (fun s ↦ (h s : ℂ)))⁻¹ : ℂ) * ∑ p ∈ D ×ˢ D,
        ((h p.1 * h p.2 : ℝ) : ℂ) * (mFourier (-p.1) x * conj (mFourier (-p.2) y)) *
          ((∫ ω, X p.1 ω * X p.2 ω ∂P : ℝ) : ℂ) :=
  integral_spatialTaperedDFT_mul_conj_of_memLp_four hX.memLp_four D h x y

/-- For any `IsIsserlisField`, every tapered spatial periodogram ordinate belongs to `L²(P)`. -/
theorem IsIsserlisField.memLp_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    (hX : IsIsserlisField X P) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    MemLp (fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x) 2 P :=
  memLp_two_spatialTaperedPeriodogram_of_memLp_four hX.memLp_four D h x

/-- **Exact finite-sample tapered periodogram covariance for real Isserlis random fields**:
for every finite domain `D ⊂ ℤ^d`, real taper `h`, and frequencies `x, y ∈ UnitAddTorus d`,
`cov[I_{D, h}(X; x), I_{D, h}(X; y); P] = ‖𝔼[J_{D, h}(X; x) conj(J_{D, h}(X; y))]‖² +
‖𝔼[J_{D, h}(X; x) J_{D, h}(X; y)]‖²`. -/
theorem IsIsserlisField.covariance_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsIsserlisField X P) (D : Finset (d → ℤ))
    (h : (d → ℤ) → ℝ) (x y : UnitAddTorus d) :
    cov[fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x,
        fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y; P] =
      ‖∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
          conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y) ∂P‖ ^ 2 +
        ‖∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x *
          spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) y ∂P‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [covariance_spatialTaperedPeriodogram_wick_decomp hX.memLp_four D h x y]
  simp [hX.integral_mul_four]

/-- **Exact finite-sample tapered periodogram variance for real Isserlis random fields**:
`Var[I_{D, h}(X; x); P] = (𝔼[I_{D, h}(X; x)])² + ‖𝔼[J_{D, h}(X; x)²]‖²`. -/
theorem IsIsserlisField.variance_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsIsserlisField X P) (D : Finset (d → ℤ))
    (h : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    Var[fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x; P] =
      (∫ ω, spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x ∂P) ^ 2 +
        ‖∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x ^ 2 ∂P‖ ^ 2 := by
  have hL2 := hX.memLp_spatialTaperedPeriodogram D h x
  rw [← covariance_self hL2.aemeasurable, hX.covariance_spatialTaperedPeriodogram D h x x,
    integral_spatialTaperedDFT_mul_conj_self D _ (hL2.integrable one_le_two), Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ spatialTaperedPeriodogram_nonneg _ _ _ _)]
  simp_rw [sq (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s _ : ℂ)) x)]

/-- **Universal finite-sample variance lower bound for real Isserlis random fields**:
`(𝔼[I_{D, h}(X; x)])² ≤ Var[I_{D, h}(X; x); P]` for every `D`, `h`, and `x`. -/
theorem IsIsserlisField.sq_integral_le_variance_spatialTaperedPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : IsIsserlisField X P) (D : Finset (d → ℤ))
    (h : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    (∫ ω, spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x ∂P) ^ 2 ≤
      Var[fun ω ↦ spatialTaperedPeriodogram D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x; P] := by
  rw [hX.variance_spatialTaperedPeriodogram D h x]
  linarith [sq_nonneg ‖∫ ω, spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s ω : ℂ)) x ^ 2 ∂P‖]

end IsserlisTaperedCovariance

end ProbabilityTheory
