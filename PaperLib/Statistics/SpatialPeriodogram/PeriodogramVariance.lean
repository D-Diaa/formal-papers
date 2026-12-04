module

public import PaperLib.Statistics.SpatialPeriodogram.WhiteNoise
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Brillinger–Rosenblatt–Guyon Periodogram Asymptotics and Integrated Spectral Consistency

This module establishes the asymptotic covariance, pointwise `L²(P)` inconsistency, and integrated
`L²(P)` consistency of untapered spatial periodograms for second-order stationary real Isserlis
random fields over `[Fintype d]`:

1. **Real spectral density (`realSpectralDensity`)**: real-valued Fourier series
   `∑' k, γ k * (mFourier (-k) x).re` on `UnitAddTorus d`, its exact agreement with the complex
   two-sided Fourier series for even absolutely summable `γ`, evenness, and continuity.
2. **Brillinger–Rosenblatt–Guyon asymptotic covariance and pointwise `L²(P)` inconsistency**:
   `cov[mPeriodogram N (X · ω) x, mPeriodogram N (X · ω) y; P]` converges along
   `Filter.pi fun _ ↦ atTop` to `((if x = y then 1 else 0) + (if x + y = 0 then 1 else 0)) * f(x)²`,
   and the pointwise mean-square error `𝔼[(mPeriodogram N (X · ω) x - f(x))²]` converges to
   `(if 2 x = 0 then 2 else 1) * f(x)² > 0` whenever `f(x) > 0`.
3. **Integrated periodogram `L²(P)` consistency**: for every continuous spectral test function
   `ψ : C(UnitAddTorus d, ℝ)` on `[Nonempty d]`, both the variance and the mean-square error of
   `∫ x, mPeriodogram N (X · ω) x * ψ x` around `∫ x, f(x) * ψ(x)` converge to `0`.

## Main declarations

* `ProbabilityTheory.realSpectralDensity`,
  `ProbabilityTheory.ofReal_realSpectralDensity`,
  `ProbabilityTheory.continuous_realSpectralDensity`
* `ProbabilityTheory.IsIsserlisField.tendsto_covariance_mPeriodogram`,
  `ProbabilityTheory.IsIsserlisField.tendsto_integral_mPeriodogram_sub_sq`,
  `ProbabilityTheory.IsIsserlisField.pos_lim_integral_mPeriodogram_sub_sq`
* `ProbabilityTheory.IsIsserlisField.tendsto_variance_integral_mPeriodogram_mul`,
  `ProbabilityTheory.IsIsserlisField.tendsto_integral_integral_mPeriodogram_mul_sub_sq`
* `ProbabilityTheory.spatialFairCoinMeasure`, `ProbabilityTheory.rademacherSpatialField`,
  `ProbabilityTheory.isSpatialWhiteNoiseL4_rademacherSpatialField`,
  `ProbabilityTheory.not_isIsserlisField_rademacherSpatialField`,
  `ProbabilityTheory.stdGaussianSpatialMeasure`, `ProbabilityTheory.gaussianSpatialField`,
  `ProbabilityTheory.isSpatialWhiteNoiseL4_gaussianSpatialField`,
  `ProbabilityTheory.isIsserlisField_gaussianSpatialField`,
  `ProbabilityTheory.constGaussianSpatialField`,
  `ProbabilityTheory.isIsserlisField_constGaussianSpatialField`,
  `ProbabilityTheory.not_isSpatialWhiteNoiseL4_constGaussianSpatialField`,
  `ProbabilityTheory.nontrivial_witnesses_spatialPeriodogramVariance`
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus PaperLib.UnitAddTorus
open scoped ComplexConjugate ENNReal Finset NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Internal harmonic-analytic, bias–variance, and atomless torus product helpers -/

private lemma volume_diag_antiDiag_eq_zero {d : Type*} [Fintype d] [Nonempty d] :
    (volume : Measure (UnitAddTorus d × UnitAddTorus d))
      {p : UnitAddTorus d × UnitAddTorus d | p.1 = p.2 ∨ p.1 + p.2 = 0} = 0 := by
  have : NullSingletonClass (volume : Measure UnitAddCircle) := inferInstance
  rw [Measure.volume_eq_prod]
  exact measure_mono_null (t := {p | p.2 = p.1} ∪ {p | p.2 = -p.1})
    (fun p hp ↦ hp.imp Eq.symm eq_neg_of_add_eq_zero_right)
    (measure_union_null (Measure.prod_graph_eq_zero measurable_id)
      (Measure.prod_graph_eq_zero measurable_neg))

private lemma integral_sub_const_sq_eq_variance_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hL2 : MemLp Z 2 P) (c : ℝ) :
    ∫ ω, (Z ω - c) ^ 2 ∂P = Var[Z; P] + ((∫ ω, Z ω ∂P) - c) ^ 2 := by
  have hvar := variance_eq_sub (hL2.sub (memLp_const c))
  rw [show (Z - fun _ ↦ c) = fun ω ↦ Z ω - c from rfl,
    variance_sub_const hL2.aestronglyMeasurable c] at hvar
  have hmean : P[fun ω ↦ Z ω - c] = (∫ ω, Z ω ∂P) - c := by
    change ∫ ω, (Z ω - c) ∂P = (∫ ω, Z ω ∂P) - c
    rw [integral_sub (hL2.integrable one_le_two) (integrable_const c), integral_const,
      probReal_univ, one_smul]
  rw [show P[(fun ω ↦ Z ω - c) ^ 2] = ∫ ω, (Z ω - c) ^ 2 ∂P from rfl, hmean] at hvar
  linarith

/-! ### 1. Real spectral density and Brillinger–Rosenblatt–Guyon asymptotics -/

section BrillingerRosenblattGuyon

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]

/-- **Real spectral density** `f(x) = ∑' k : d → ℤ, γ k * (mFourier (-k) x).re` on
`UnitAddTorus d` associated with a real autocovariance sequence `γ : (d → ℤ) → ℝ`. -/
def realSpectralDensity (γ : (d → ℤ) → ℝ) (x : UnitAddTorus d) : ℝ :=
  ∑' k : d → ℤ, γ k * (mFourier (-k) x).re

/-- Definitional unfolding of `realSpectralDensity`. -/
theorem realSpectralDensity_def (γ : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    realSpectralDensity γ x = ∑' k : d → ℤ, γ k * (mFourier (-k) x).re := by rfl

/-- The zero covariance sequence has identically zero real spectral density. -/
@[simp, grind =]
theorem realSpectralDensity_zero (x : UnitAddTorus d) : realSpectralDensity 0 x = 0 := by
  simp [realSpectralDensity_def]

/-- For an even, absolutely summable real covariance sequence `γ`, `realSpectralDensity γ` equals
the full two-sided complex Fourier series `∑' k, (γ k : ℂ) * mFourier (-k) x`. -/
theorem ofReal_realSpectralDensity {γ : (d → ℤ) → ℝ} (hsym : ∀ k, γ (-k) = γ k)
    (hsum : Summable (fun k ↦ |γ k|)) (x : UnitAddTorus d) :
    (realSpectralDensity γ x : ℂ) = ∑' k : d → ℤ, (γ k : ℂ) * mFourier (-k) x := by
  have hsum_cplx : Summable (fun k : d → ℤ ↦ (γ k : ℂ) * mFourier (-k) x) :=
    Summable.of_norm_bounded hsum fun k ↦ by
      rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have him : (∑' k : d → ℤ, (γ k : ℂ) * mFourier (-k) x).im = 0 := by
    have hre_im : (∑' k : d → ℤ, (γ k : ℂ) * mFourier (-k) x).im =
        ∑' k : d → ℤ, γ k * (mFourier (-k) x).im := by
      simpa [Complex.im_ofReal_mul] using Complex.imCLM.map_tsum hsum_cplx
    have hneg_eq : (∑' k : d → ℤ, γ k * (mFourier (-k) x).im) =
        -(∑' k : d → ℤ, γ k * (mFourier (-k) x).im) :=
      ((Equiv.neg (d → ℤ)).tsum_eq _).symm.trans ((tsum_congr fun k ↦ by
        simp only [Equiv.neg_apply, hsym k, neg_neg]
        rw [show mFourier k x = conj (mFourier (-k) x) by rw [mFourier_neg, Complex.conj_conj],
          Complex.conj_im, mul_neg]).trans tsum_neg)
    linarith
  refine Complex.ext ?_ (by rw [Complex.ofReal_im, him])
  rw [Complex.ofReal_re, realSpectralDensity_def]
  simpa [Complex.re_ofReal_mul] using (Complex.reCLM.map_tsum hsum_cplx).symm

/-- `realSpectralDensity γ` is an even function on `UnitAddTorus d`. -/
@[simp, grind =]
theorem realSpectralDensity_neg (γ : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    realSpectralDensity γ (-x) = realSpectralDensity γ x := by
  rw [realSpectralDensity_def, realSpectralDensity_def]
  refine tsum_congr fun k ↦ congrArg (γ k * ·) ?_
  rw [mFourier_neg_apply_neg, Complex.conj_re]

/-- `realSpectralDensity γ` is continuous on `UnitAddTorus d` whenever `Summable (|γ ·|)`. -/
@[fun_prop]
theorem continuous_realSpectralDensity {γ : (d → ℤ) → ℝ} (hsum : Summable (fun k ↦ |γ k|)) :
    Continuous (realSpectralDensity γ) := by
  rw [funext (realSpectralDensity_def γ)]
  refine continuous_tsum (fun k ↦ by fun_prop) hsum fun k x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply (-k) x))

private lemma crossDFT_spatialBox_eq_tsum {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {γ : (d → ℤ) → ℝ} (hX : IsIsserlisField X P)
    (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t)) (N : d → ℕ) (x y : UnitAddTorus d) :
    ∫ ω, spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) x *
        conj (spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) y) ∂P =
      ∑' k : d → ℤ, ((γ k : ℂ) * mFourier (-k) x) *
        (((∏ i : d, (N i : ℂ))⁻¹) *
          ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) (x - y)) := by
  classical
  have hdft := hX.integral_spatialTaperedDFT_mul_conj (spatialBox N) (fun _ ↦ 1) x y
  simp only [Complex.ofReal_one, taperEnergy_spatialBox_const_one, mul_one, one_mul,
    Complex.ofReal_prod, Complex.ofReal_natCast, hcov] at hdft
  rw [hdft, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : (d → ℤ) × (d → ℤ) ↦ p.1 - p.2) (t := spatialLagSet (spatialBox N))
    (fun p hp ↦ sub_mem_spatialLagSet (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2),
    Finset.mul_sum]
  symm; rw [tsum_eq_sum (s := spatialLagSet (spatialBox N))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfib : (∑ p ∈ spatialBox N ×ˢ spatialBox N with p.1 - p.2 = k,
          (mFourier (-p.1) x * conj (mFourier (-p.2) y)) * (γ (p.1 - p.2) : ℂ)) =
        ((γ k : ℂ) * mFourier (-k) x) *
          ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) (x - y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' Prod.snd (fun v ↦ (v + k, v))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
          by rw [← (Finset.mem_filter.mp hp).2, add_sub_cancel]
             exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩)
        (fun v hv ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hv).1⟩,
            add_sub_cancel_left v k⟩)
        (fun p hp ↦ Prod.ext (by rw [← (Finset.mem_filter.mp hp).2, add_sub_cancel]) rfl)
        (fun _ _ ↦ rfl) fun p hp ↦ ?_
      have hpk := (Finset.mem_filter.mp hp).2
      rw [hpk, show p.1 = p.2 + k by rw [← hpk, add_sub_cancel],
        show -(p.2 + k) = -k + -p.2 by ext i; simp [add_comm], mFourier_add,
        mFourier_neg_sub]; ring
    rw [hfib]; ring
  · intro k hk
    rw [Finset.filter_eq_empty_iff.mpr fun v hv hvk ↦
      hk (mem_spatialLagSet.mpr ⟨v + k, hvk, v, hv, add_sub_cancel_left v k⟩),
      Finset.sum_empty, mul_zero, mul_zero]

private lemma norm_sub_overlap_sum_mFourier_le {N : d → ℕ} (hN : ∀ i, 0 < N i) (k : d → ℤ)
    (δ : UnitAddTorus d) :
    ‖((∏ i : d, (N i : ℂ))⁻¹ *
          ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) δ) -
        ((∏ i : d, (N i : ℂ))⁻¹ * ∑ v ∈ spatialBox N, mFourier (-v) δ)‖ ≤
      1 - mBartlettWeight N k ∧
    ‖(∏ i : d, (N i : ℂ))⁻¹ *
        ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) δ‖ ≤ 1 := by
  classical
  have hprod_pos : (0 : ℝ) < ∏ i : d, (N i : ℝ) := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hN i)
  let S := {v ∈ spatialBox N | v + k ∈ spatialBox N}
  have hsub : S ⊆ spatialBox N := Finset.filter_subset _ _
  have hcard_S : (#S : ℝ) = (∏ i : d, (N i : ℝ)) * mBartlettWeight N k := by
    have hta := taperAutocorr_const_one_eq_card_inter (spatialBox N) (-k)
    rw [taperAutocorr_spatialBox_const_one, mBartlettWeight_neg, card_spatialBox,
      Nat.cast_prod] at hta
    have heq_set : spatialBox N ∩ (spatialBox N).image (fun t ↦ t + -k) = S := by
      ext v; simp only [Finset.mem_inter, Finset.mem_image, S, Finset.mem_filter]
      exact ⟨fun ⟨hv, t, ht, hvt⟩ ↦ ⟨hv, by rwa [← hvt, neg_add_cancel_right]⟩,
        fun ⟨hv, hvk⟩ ↦ ⟨hv, v + k, hvk, by abel⟩⟩
    rw [heq_set] at hta
    have hta_re : mBartlettWeight N k = (#S : ℝ) / ∏ i : d, (N i : ℝ) :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_div] using hta)
    rw [hta_re, mul_div_cancel₀ _ hprod_pos.ne']
  have hnorm_prod : ‖∏ i : d, (N i : ℂ)‖ = ∏ i : d, (N i : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.cast_prod, Complex.norm_natCast]
  refine ⟨?_, ?_⟩
  · rw [norm_sub_rev, ← mul_sub, ← Finset.sum_sdiff_eq_sub hsub, norm_mul, norm_inv, hnorm_prod,
      inv_mul_le_iff₀ hprod_pos]
    calc ‖∑ x ∈ spatialBox N \ S, mFourier (-x) δ‖
        ≤ ∑ x ∈ spatialBox N \ S, ‖mFourier (-x) δ‖ := norm_sum_le _ _
      _ = (∏ i : d, (N i : ℝ)) * (1 - mBartlettWeight N k) := by
          rw [Finset.sum_congr rfl fun x _ ↦ norm_mFourier_apply (-x) δ, Finset.sum_const,
            nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hsub,
            Nat.cast_sub (Finset.card_le_card hsub), card_spatialBox, Nat.cast_prod, hcard_S]; ring
  · rw [norm_mul, norm_inv, hnorm_prod, inv_mul_le_iff₀ hprod_pos, mul_one]
    have hcard_le : (#S : ℝ) ≤ ∏ i : d, (N i : ℝ) := by
      rw [← Nat.cast_prod, ← card_spatialBox]; exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact (norm_sum_le _ _).trans ((by simp [norm_mFourier_apply] :
      (∑ v ∈ S, ‖mFourier (-v) δ‖) ≤ (#S : ℝ)).trans hcard_le)

private lemma norm_integral_spatialBox_DFT_mul_conj_le {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {γ : (d → ℤ) → ℝ} (hX : IsIsserlisField X P)
    (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t)) (hsum : Summable (fun k ↦ |γ k|))
    (N : d → ℕ) (x y : UnitAddTorus d) :
    ‖∫ ω, spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) x *
        conj (spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) y) ∂P‖ ≤
      ∑' k : d → ℤ, |γ k| := by
  classical
  by_cases hN : ∀ i : d, 0 < N i
  · rw [crossDFT_spatialBox_eq_tsum hX hcov N x y]
    have hle (k : d → ℤ) : ‖((γ k : ℂ) * mFourier (-k) x) * (((∏ i : d, (N i : ℂ))⁻¹) *
        ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) (x - y))‖ ≤ |γ k| := by
      rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_sub_overlap_sum_mFourier_le hN k (x - y)).2
    have hsf := Summable.of_norm_bounded hsum hle
    exact (norm_tsum_le_tsum_norm hsf.norm).trans (Summable.tsum_le_tsum hle hsf.norm hsum)
  · push Not at hN; obtain ⟨i₀, hi₀⟩ := hN
    have hH0 : taperEnergy (spatialBox N) (fun _ : d → ℤ ↦ (1 : ℂ)) = 0 := by
      rw [taperEnergy_spatialBox_const_one]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.eq_zero_of_le_zero hi₀])
    simp_rw [spatialTaperedDFT_of_taperEnergy_eq_zero hH0, zero_mul, integral_zero, norm_zero]
    exact tsum_nonneg fun k ↦ abs_nonneg (γ k)

private lemma tendsto_integral_spatialBox_DFT_mul_conj {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : (d → ℤ) → ℝ} (hX : IsIsserlisField X P)
    (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t)) (hsum : Summable (fun k ↦ |γ k|))
    (x y : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦
        ∫ ω, spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) x *
          conj (spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) y) ∂P)
      (Filter.pi fun _ ↦ atTop)
      (nhds (({y} : Set (UnitAddTorus d)).indicator
        (fun _ ↦ (realSpectralDensity γ x : ℂ)) x)) := by
  classical
  have hev_pos : ∀ᶠ N : d → ℕ in Filter.pi (fun _ ↦ atTop), ∀ i : d, 0 < N i :=
    eventually_all.mpr fun i ↦ (tendsto_pi.mp tendsto_id i).eventually (eventually_gt_atTop 0)
  let F : (d → ℕ) → (d → ℤ) → ℂ := fun N k ↦
    if ∀ i : d, 0 < N i then ((γ k : ℂ) * mFourier (-k) x) * (((∏ i : d, (N i : ℂ))⁻¹) *
      ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) (x - y)) else 0
  refine Tendsto.congr' (f₁ := fun N ↦ ∑' k, F N k) (by
    filter_upwards [hev_pos] with N hN
    rw [crossDFT_spatialBox_eq_tsum hX hcov N x y]
    exact tsum_congr fun k ↦ ite_eq_left_iff.mpr fun h ↦ absurd hN h) ?_
  have hlim_k (k : d → ℤ) : Tendsto (fun N ↦ F N k) (Filter.pi fun _ ↦ atTop)
      (nhds (((γ k : ℂ) * mFourier (-k) x) *
        (({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℂ) (x - y)))) := by
    suffices hA : Tendsto (fun N : d → ℕ ↦ if ∀ i : d, 0 < N i then
        ((∏ i : d, (N i : ℂ))⁻¹) *
          ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) (x - y) else 0)
        (Filter.pi fun _ ↦ atTop)
        (nhds (({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℂ) (x - y))) by
      refine (hA.const_mul ((γ k : ℂ) * mFourier (-k) x)).congr' ?_
      filter_upwards [hev_pos] with N hN; dsimp only [F]; simp [hN]
    have hbart : Tendsto (fun N : d → ℕ ↦ 1 - mBartlettWeight N k) (Filter.pi fun _ ↦ atTop)
        (nhds 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mBartlettWeight k)
    have hdiff : Tendsto (fun N : d → ℕ ↦ (if ∀ i : d, 0 < N i then
        ((∏ i : d, (N i : ℂ))⁻¹) *
          ∑ v ∈ spatialBox N with v + k ∈ spatialBox N, mFourier (-v) (x - y) else 0) -
        (((∏ i : d, (N i : ℂ))⁻¹) * ∑ v ∈ spatialBox N, mFourier (-v) (x - y)))
        (Filter.pi fun _ ↦ atTop) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun N : d → ℕ ↦ 1 - mBartlettWeight N k) ?_ hbart
      filter_upwards [hev_pos] with N hN
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hN h]
      exact (norm_sub_overlap_sum_mFourier_le hN k (x - y)).1
    have hsum_lim := hdiff.add (tendsto_inv_prod_sum_mFourier_spatialBox (x - y))
    rw [zero_add] at hsum_lim
    exact hsum_lim.congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  have htannery := tendsto_tsum_of_dominated_convergence (f := F) hsum hlim_k
    (Eventually.of_forall fun N k ↦ by
      dsimp only [F]; split_ifs with hN
      · rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (norm_sub_overlap_sum_mFourier_le hN k (x - y)).2
      · rw [norm_zero]; exact abs_nonneg _)
  have hsym : ∀ k, γ (-k) = γ k := fun k ↦ by
    rw [← zero_sub, ← hcov 0 k, show (∫ ω, X 0 ω * X k ω ∂P) = ∫ ω, X k ω * X 0 ω ∂P by
      congr with ω; ring, hcov k 0, sub_zero]
  have htarget : (∑' k : d → ℤ, ((γ k : ℂ) * mFourier (-k) x) *
      (({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℂ) (x - y))) =
      ({y} : Set (UnitAddTorus d)).indicator (fun _ ↦ (realSpectralDensity γ x : ℂ)) x := by
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
        mul_one]
      exact (ofReal_realSpectralDensity hsym hsum x).symm
    · simp [hxy, sub_eq_zero]
  rwa [htarget] at htannery

private lemma cov_mPeriodogram_eq_dft_sq {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsIsserlisField X P) (N : d → ℕ) (x y : UnitAddTorus d) :
    cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) x,
        fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) y; P] =
      ‖∫ ω, spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) x *
          conj (spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) y) ∂P‖ ^ 2 +
        ‖∫ ω, spatialTaperedDFT (spatialBox N) (fun _ ↦ 1) (fun s ↦ (X s ω : ℂ)) x *
          conj (spatialTaperedDFT (spatialBox N) (fun _ ↦ 1)
            (fun s ↦ (X s ω : ℂ)) (-y)) ∂P‖ ^ 2 := by
  simp_rw [← spatialTaperedPeriodogram_spatialBox_const_one,
    show (fun _ : d → ℤ ↦ (1 : ℂ)) = fun _ ↦ ((1 : ℝ) : ℂ) by rfl]
  rw [hX.covariance_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) x y]
  congr 3; refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [spatialTaperedDFT_neg_of_real, Complex.conj_conj]

private lemma tendsto_integral_mPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : (d → ℤ) → ℝ} (hX : IsIsserlisField X P)
    (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t)) (hsum : Summable (fun k ↦ |γ k|))
    (x : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦ ∫ ω, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x ∂P)
      (Filter.pi fun _ ↦ atTop) (nhds (realSpectralDensity γ x)) := by
  classical
  have hdft := tendsto_integral_spatialBox_DFT_mul_conj hX hcov hsum x x
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem] at hdft
  refine ((Complex.continuous_re.tendsto _).comp hdft).congr' (Eventually.of_forall fun N ↦ ?_)
  have hint : Integrable (fun ω ↦ spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1)
      (fun s ↦ (X s ω : ℂ)) x) P := by
    simpa only [Complex.ofReal_one] using
      (hX.memLp_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) x).integrable one_le_two
  simp only [Function.comp_apply, integral_spatialTaperedDFT_mul_conj_self (spatialBox N) _ hint,
    spatialTaperedPeriodogram_spatialBox_const_one, Complex.ofReal_re]

/-- **Brillinger–Rosenblatt–Guyon asymptotic covariance of the spatial periodogram**: for a
second-order stationary real Isserlis random field with absolutely summable
covariance `γ`, `cov[mPeriodogram N (X · ω) x, mPeriodogram N (X · ω) y; P]` converges to
`(({y} : Set (UnitAddTorus d)).indicator 1 x + ({0} : Set (UnitAddTorus d)).indicator 1 (x + y)) *
realSpectralDensity γ x ^ 2` along `Filter.pi fun _ ↦ atTop`. -/
theorem IsIsserlisField.tendsto_covariance_mPeriodogram {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : (d → ℤ) → ℝ} (hX : IsIsserlisField X P)
    (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t)) (hsum : Summable (fun k ↦ |γ k|))
    (x y : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦
        cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) x,
            fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) y; P])
      (Filter.pi fun _ ↦ atTop)
      (nhds ((({y} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) x +
        ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) (x + y)) *
          realSpectralDensity γ x ^ 2)) := by
  classical
  simp_rw [fun N ↦ cov_mPeriodogram_eq_dft_sq hX N x y]
  have h12 := ((tendsto_integral_spatialBox_DFT_mul_conj hX hcov hsum x y).norm.pow
    2).add ((tendsto_integral_spatialBox_DFT_mul_conj hX hcov hsum x (-y)).norm.pow 2)
  have hval : ‖({y} : Set (UnitAddTorus d)).indicator
        (fun _ ↦ (realSpectralDensity γ x : ℂ)) x‖ ^ 2 +
      ‖({-y} : Set (UnitAddTorus d)).indicator
        (fun _ ↦ (realSpectralDensity γ x : ℂ)) x‖ ^ 2 =
      (({y} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) x +
        ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) (x + y)) *
          realSpectralDensity γ x ^ 2 := by
    have ht1 : ‖({y} : Set (UnitAddTorus d)).indicator
        (fun _ ↦ (realSpectralDensity γ x : ℂ)) x‖ ^ 2 =
        ({y} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) x *
          realSpectralDensity γ x ^ 2 := by
      by_cases hxy : x = y <;> simp [hxy, sq_abs]
    have ht2 : ‖({-y} : Set (UnitAddTorus d)).indicator
        (fun _ ↦ (realSpectralDensity γ x : ℂ)) x‖ ^ 2 =
        ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) (x + y) *
          realSpectralDensity γ x ^ 2 := by
      by_cases hny : x = -y
      · simp [hny, sq_abs]
      · simp [hny, show x + y ≠ 0 from fun h0 ↦ hny (eq_neg_of_add_eq_zero_left h0)]
    rw [ht1, ht2, add_mul]
  rwa [hval] at h12

/-- **Pointwise `L²(P)` inconsistency of the spatial periodogram**: for a second-order stationary
real Isserlis random field with absolutely summable covariance `γ`, the pointwise
mean-square error `𝔼[(mPeriodogram N (X · ω) x - realSpectralDensity γ x)²]` converges to
`(1 + ({0} : Set (UnitAddTorus d)).indicator 1 ((2 : ℕ) • x)) * realSpectralDensity γ x ^ 2`. -/
theorem IsIsserlisField.tendsto_integral_mPeriodogram_sub_sq {X : (d → ℤ) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : (d → ℤ) → ℝ} (hX : IsIsserlisField X P)
    (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t)) (hsum : Summable (fun k ↦ |γ k|))
    (x : UnitAddTorus d) :
    Tendsto (fun N : d → ℕ ↦
        ∫ ω, (mPeriodogram N (fun s ↦ (X s ω : ℂ)) x - realSpectralDensity γ x) ^ 2 ∂P)
      (Filter.pi fun _ ↦ atTop)
      (nhds ((1 + ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ)
        ((2 : ℕ) • x)) * realSpectralDensity γ x ^ 2)) := by
  have hL2_per (N : d → ℕ) : MemLp (fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) x) 2 P := by
    simpa only [spatialTaperedPeriodogram_spatialBox_const_one, Complex.ofReal_one] using
      hX.memLp_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) x
  simp_rw [fun N ↦ integral_sub_const_sq_eq_variance_add (hL2_per N) (realSpectralDensity γ x)]
  have hvar := (hX.tendsto_covariance_mPeriodogram hcov hsum x x).congr'
    (Eventually.of_forall fun N ↦ covariance_self (hL2_per N).aemeasurable)
  have htot := hvar.add (((tendsto_integral_mPeriodogram hX hcov hsum x).sub
    (tendsto_const_nhds (x := realSpectralDensity γ x))).pow 2)
  have hval : (({x} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) x +
        ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ) (x + x)) *
      realSpectralDensity γ x ^ 2 + (realSpectralDensity γ x - realSpectralDensity γ x) ^ 2 =
      (1 + ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ)
        ((2 : ℕ) • x)) * realSpectralDensity γ x ^ 2 := by
    simp [two_nsmul]
  rwa [hval] at htot

/-- Whenever `0 < realSpectralDensity γ x`, the asymptotic pointwise mean-square error of the
untapered spatial periodogram is strictly positive. -/
theorem IsIsserlisField.pos_lim_integral_mPeriodogram_sub_sq {γ : (d → ℤ) → ℝ}
    {x : UnitAddTorus d} (hf : 0 < realSpectralDensity γ x) :
    0 < (1 + ({0} : Set (UnitAddTorus d)).indicator (1 : UnitAddTorus d → ℝ)
      ((2 : ℕ) • x)) * realSpectralDensity γ x ^ 2 := by
  by_cases h2x : (2 : ℕ) • x = 0
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h2x), Pi.one_apply]; positivity
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h2x)]; positivity

end BrillingerRosenblattGuyon

/-! ### 2. Mean-square consistency of integrated spatial periodograms -/

section IntegratedPeriodogramConsistency

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]

private lemma mSampleAutocov_real_eq {N : d → ℕ} (Y : (d → ℤ) → ℝ) (k : d → ℤ) :
    mSampleAutocov N (fun s ↦ (Y s : ℂ)) k =
      (((∏ i : d, (N i : ℝ))⁻¹ *
        ∑ p ∈ spatialBox N ×ˢ spatialBox N with p.1 - p.2 = k, Y p.1 * Y p.2 : ℝ) : ℂ) := by
  rw [← spatialTaperedAutocov_spatialBox_const_one, spatialTaperedAutocov_def,
    taperEnergy_spatialBox_const_one, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma mPeriodogram_real_eq_sum_re (N : d → ℕ) (Y : (d → ℤ) → ℝ) (x : UnitAddTorus d) :
    mPeriodogram N (fun s ↦ (Y s : ℂ)) x =
      ∑ k ∈ spatialLagSet (spatialBox N),
        (mFourier (-k) x).re * (mSampleAutocov N (fun s ↦ (Y s : ℂ)) k).re := by
  have hc := congrArg Complex.re
    (ofReal_spatialTaperedPeriodogram_eq_sum (spatialBox N) (fun _ ↦ 1) (fun s ↦ (Y s : ℂ)) x)
  simp only [spatialTaperedPeriodogram_spatialBox_const_one,
    spatialTaperedAutocov_spatialBox_const_one, Complex.ofReal_re, Complex.re_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.mul_re, mSampleAutocov_real_eq, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

private lemma memLp_two_mSampleAutocov_re {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    (hX : IsIsserlisField X P) (N : d → ℕ) (k : d → ℤ) :
    MemLp (fun ω ↦ (mSampleAutocov N (fun s ↦ (X s ω : ℂ)) k).re) 2 P := by
  simp_rw [mSampleAutocov_real_eq, Complex.ofReal_re]
  exact (memLp_finsetSum _ fun _ _ ↦ hX.memLp_two_mul _ _).const_mul _

private lemma integral_mPeriodogram_eq_sum_re {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsIsserlisField X P) (N : d → ℕ) (x : UnitAddTorus d) :
    ∫ ω, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x ∂P =
      ∑ k ∈ spatialLagSet (spatialBox N),
        (mFourier (-k) x).re * ∫ ω, (mSampleAutocov N (fun s ↦ (X s ω : ℂ)) k).re ∂P := by
  simp_rw [mPeriodogram_real_eq_sum_re]
  rw [integral_finsetSum _ fun k _ ↦
    ((memLp_two_mSampleAutocov_re hX N k).const_mul _).integrable one_le_two]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma cov_mPeriodogram_eq_sum_mSampleAutocov {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsIsserlisField X P) (N : d → ℕ) (x y : UnitAddTorus d) :
    cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) x,
        fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) y; P] =
      ∑ k ∈ spatialLagSet (spatialBox N), ∑ l ∈ spatialLagSet (spatialBox N),
        cov[fun ω ↦ (mSampleAutocov N (fun s ↦ (X s ω : ℂ)) k).re,
            fun ω ↦ (mSampleAutocov N (fun s ↦ (X s ω : ℂ)) l).re; P] *
          ((mFourier (-k) x).re * (mFourier (-l) y).re) := by
  simp_rw [mPeriodogram_real_eq_sum_re]
  rw [covariance_fun_sum_fun_sum'
    (fun k _ ↦ (memLp_two_mSampleAutocov_re hX N k).const_mul _)
    (fun l _ ↦ (memLp_two_mSampleAutocov_re hX N l).const_mul _)]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

private lemma memLp_and_integral_mPeriodogram_mul {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsIsserlisField X P) (N : d → ℕ)
    (ψ : C(UnitAddTorus d, ℝ)) :
    MemLp (fun ω ↦ ∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x) 2 P ∧
    (∫ ω, (∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x) ∂P =
      ∫ x : UnitAddTorus d, (∫ ω, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x ∂P) * ψ x) ∧
    (Var[fun ω ↦ ∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x; P] =
      ∫ p : UnitAddTorus d × UnitAddTorus d, ψ p.1 * ψ p.2 *
        cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.1,
            fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.2; P]) := by
  set lags : Finset (d → ℤ) := spatialLagSet (spatialBox N)
  let A : (d → ℤ) → Ω → ℝ := fun k ω ↦ (mSampleAutocov N (fun s ↦ (X s ω : ℂ)) k).re
  let φ : (d → ℤ) → UnitAddTorus d → ℝ := fun k x ↦ (mFourier (-k) x).re * ψ x
  let C : (d → ℤ) → ℝ := fun k ↦ ∫ x : UnitAddTorus d, φ k x
  have hA_L2 : ∀ k, MemLp (A k) 2 P := fun k ↦ memLp_two_mSampleAutocov_re hX N k
  have hφ_int : ∀ k, Integrable (φ k) := fun _ ↦
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hint_eq (ω : Ω) :
      ∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x =
        ∑ k ∈ lags, C k * A k ω := by
    simp_rw [show ∀ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x =
        ∑ k ∈ lags, A k ω * φ k x from fun x ↦ by
      rw [mPeriodogram_real_eq_sum_re N (fun s ↦ X s ω), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [A, φ]; ring]
    rw [integral_finsetSum lags fun k _ ↦ (hφ_int k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; dsimp only [C]; ring
  have hZ_L2 :
      MemLp (fun ω ↦ ∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x) 2 P := by
    simp_rw [hint_eq]; exact memLp_finsetSum lags fun k _ ↦ (hA_L2 k).const_mul (C k)
  refine ⟨hZ_L2, ?_, ?_⟩
  · simp_rw [hint_eq]
    rw [integral_finsetSum lags fun k _ ↦ ((hA_L2 k).const_mul (C k)).integrable one_le_two]
    simp_rw [integral_mPeriodogram_eq_sum_re hX N, Finset.sum_mul,
      show ∀ (x : UnitAddTorus d) (k : d → ℤ),
          (mFourier (-k) x).re * (∫ ω, (mSampleAutocov N (fun s ↦ (X s ω : ℂ)) k).re ∂P) * ψ x =
            (∫ ω, A k ω ∂P) * φ k x from
        fun _ _ ↦ by dsimp only [A, φ]; ring]
    rw [integral_finsetSum lags fun k _ ↦ (hφ_int k).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [integral_const_mul, integral_const_mul]; dsimp only [C]; ring
  · rw [funext hint_eq, variance_fun_sum' (fun k _ ↦ (hA_L2 k).const_mul (C k))]
    have hcov_pt (p : UnitAddTorus d × UnitAddTorus d) :
        ψ p.1 * ψ p.2 * cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.1,
            fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.2; P] =
          ∑ k ∈ lags, ∑ l ∈ lags, cov[A k, A l; P] * (φ k p.1 * φ l p.2) := by
      rw [cov_mPeriodogram_eq_sum_mSampleAutocov hX N p.1 p.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [A, φ]; ring
    simp_rw [hcov_pt]
    have hint_prod (k l : d → ℤ) : Integrable (fun p : UnitAddTorus d × UnitAddTorus d ↦
        cov[A k, A l; P] * (φ k p.1 * φ l p.2)) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [integral_finsetSum lags fun k _ ↦ integrable_finsetSum lags fun l _ ↦ hint_prod k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum lags fun l _ ↦ hint_prod k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, integral_const_mul,
      Measure.volume_eq_prod, integral_prod_mul (φ k) (φ l)]
    dsimp only [C]; ring

/-- **Variance vanishing of integrated spatial periodograms**: for a second-order stationary real
Isserlis random field on `[Nonempty d]` with absolutely summable covariance `γ`, the variance of
`∫ x, mPeriodogram N (X · ω) x * ψ x` converges to `0` for every `ψ : C(UnitAddTorus d, ℝ)`. -/
theorem IsIsserlisField.tendsto_variance_integral_mPeriodogram_mul [Nonempty d]
    {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {γ : (d → ℤ) → ℝ}
    (hX : IsIsserlisField X P) (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t))
    (hsum : Summable (fun k ↦ |γ k|)) (ψ : C(UnitAddTorus d, ℝ)) :
    Tendsto (fun N : d → ℕ ↦
        Var[fun ω ↦ ∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x; P])
      (Filter.pi fun _ ↦ atTop) (nhds 0) := by
  let Γ1 : ℝ := ∑' k : d → ℤ, |γ k|
  let G : (d → ℕ) → UnitAddTorus d × UnitAddTorus d → ℝ := fun N p ↦
    ψ p.1 * ψ p.2 * cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.1,
      fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.2; P]
  simp_rw [fun N ↦ (memLp_and_integral_mPeriodogram_mul hX N ψ).2.2]
  have hG_cont (N : d → ℕ) : Continuous (G N) := by
    simp_rw [G, cov_mPeriodogram_eq_sum_mSampleAutocov hX N]; fun_prop
  have hG_bound (N : d → ℕ) (p : UnitAddTorus d × UnitAddTorus d) :
      ‖G N p‖ ≤ 2 * ‖ψ‖ ^ 2 * Γ1 ^ 2 := by
    dsimp only [G]
    have hcov_le : |cov[fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.1,
        fun ω ↦ mPeriodogram N (fun s ↦ (X s ω : ℂ)) p.2; P]| ≤ 2 * Γ1 ^ 2 := by
      rw [cov_mPeriodogram_eq_dft_sq hX N p.1 p.2, abs_of_nonneg (by positivity)]
      have hb1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_integral_spatialBox_DFT_mul_conj_le hX hcov hsum N p.1 p.2) 2
      have hb2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_integral_spatialBox_DFT_mul_conj_le hX hcov hsum N p.1 (-p.2)) 2
      dsimp only [Γ1]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (ψ.norm_coe_le_norm p.1) (ψ.norm_coe_le_norm p.2)
      (abs_nonneg _) (norm_nonneg ψ)) hcov_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hae_lim : ∀ᵐ p : UnitAddTorus d × UnitAddTorus d ∂volume,
      Tendsto (fun N : d → ℕ ↦ G N p) (Filter.pi fun _ ↦ atTop) (nhds 0) := by
    have hnull : (volume : Measure (UnitAddTorus d × UnitAddTorus d))
        {p : UnitAddTorus d × UnitAddTorus d | ¬ (p.1 ≠ p.2 ∧ p.1 + p.2 ≠ 0)} = 0 :=
      measure_mono_null (fun p hp ↦ by
        by_contra hnot; exact hp ⟨fun h1 ↦ hnot (Or.inl h1), fun h2 ↦ hnot (Or.inr h2)⟩)
        volume_diag_antiDiag_eq_zero
    filter_upwards [ae_iff.mpr hnull] with p hp
    have hcov_lim := hX.tendsto_covariance_mPeriodogram hcov hsum p.1 p.2
    simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp.1),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp.2), add_zero, zero_mul] at hcov_lim
    simpa [G] using hcov_lim.const_mul (ψ p.1 * ψ p.2)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ 2 * ‖ψ‖ ^ 2 * Γ1 ^ 2)
      (Eventually.of_forall fun N ↦ (hG_cont N).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall (hG_bound N)) (integrable_const _) hae_lim

/-- **Mean-square (`L²(P)`) consistency of integrated spatial periodograms**: for a second-order
stationary real Isserlis random field on `[Nonempty d]` with absolutely summable covariance `γ` and
continuous spectral weight `ψ : C(UnitAddTorus d, ℝ)`, the mean-square error of
`∫ x, mPeriodogram N (X · ω) x * ψ x` around `∫ x, realSpectralDensity γ x * ψ x` tends to `0`. -/
theorem IsIsserlisField.tendsto_integral_integral_mPeriodogram_mul_sub_sq [Nonempty d]
    {X : (d → ℤ) → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {γ : (d → ℤ) → ℝ}
    (hX : IsIsserlisField X P) (hcov : ∀ s t, ∫ ω, X s ω * X t ω ∂P = γ (s - t))
    (hsum : Summable (fun k ↦ |γ k|)) (ψ : C(UnitAddTorus d, ℝ)) :
    Tendsto (fun N : d → ℕ ↦
        ∫ ω, ((∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x) -
          ∫ x : UnitAddTorus d, realSpectralDensity γ x * ψ x) ^ 2 ∂P)
      (Filter.pi fun _ ↦ atTop) (nhds 0) := by
  let Z : (d → ℕ) → Ω → ℝ :=
    fun N ω ↦ ∫ x : UnitAddTorus d, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x * ψ x
  let I_f : ℝ := ∫ x : UnitAddTorus d, realSpectralDensity γ x * ψ x
  have hbv (N : d → ℕ) : ∫ ω, ((Z N ω) - I_f) ^ 2 ∂P = Var[Z N; P] + ((∫ ω, Z N ω ∂P) - I_f) ^ 2 :=
    integral_sub_const_sq_eq_variance_add (memLp_and_integral_mPeriodogram_mul hX N ψ).1 I_f
  change Tendsto (fun N : d → ℕ ↦ ∫ ω, ((Z N ω) - I_f) ^ 2 ∂P) _ _
  simp_rw [hbv]
  have hbias_lim :
      Tendsto (fun N : d → ℕ ↦ ∫ ω, Z N ω ∂P) (Filter.pi fun _ ↦ atTop) (nhds I_f) := by
    have hexp (N : d → ℕ) : ∫ ω, Z N ω ∂P =
        ∫ x : UnitAddTorus d, (∫ ω, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x ∂P) * ψ x :=
      (memLp_and_integral_mPeriodogram_mul hX N ψ).2.1
    simp_rw [hexp]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : UnitAddTorus d ↦ (∑' k : d → ℤ, |γ k|) * ‖ψ‖)
      (Eventually.of_forall fun N ↦ ?_)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun x ↦ ?_)
      (integrable_const _)
      (Eventually.of_forall fun x ↦ (tendsto_integral_mPeriodogram hX hcov hsum x).mul_const (ψ x))
    · simp_rw [integral_mPeriodogram_eq_sum_re hX N]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · have hint : Integrable (fun ω ↦ spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1)
          (fun s ↦ (X s ω : ℂ)) x) P := by
        simpa only [Complex.ofReal_one] using
          (hX.memLp_spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) x).integrable one_le_two
      have hIdft : |∫ ω, mPeriodogram N (fun s ↦ (X s ω : ℂ)) x ∂P| ≤ ∑' k : d → ℤ, |γ k| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]
        simp_rw [← spatialTaperedPeriodogram_spatialBox_const_one]
        rw [← integral_spatialTaperedDFT_mul_conj_self (spatialBox N) _ hint]
        exact norm_integral_spatialBox_DFT_mul_conj_le hX hcov hsum N x x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hIdft (ψ.norm_coe_le_norm x) (abs_nonneg _)
        (tsum_nonneg fun k ↦ abs_nonneg (γ k))
  have htot := (hX.tendsto_variance_integral_mPeriodogram_mul hcov hsum ψ).add
    ((hbias_lim.sub (tendsto_const_nhds (x := I_f))).pow 2)
  have hzero : (0 : ℝ) + (I_f - I_f) ^ 2 = 0 := by ring
  rwa [hzero] at htot

end IntegratedPeriodogramConsistency

/-! ### 3. Planar Rademacher and Gaussian spatial white-noise witnesses -/

section Witnesses

/-- Infinite fair-coin product probability measure on `(Fin 2 → ℤ) → Bool`. -/
def spatialFairCoinMeasure : Measure ((Fin 2 → ℤ) → Bool) :=
  Measure.infinitePi fun _ : Fin 2 → ℤ ↦
    bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `spatialFairCoinMeasure`. -/
theorem spatialFairCoinMeasure_def :
    spatialFairCoinMeasure = Measure.infinitePi fun _ : Fin 2 → ℤ ↦
      bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := by rfl

/-- `spatialFairCoinMeasure` is a probability measure on `(Fin 2 → ℤ) → Bool`. -/
instance instIsProbabilityMeasureSpatialFairCoinMeasure :
    IsProbabilityMeasure spatialFairCoinMeasure := by
  rw [spatialFairCoinMeasure_def]; infer_instance

/-- Planar Rademacher spatial random field `X s ω = ±1` on `(Fin 2 → ℤ) → Bool`. -/
def rademacherSpatialField (s : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) → Bool) : ℝ := if ω s then 1 else -1

/-- Pointwise evaluation of `rademacherSpatialField`. -/
@[simp, grind =]
theorem rademacherSpatialField_apply (s : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) → Bool) :
    rademacherSpatialField s ω = if ω s then 1 else -1 := by rfl

/-- `rademacherSpatialField` satisfies `IsSpatialWhiteNoiseL4` with `σSq = 1` and `μ4 = 1`
(excess fourth cumulant `κ4 = -2 ≠ 0`). -/
theorem isSpatialWhiteNoiseL4_rademacherSpatialField :
    IsSpatialWhiteNoiseL4 rademacherSpatialField spatialFairCoinMeasure 1 1 := by
  let ν : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  rw [isSpatialWhiteNoiseL4_iff]
  refine ⟨iIndepFun_infinitePi (P := fun _ : Fin 2 → ℤ ↦ ν) (X := fun _ ↦ φ) (fun _ ↦ hφ),
    fun s ↦ MemLp.of_bound (hφ.comp (measurable_pi_apply s)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, rademacherSpatialField_apply]; cases ω s <;> norm_num),
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hmap := Measure.infinitePi_map_eval (fun _ : Fin 2 → ℤ ↦ ν) s
    rw [show (∫ ω, rademacherSpatialField s ω ∂spatialFairCoinMeasure) = ∫ b, φ b ∂ν by
      rw [← hmap, integral_map (measurable_pi_apply s).aemeasurable hφ.aestronglyMeasurable]; rfl,
      integral_bernoulliMeasure]
    simp [φ]; norm_num
  · simp_rw [show ∀ ω, (rademacherSpatialField s ω) ^ 2 = 1 from fun ω ↦ by
      rw [rademacherSpatialField_apply]; cases ω s <;> norm_num]; simp
  · simp_rw [show ∀ ω, (rademacherSpatialField s ω) ^ 4 = 1 from fun ω ↦ by
      rw [rademacherSpatialField_apply]; cases ω s <;> norm_num]; simp

/-- `rademacherSpatialField` fails `IsIsserlisField` (`𝔼[X_0⁴] = 1 ≠ 3 = 3 (𝔼[X_0²])²`). -/
theorem not_isIsserlisField_rademacherSpatialField :
    ¬ IsIsserlisField rademacherSpatialField spatialFairCoinMeasure := by
  intro hIss
  have hw := isSpatialWhiteNoiseL4_rademacherSpatialField
  have h4 := hIss.integral_mul_four 0 0 0 0
  rw [show ∫ ω, rademacherSpatialField 0 ω * rademacherSpatialField 0 ω *
        rademacherSpatialField 0 ω * rademacherSpatialField 0 ω ∂spatialFairCoinMeasure = 1 by
      simpa only [show ∀ r : ℝ, r * r * r * r = r ^ 4 from fun _ ↦ by ring] using
        hw.integral_pow_four_eq 0,
    show ∫ ω, rademacherSpatialField 0 ω * rademacherSpatialField 0 ω ∂spatialFairCoinMeasure = 1 by
      simpa only [sq] using hw.integral_sq_eq 0] at h4
  norm_num at h4

/-- Infinite product standard Gaussian probability measure on `(Fin 2 → ℤ) → ℝ`. -/
def stdGaussianSpatialMeasure : Measure ((Fin 2 → ℤ) → ℝ) :=
  Measure.infinitePi fun _ : Fin 2 → ℤ ↦ gaussianReal 0 1

/-- Definitional unfolding of `stdGaussianSpatialMeasure`. -/
theorem stdGaussianSpatialMeasure_def :
    stdGaussianSpatialMeasure = Measure.infinitePi fun _ : Fin 2 → ℤ ↦ gaussianReal 0 1 := by rfl

/-- `stdGaussianSpatialMeasure` is a probability measure on `(Fin 2 → ℤ) → ℝ`. -/
instance instIsProbabilityMeasureStdGaussianSpatialMeasure :
    IsProbabilityMeasure stdGaussianSpatialMeasure := by
  rw [stdGaussianSpatialMeasure_def]; infer_instance

/-- Coordinate evaluation standard Gaussian spatial field on `(Fin 2 → ℤ) → ℝ`. -/
def gaussianSpatialField (s : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) → ℝ) : ℝ := ω s

/-- Pointwise evaluation of `gaussianSpatialField`. -/
@[simp, grind =]
theorem gaussianSpatialField_apply (s : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) → ℝ) :
    gaussianSpatialField s ω = ω s := by rfl

/-- `gaussianSpatialField` satisfies `IsSpatialWhiteNoiseL4` with `σSq = 1` and `μ4 = 3`
(vanishing excess fourth cumulant `κ4 = 0`). -/
theorem isSpatialWhiteNoiseL4_gaussianSpatialField :
    IsSpatialWhiteNoiseL4 gaussianSpatialField stdGaussianSpatialMeasure 1 3 := by
  have heval (s : Fin 2 → ℤ) {g : ℝ → ℝ} (hg : Continuous g) :
      ∫ ω, g (ω s) ∂stdGaussianSpatialMeasure = ∫ x, g x ∂gaussianReal 0 1 := by
    have hmap := Measure.infinitePi_map_eval (fun _ : Fin 2 → ℤ ↦ gaussianReal 0 1) s
    rw [← stdGaussianSpatialMeasure_def] at hmap
    rw [← hmap, integral_map (measurable_pi_apply s).aemeasurable hg.aestronglyMeasurable]
  rw [isSpatialWhiteNoiseL4_iff]
  refine ⟨iIndepFun_infinitePi (P := fun _ : Fin 2 → ℤ ↦ gaussianReal 0 1)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id),
    fun s ↦ (memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : Fin 2 → ℤ ↦ gaussianReal 0 1) s),
    fun s ↦ by simpa [gaussianSpatialField_apply] using (heval s continuous_id).trans (by simp),
    fun s ↦ ?_, fun s ↦ ?_⟩
  · have h2 := TauCeti.Probability.integral_sq_gaussianReal 0 1
    simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at h2
    exact (heval s (continuous_pow 2)).trans h2
  · have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
    exact (heval s (continuous_pow 4)).trans h4

/-- `gaussianSpatialField` satisfies `IsIsserlisField` on `stdGaussianSpatialMeasure`. -/
theorem isIsserlisField_gaussianSpatialField :
    IsIsserlisField gaussianSpatialField stdGaussianSpatialMeasure :=
  isSpatialWhiteNoiseL4_gaussianSpatialField.isIsserlisField_of_eq (by norm_num)

/-- Spatially constant standard Gaussian random field `X s ω = ω 0` on `(Fin 2 → ℤ) → ℝ`. -/
def constGaussianSpatialField : (Fin 2 → ℤ) → ((Fin 2 → ℤ) → ℝ) → ℝ :=
  fun _ ω ↦ ω 0

/-- Pointwise evaluation of `constGaussianSpatialField`. -/
@[simp, grind =]
theorem constGaussianSpatialField_apply (s : Fin 2 → ℤ) (ω : (Fin 2 → ℤ) → ℝ) :
    constGaussianSpatialField s ω = ω 0 := by rfl

/-- `constGaussianSpatialField` satisfies `IsIsserlisField` on `stdGaussianSpatialMeasure`
(`𝔼[ω_0⁴] = 3 = 3 (𝔼[ω_0²])²`). -/
theorem isIsserlisField_constGaussianSpatialField :
    IsIsserlisField constGaussianSpatialField stdGaussianSpatialMeasure := by
  have hg := isIsserlisField_gaussianSpatialField
  rw [isIsserlisField_iff]
  exact ⟨fun _ ↦ hg.memLp_four 0, fun _ ↦ hg.integral_eq_zero 0,
    fun _ _ _ _ ↦ hg.integral_mul_four 0 0 0 0⟩

/-- `constGaussianSpatialField` fails `IsSpatialWhiteNoiseL4` for every `(σSq, μ4)` because distinct
sites share unit cross-moment (`𝔼[X_0 X_{e_0}] = 1 ≠ 0`) while fourth moment equals `3 ≠ 0`. -/
theorem not_isSpatialWhiteNoiseL4_constGaussianSpatialField (σSq μ4 : ℝ) :
    ¬ IsSpatialWhiteNoiseL4 constGaussianSpatialField stdGaussianSpatialMeasure σSq μ4 := by
  intro hwn
  have hg := isSpatialWhiteNoiseL4_gaussianSpatialField
  have he_ne : (0 : Fin 2 → ℤ) ≠ ![1, 0] := fun h ↦ by
    have := congr_fun h 0; simp at this
  have hcross := hwn.integral_mul_two 0 ![1, 0]
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr he_ne)] at hcross
  have hsq : ∫ ω, constGaussianSpatialField 0 ω *
      constGaussianSpatialField ![1, 0] ω ∂stdGaussianSpatialMeasure = 1 := by
    simpa only [constGaussianSpatialField_apply, gaussianSpatialField_apply, sq] using
      hg.integral_sq_eq 0
  linarith

/-- Domain-authentic `[Nontrivial]` four-way separation witnesses:
1. `rademacherSpatialField` satisfies `IsSpatialWhiteNoiseL4` and fails `IsIsserlisField`;
2. `gaussianSpatialField` satisfies both `IsSpatialWhiteNoiseL4` and `IsIsserlisField`;
3. `constGaussianSpatialField` satisfies `IsIsserlisField` and fails `IsSpatialWhiteNoiseL4`. -/
theorem nontrivial_witnesses_spatialPeriodogramVariance :
    (Nontrivial ((Fin 2 → ℤ) → Bool) ∧
      IsSpatialWhiteNoiseL4 rademacherSpatialField spatialFairCoinMeasure 1 1 ∧
      ¬ IsIsserlisField rademacherSpatialField spatialFairCoinMeasure) ∧
    (Nontrivial ((Fin 2 → ℤ) → ℝ) ∧
      IsSpatialWhiteNoiseL4 gaussianSpatialField stdGaussianSpatialMeasure 1 3 ∧
      IsIsserlisField gaussianSpatialField stdGaussianSpatialMeasure ∧
      IsIsserlisField constGaussianSpatialField stdGaussianSpatialMeasure ∧
      ∀ σSq μ4, ¬ IsSpatialWhiteNoiseL4 constGaussianSpatialField
        stdGaussianSpatialMeasure σSq μ4) :=
  ⟨⟨inferInstance, isSpatialWhiteNoiseL4_rademacherSpatialField,
    not_isIsserlisField_rademacherSpatialField⟩,
   ⟨inferInstance, isSpatialWhiteNoiseL4_gaussianSpatialField,
    isIsserlisField_gaussianSpatialField,
    isIsserlisField_constGaussianSpatialField,
    not_isSpatialWhiteNoiseL4_constGaussianSpatialField⟩⟩

end Witnesses

end ProbabilityTheory
