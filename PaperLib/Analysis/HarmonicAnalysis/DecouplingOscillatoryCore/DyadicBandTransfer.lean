module

public import PaperLib.Analysis.PDE.DispersiveDivergence.FractalMaximalKernel
public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.DispersiveFrostmanTransfer

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dyadic Frequency-Shell $N$-Elimination for Dispersive Maximal Operators

This module eliminates the Gaussian regularization cutoff parameter $N$ in Frostman maximal
estimates for radial-phase dispersive operators on `EuclideanSpace ℝ (Fin n)` by decomposing into
dyadic frequency shells and expanding the Gaussian cutoff in a periodic Fourier series on
$[1/16, 2]$, under standard Lean axioms.

## Main definitions

No new public data types are introduced; all results operate on
`PaperLib.DispersiveDivergence.DispersiveSobolevSpace`,
`PaperLib.DispersiveDivergence.smoothRadialDispersiveOp`,
`PaperLib.DispersiveDivergence.fourierDispersiveOp`,
`PaperLib.DispersiveDivergence.dispersiveDivergenceDim`, and `MeasureTheory.IsFrostmanMeasure`.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` theorems:
  `schwartz_maximal_of_dyadic_band_maximal`, `dispersiveDivergenceDim_le_of_dyadic_band_maximal`,
  `dispersiveDivergenceDim_le_of_dyadic_band_l2_maximal`.

## References

* L. Carleson, *Some analytic problems related to statistical mechanics*, Lecture Notes in Math.
  779, Springer (1980), 5–45.
* P. Sjölin, *Regularity of solutions to the Schrödinger equation*, Duke Math. J. 55 (1987),
  699–715.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped SchwartzMap

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.DispersiveDivergence

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma norm_exp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma measurable_oscPhase {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ) (t : ℝ) (x : Euc n) :
    Measurable fun ξ : Euc n ↦ Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) :=
  Complex.continuous_exp.measurable.comp <| measurable_const.mul <|
    Complex.continuous_ofReal.measurable.comp <|
      (continuous_const.inner continuous_id).measurable.add
        (measurable_const.mul (hψ.comp continuous_norm.measurable))

private lemma measurable_gaussianCutoff {n : ℕ} (N : ℕ) :
    Measurable fun ξ : Euc n ↦ dispersiveGaussianCutoff N ξ := by
  simp_rw [dispersiveGaussianCutoff_apply]
  exact Real.continuous_exp.measurable.comp (((continuous_norm.pow 2).div_const _).neg.measurable)

private def schwartzFreqRep {n : ℕ} (s : ℝ) (φ : 𝓢(Euc n, ℂ)) :
    DispersiveSobolevSpace n s :=
  physFourierCLE n s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)

private lemma schwartzFreqRep_ae_fourier {n : ℕ} (s : ℝ) (φ : 𝓢(Euc n, ℂ)) :
    (schwartzFreqRep (n := n) s φ : Euc n → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
  filter_upwards [physFourierCLE_toBesselPotentialSpaceCLM_ae s φ] with ξ hξ
  rw [schwartzFreqRep, hξ, SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  have hchar : Complex.exp (-(Complex.I * ⟪y, ξ⟫_ℝ)) =
      (𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, inner_smul_right]; congr 1
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hchar, Circle.smul_def, smul_eq_mul]

private lemma integrable_schwartz_fourier_scaled {n : ℕ} (φ : 𝓢(Euc n, ℂ)) :
    Integrable (fun ξ : Euc n ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) volume := by
  let ψSch : 𝓢(Euc n, ℂ) := 𝓕 φ
  have hemb : MeasurableEmbedding (fun ξ : Euc n ↦ (2 * Real.pi)⁻¹ • ξ) :=
    (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ (inv_ne_zero two_pi_pos.ne')).measurableEmbedding
  have hmap : Measure.map (fun ξ : Euc n ↦ (2 * Real.pi)⁻¹ • ξ) volume =
      ENNReal.ofReal (|((2 * Real.pi)⁻¹) ^ n|⁻¹) • volume := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (μ := (volume : Measure (Euc n))) (inv_ne_zero two_pi_pos.ne')
  rw [show (fun ξ : Euc n ↦ ψSch ((2 * Real.pi)⁻¹ • ξ)) =
      (ψSch : Euc n → ℂ) ∘ (fun ξ ↦ (2 * Real.pi)⁻¹ • ξ) from rfl,
    ← hemb.integrable_map_iff, hmap]
  exact ψSch.integrable.smul_measure ENNReal.ofReal_ne_top

private lemma iSup_Ioo_eNorm_eq_rat {δ₀ : ℝ} (qSeq : ℕ → ℚ)
    (hqSeq : Function.Surjective qSeq) {g : ℝ → ℂ} (hg : Continuous g) :
    (⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖g t‖ₑ) =
      ⨆ k : ℕ, if (qSeq k : ℝ) ∈ Set.Ioo (-δ₀) δ₀ then ‖g (qSeq k)‖ₑ else 0 := by
  refine le_antisymm (iSup₂_le fun t ht ↦ le_of_forall_lt fun r hr ↦ ?_) (iSup_le fun k ↦ ?_)
  · obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
      (isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_eNorm.comp hg))) ⟨t, ht, hr⟩
    obtain ⟨k, rfl⟩ := hqSeq q
    exact lt_of_lt_of_le (by simp only [hq.1, ↓reduceIte]; exact hq.2) (le_iSup (fun j : ℕ ↦
      if (qSeq j : ℝ) ∈ Set.Ioo (-δ₀) δ₀ then ‖g (qSeq j)‖ₑ else 0) k)
  · split_ifs with hk
    · exact le_iSup₂ (f := fun t _ ↦ ‖g t‖ₑ) (qSeq k : ℝ) hk
    · exact bot_le

private lemma measurable_iSup_Ioo_eNorm {n : ℕ} (δ₀ : ℝ) {F : ℝ → Euc n → ℂ}
    (hFt : ∀ x, Continuous fun t ↦ F t x) (hFx : ∀ t, Continuous fun x ↦ F t x) :
    Measurable fun x : Euc n ↦ ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖F t x‖ₑ := by
  obtain ⟨qSeq, hqSeq⟩ := exists_surjective_nat ℚ
  rw [show (fun x : Euc n ↦ ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖F t x‖ₑ) =
      fun x : Euc n ↦ ⨆ k : ℕ, if (qSeq k : ℝ) ∈ Set.Ioo (-δ₀) δ₀ then ‖F (qSeq k) x‖ₑ else 0
      from funext fun x ↦ iSup_Ioo_eNorm_eq_rat qSeq hqSeq (hFt x)]
  refine Measurable.iSup fun k ↦ ?_
  by_cases hk : (qSeq k : ℝ) ∈ Set.Ioo (-δ₀) δ₀
  · simp only [hk, ↓reduceIte]; exact (continuous_eNorm.comp (hFx (qSeq k : ℝ))).measurable
  · simp only [hk, ↓reduceIte, measurable_const]

/-! ### Dyadic Frequency-Shell $N$-Elimination and $H^s$ Summation -/

private def dyadicRamp (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

private lemma continuous_dyadicRamp : Continuous dyadicRamp :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))

private lemma dyadicRamp_eq_one {r : ℝ} (hr : r ≤ 1) : dyadicRamp r = 1 := by
  unfold dyadicRamp; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma dyadicRamp_eq_zero {r : ℝ} (hr : 2 ≤ r) : dyadicRamp r = 0 := by
  unfold dyadicRamp; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private def dyadicShellWeight {n : ℕ} (k : ℕ) (ξ : Euc n) : ℝ :=
  if k = 0 then dyadicRamp ‖ξ‖
  else dyadicRamp (‖ξ‖ / (2 : ℝ) ^ k) - dyadicRamp (‖ξ‖ / (2 : ℝ) ^ (k - 1))

private lemma continuous_dyadicShellWeight {n : ℕ} (k : ℕ) :
    Continuous (dyadicShellWeight (n := n) k) := by
  unfold dyadicShellWeight; by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]; exact continuous_dyadicRamp.comp continuous_norm
  · simp only [hk, ↓reduceIte]; exact (continuous_dyadicRamp.comp (continuous_norm.div_const _)).sub
      (continuous_dyadicRamp.comp (continuous_norm.div_const _))

private lemma dyadicShellWeight_nonneg {n : ℕ} (k : ℕ) (ξ : Euc n) :
    0 ≤ dyadicShellWeight k ξ := by
  unfold dyadicShellWeight; by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]; exact le_max_left _ _
  · simp only [hk, ↓reduceIte, sub_nonneg]
    exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left
      (norm_nonneg _) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1))) 2))

private lemma dyadicShellWeight_le_one {n : ℕ} (k : ℕ) (ξ : Euc n) :
    dyadicShellWeight k ξ ≤ 1 := by
  unfold dyadicShellWeight; by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]; exact max_le zero_le_one (min_le_left _ _)
  · simp only [hk, ↓reduceIte]
    have h1 : dyadicRamp (‖ξ‖ / (2 : ℝ) ^ k) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 : 0 ≤ dyadicRamp (‖ξ‖ / (2 : ℝ) ^ (k - 1)) := le_max_left _ _; linarith

private lemma dyadicShellWeight_support {n : ℕ} (k : ℕ) :
    Function.support (dyadicShellWeight (n := n) k) ⊆ {ξ | (k = 0 → ‖ξ‖ ≤ 2) ∧
        (0 < k → (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1))} := by
  intro ξ hξ; rw [Function.mem_support] at hξ; by_cases hk : k = 0
  · subst hk; refine ⟨fun _ ↦ by_contra fun hgt ↦ hξ (by
      simpa [dyadicShellWeight] using dyadicRamp_eq_zero (not_le.mp hgt).le), fun h ↦ by omega⟩
  · refine ⟨fun h ↦ absurd h hk, fun _ ↦ ⟨by_contra fun hlt ↦ hξ ?_, by_contra fun hgt ↦ hξ ?_⟩⟩
    · have h1 : ‖ξ‖ / (2 : ℝ) ^ (k - 1) ≤ 1 := (div_le_one (by positivity)).mpr (not_le.mp hlt).le
      have h2 := (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1))).trans h1
      rw [dyadicShellWeight, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        dyadicRamp_eq_one h1, dyadicRamp_eq_one h2, sub_self]
    · have h1 : 2 ≤ ‖ξ‖ / (2 : ℝ) ^ k :=
        (le_div_iff₀ (by positivity)).mpr (by simpa [pow_succ, mul_comm] using (not_le.mp hgt).le)
      have h2 := h1.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)))
      rw [dyadicShellWeight, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        dyadicRamp_eq_zero h1, dyadicRamp_eq_zero h2, sub_self]

private lemma hasSum_dyadicShellWeight {n : ℕ} (ξ : Euc n) :
    HasSum (fun k : ℕ ↦ dyadicShellWeight k ξ) 1 := by
  have hsum : ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), dyadicShellWeight k ξ =
      dyadicRamp (‖ξ‖ / (2 : ℝ) ^ K) := fun K ↦ by
    induction K with
    | zero => simp [dyadicShellWeight]
    | succ K ih => rw [Finset.sum_range_succ, ih]; simp [dyadicShellWeight]
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ‖ξ‖ one_lt_two
  refine (hasSum_iff_tendsto_nat_of_nonneg (dyadicShellWeight_nonneg · ξ) 1).mpr
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K + 1, fun N hN ↦ ?_⟩))
  cases N with
  | zero => omega
  | succ M =>
      dsimp only; rw [hsum M]; exact (dyadicRamp_eq_one ((div_le_one (by positivity)).mpr
        (hK.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))))).symm

private def gaussianBump : ContDiffBump (33 / 32 : ℝ) where
  rIn := 31 / 32
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma gaussianBump_zero_of_not_mem {u : ℝ} (hu : u < 1 / 32 ∨ 65 / 32 < u) :
    gaussianBump u = 0 := by
  by_contra hne; have hmem : u ∈ Function.support (gaussianBump : ℝ → ℝ) := hne
  rw [gaussianBump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
  dsimp [gaussianBump] at hmem; rcases hu with h1 | h2 <;> linarith

private lemma deriv_gaussianBump_zero {u : ℝ} (hu : u < 1 / 32 ∨ 65 / 32 < u) :
    deriv (gaussianBump : ℝ → ℝ) u = 0 := by
  have hev : (gaussianBump : ℝ → ℝ) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    rcases hu with h1 | h2
    · filter_upwards [Iio_mem_nhds h1] with v hv; exact gaussianBump_zero_of_not_mem (Or.inl hv)
    · filter_upwards [Ioi_mem_nhds h2] with v hv; exact gaussianBump_zero_of_not_mem (Or.inr hv)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv2_gaussianBump_zero_of_lt {u : ℝ} (hu : u < 1 / 32) :
    deriv (deriv (gaussianBump : ℝ → ℝ)) u = 0 := by
  have hev : deriv (gaussianBump : ℝ → ℝ) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hu] with v hv; exact deriv_gaussianBump_zero (Or.inl hv)
  rw [hev.deriv_eq, deriv_const]

private def bumpMod (a u : ℝ) : ℝ := gaussianBump u * Real.exp (-a * u)

private def bumpMod' (a u : ℝ) : ℝ :=
  (deriv (gaussianBump : ℝ → ℝ) u - a * gaussianBump u) * Real.exp (-a * u)

private def bumpMod'' (a u : ℝ) : ℝ :=
  (deriv (deriv (gaussianBump : ℝ → ℝ)) u - 2 * a * deriv (gaussianBump : ℝ → ℝ) u +
    a ^ 2 * gaussianBump u) * Real.exp (-a * u)

section PeriodicBumpFourier
local instance instFactPosThree : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩

private noncomputable def bumpFourierH (a : ℝ) : AddCircle (3 : ℝ) → ℂ :=
  AddCircle.liftIco 3 0 (fun u ↦ (bumpMod a u : ℂ))

private lemma exp_neg_div_mul_le {a k : ℝ} (_ha : 0 ≤ a) (_hk : 0 < k) :
    (a / k) * Real.exp (-a / k) ≤ 1 := by
  rw [show -a / k = -(a / k) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (a / k)])

private lemma bumpFourier_ibp {m : ℤ} (hm : m ≠ 0) {u u' : ℝ → ℝ} (hu0 : u 0 = 0) (hu3 : u 3 = 0)
    (hd : ∀ x, HasDerivAt u (u' x) x) (hu'c : Continuous u')
    (c : ℂ) (hc : c = 2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) / 3) :
    (∫ x in (0 : ℝ)..3, (u x : ℂ) * (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ))) =
      -c⁻¹ * ∫ x in (0 : ℝ)..3, (u' x : ℂ) * (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) := by
  have hm_neg : ((-m : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)
  have hc_ne : c ≠ 0 := by
    rw [hc]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hm_neg) (by norm_num)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 3)
    (fun x _ ↦ (hd x).ofReal_comp) (fun x _ ↦ by
      have hd0 := (hasDerivAt_fourier (3 : ℝ) (-m) x).div_const c
      rwa [show 2 * ↑Real.pi * Complex.I * ↑(-m) / ↑(3 : ℝ) * (fourier (-m))
          ((x : ℝ) : AddCircle (3 : ℝ)) / c = (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) by
        rw [hc]; push_cast; field_simp [hc_ne, hm_neg]] at hd0)
    ((Complex.continuous_ofReal.comp hu'c).intervalIntegrable 0 3)
    (((fourier (-m)).continuous.comp continuous_quotient_mk').intervalIntegrable 0 3)
  rw [hu0, hu3, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, zero_sub] at h
  change (∫ x in (0 : ℝ)..3, (u x : ℂ) * (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ))) = _ at h
  rw [h, show (∫ x in (0 : ℝ)..3, (u' x : ℂ) * ((fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) / c)) =
      c⁻¹ * ∫ x in (0 : ℝ)..3, (u' x : ℂ) * (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring]; ring

private lemma exists_uniform_fourier_bound_bumpMod :
    ∃ (M₀ C₄ : ℝ), 0 ≤ M₀ ∧ 0 ≤ C₄ ∧ ∀ {a : ℝ}, 0 ≤ a → Continuous (bumpFourierH a) ∧
      (∀ m : ℤ, ‖fourierCoeff (bumpFourierH a) m‖ ≤ if m = 0 then M₀ else C₄ / (m : ℝ) ^ 2) := by
  let b0 : ℝ → ℝ := gaussianBump; let b1 := deriv b0; let b2 := deriv b1
  have hcd : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) b0 := gaussianBump.contDiff (n := (2 : ℕ∞))
  have hcd1 : ContDiff ℝ (1 : ℕ∞) b1 := (contDiff_succ_iff_deriv.mp hcd).2.2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcd.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcd1.continuous_deriv (by norm_num)).continuousOn
  let M_b : ℝ := max (max M₀ M₁) (max M₂ 0)
  have hMb_nn : 0 ≤ M_b := le_max_of_le_right (le_max_right _ _)
  have hMb : ∀ u ∈ Set.Icc (0 : ℝ) 3, |b0 u| ≤ M_b ∧ |b1 u| ≤ M_b ∧ |b2 u| ≤ M_b := fun u hu ↦
    ⟨(Real.norm_eq_abs _ ▸ hM₀ u hu).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
     (Real.norm_eq_abs _ ▸ hM₁ u hu).trans (le_trans (le_max_right _ _) (le_max_left _ _)),
     (Real.norm_eq_abs _ ▸ hM₂ u hu).trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩
  let C₄ : ℝ := (3 / (2 * Real.pi)) ^ 2 * (4161 * M_b)
  refine ⟨M_b, C₄, hMb_nn, by positivity, fun {a} ha ↦ ?_⟩
  have hb0 : gaussianBump 0 = 0 := gaussianBump_zero_of_not_mem (Or.inl (by norm_num))
  have hb3 : gaussianBump 3 = 0 := gaussianBump_zero_of_not_mem (Or.inr (by norm_num))
  refine ⟨AddCircle.liftIco_continuous (by simp [bumpMod, hb0, hb3])
    (Complex.continuous_ofReal.comp (hcd.continuous.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn, fun m ↦ ?_⟩
  rw [fourierCoeff_eq_intervalIntegral (bumpFourierH a) m 0, zero_add, show (∫ x in (0 : ℝ)..3,
      (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) • bumpFourierH a ((x : ℝ) : AddCircle (3 : ℝ))) =
      ∫ x in (0 : ℝ)..3, (bumpMod a x : ℂ) * (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) from by
    have hcomp : ({3} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc (0 : ℝ) 3)) := by
      rw [mem_ae_iff, compl_compl]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioc, hcomp] with
      x hx hxne; dsimp only [bumpFourierH]; rw [AddCircle.liftIco_coe_apply
        (by rw [zero_add]; exact ⟨hx.1.le, lt_of_le_of_ne hx.2 hxne⟩), smul_eq_mul, mul_comm]]
  have hexp : ∀ u, 1 / 32 ≤ u → Real.exp (-a * u) ≤ 1 ∧ a * Real.exp (-a * u) ≤ 32 ∧
      a ^ 2 * Real.exp (-a * u) ≤ 4096 := fun u hu ↦ by
    have hle : Real.exp (-a * u) ≤ Real.exp (-a / 32) := Real.exp_le_exp.mpr (by nlinarith)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (exp_neg_div_mul_le ha (by norm_num : (0 : ℝ) < 64)) 2
    rw [mul_pow, one_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-a / 64) = -a / 32 by norm_num; ring] at hsq
    exact ⟨Real.exp_le_one_iff.mpr (by nlinarith), (mul_le_mul_of_nonneg_left hle ha).trans
      (by have := exp_neg_div_mul_le ha (by norm_num : (0 : ℝ) < 32); nlinarith),
      (mul_le_mul_of_nonneg_left hle (sq_nonneg a)).trans (by nlinarith)⟩
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, neg_zero]
    rw [show (∫ x in (0 : ℝ)..3, (bumpMod a x : ℂ) * (fourier (0 : ℤ))
        ((x : ℝ) : AddCircle (3 : ℝ))) = ∫ x in (0 : ℝ)..3, (bumpMod a x : ℂ) by simp,
      Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖∫ x in (0 : ℝ)..3, (bumpMod a x : ℂ)‖ ≤ 3 * M_b := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_b) fun x hx ↦ ?_).trans_eq
        (by rw [sub_zero, abs_of_pos (by norm_num), mul_comm])
      rw [Set.uIoc_of_le (by norm_num)] at hx; rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp [bumpMod]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rcases lt_or_ge x (1 / 32) with hx_lt | hx_ge
      · rw [gaussianBump_zero_of_not_mem (Or.inl hx_lt), abs_zero, zero_mul]; exact hMb_nn
      · exact (mul_le_of_le_one_right (abs_nonneg _)
          (hexp x hx_ge).1).trans (hMb x ⟨hx.1.le, hx.2⟩).1
    linarith
  · simp only [hm, ↓reduceIte]; set c : ℂ := 2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) / 3
    have hd1 : ∀ x, HasDerivAt (bumpMod a) (bumpMod' a x) x := fun x ↦
      ((hcd.differentiable (by norm_num) x).hasDerivAt.mul (by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-a)).exp)).congr_deriv
        (by dsimp [bumpMod', b0, b1]; ring_nf)
    have hd2 : ∀ x, HasDerivAt (bumpMod' a) (bumpMod'' a x) x := fun x ↦
      ((((hcd1.differentiable (by norm_num) x).hasDerivAt).sub ((hcd.differentiable (by norm_num)
        x).hasDerivAt.const_mul a)).mul (by simpa [mul_comm] using
          ((hasDerivAt_id x).const_mul (-a)).exp)).congr_deriv
        (by dsimp [bumpMod'', b0, b1, b2]; ring_nf)
    rw [Complex.real_smul, bumpFourier_ibp hm (by simp [bumpMod, hb0]) (by simp [bumpMod, hb3]) hd1
        (((hcd.continuous_deriv (by norm_num)).sub (hcd.continuous.const_mul a)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))) c rfl,
      bumpFourier_ibp hm
        (by rw [bumpMod', hb0, deriv_gaussianBump_zero (Or.inl (by norm_num))]; ring)
        (by rw [bumpMod', hb3, deriv_gaussianBump_zero (Or.inr (by norm_num))]; ring) hd2
        ((((hcd1.continuous_deriv (by norm_num)).sub ((hcd.continuous_deriv (by norm_num)).const_mul
          (2 * a))).add (hcd.continuous.const_mul (a ^ 2))).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))) c rfl]
    have hbd2 : ∀ u ∈ Set.Icc (0 : ℝ) 3, |bumpMod'' a u| ≤ 4161 * M_b := fun u hu ↦ by
      rcases lt_or_ge u (1 / 32) with hu_lt | hu_ge
      · rw [bumpMod'', gaussianBump_zero_of_not_mem (Or.inl hu_lt),
          deriv_gaussianBump_zero (Or.inl hu_lt), deriv2_gaussianBump_zero_of_lt hu_lt]
        simp only [mul_zero, sub_self, add_zero, neg_mul, zero_mul, abs_zero]; positivity
      · obtain ⟨h1, h2, h3⟩ := hexp u hu_ge; obtain ⟨hb0', hb1', hb2'⟩ := hMb u hu
        have htri : |b2 u - 2 * a * b1 u + a ^ 2 * b0 u| ≤
            |b2 u| + 2 * a * |b1 u| + a ^ 2 * |b0 u| :=
          (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ha]))
            (by rw [abs_mul, abs_of_nonneg (sq_nonneg a)]))
        dsimp [bumpMod'']; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ (|b2 u| + 2 * a * |b1 u| + a ^ 2 * |b0 u|) * Real.exp (-a * u) :=
                mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
          _ = |b2 u| * Real.exp (-a * u) + 2 * |b1 u| * (a * Real.exp (-a * u)) +
              |b0 u| * (a ^ 2 * Real.exp (-a * u)) := by ring
          _ ≤ M_b * 1 + 2 * M_b * 32 + M_b * 4096 := by gcongr
          _ = 4161 * M_b := by ring
    have hnorm : ‖∫ x in (0 : ℝ)..3, (bumpMod'' a x : ℂ) *
        (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ))‖ ≤ 3 * (4161 * M_b) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4161 * M_b) fun x hx ↦
        ?_).trans_eq (by rw [sub_zero, abs_of_pos (by norm_num), mul_comm])
      rw [Set.uIoc_of_le (by norm_num)] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_coe_apply,
        show (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / ((3 : ℝ) : ℂ) : ℂ) =
          ((2 * Real.pi * ((-m : ℤ) : ℝ) * x / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hbd2 x ⟨hx.1.le, hx.2⟩
    have hcn : ‖c⁻¹‖ = 3 / (2 * Real.pi * |(m : ℝ)|) := by
      rw [norm_inv, show ‖c‖ = 2 * Real.pi * |(m : ℝ)| / 3 from by
        dsimp [c]
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
          Complex.norm_ofNat, Int.cast_neg, abs_neg], inv_div]
    rw [show (((1 / 3 : ℝ) : ℂ)) * (-c⁻¹ * (-c⁻¹ * ∫ x in (0 : ℝ)..3, (bumpMod'' a x : ℂ) *
        (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)))) = (((1 / 3 : ℝ) : ℂ)) * (c⁻¹) ^ 2 *
        ∫ x in (0 : ℝ)..3, (bumpMod'' a x : ℂ) *
          (fourier (-m)) ((x : ℝ) : AddCircle (3 : ℝ)) by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_pow, hcn]
    calc (1 / 3 : ℝ) * (3 / (2 * Real.pi * |(m : ℝ)|)) ^ 2 * _
        ≤ (1 / 3 : ℝ) * (3 / (2 * Real.pi * |(m : ℝ)|)) ^ 2 * (3 * (4161 * M_b)) := by gcongr
      _ = C₄ / (m : ℝ) ^ 2 := by
          have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
          dsimp [C₄]; rw [div_pow, mul_pow, sq_abs]; field_simp [hm_ne, Real.pi_ne_zero]

private lemma summable_coeffBound_int {M₀ C₄ : ℝ} :
    Summable (fun m : ℤ ↦ if m = 0 then M₀ else C₄ / (m : ℝ) ^ 2) := by
  have hnat : Summable (fun k : ℕ ↦ C₄ / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C₄).congr fun k ↦ by rw [mul_one_div]
  refine summable_int_iff_summable_nat_and_neg.mpr
    ⟨(summable_nat_add_iff 1).mp <| hnat.congr fun k ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity))]; norm_cast,
     (summable_nat_add_iff 1).mp <| hnat.congr fun k ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Int.cast_neg, neg_sq]; norm_cast⟩

private lemma fourier_series_exp_neg_mul {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Set.Icc (1 / 16 : ℝ) 2) :
    HasSum (fun m : ℤ ↦ fourierCoeff (bumpFourierH a) m *
        Complex.exp (2 * Real.pi * Complex.I * m * u / 3)) (Real.exp (-a * u) : ℂ) := by
  obtain ⟨_, _, _, _, hfour⟩ := exists_uniform_fourier_bound_bumpMod
  obtain ⟨hH_cont, hbd⟩ := hfour ha
  have heval := (hasSum_fourier_series_of_summable (f := ⟨bumpFourierH a, hH_cont⟩)
      (Summable.of_norm_bounded summable_coeffBound_int hbd)).map
    (AddMonoidHom.mk' (fun (F : C(AddCircle (3 : ℝ), ℂ)) ↦ F ((u : ℝ) : AddCircle (3 : ℝ)))
      (fun _ _ ↦ rfl)) (continuous_eval.comp (continuous_id.prodMk continuous_const))
  have hH_val : bumpFourierH a ((u : ℝ) : AddCircle (3 : ℝ)) = (Real.exp (-a * u) : ℂ) := by
    have h1 : gaussianBump u = 1 := gaussianBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [gaussianBump]
      constructor <;> linarith [hu.1, hu.2])
    rw [show bumpFourierH a ((u : ℝ) : AddCircle (3 : ℝ)) = bumpMod a u by
      dsimp only [bumpFourierH]; exact AddCircle.liftIco_coe_apply
        (by rw [zero_add]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩), bumpMod, h1, one_mul]
  change HasSum (fun m : ℤ ↦ (fourierCoeff (bumpFourierH a) m • fourier m)
      ((u : ℝ) : AddCircle (3 : ℝ))) (bumpFourierH a ((u : ℝ) : AddCircle (3 : ℝ))) at heval
  rw [hH_val] at heval; refine heval.congr_fun fun m ↦ ?_
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fourier_coe_apply]; push_cast; rfl

end PeriodicBumpFourier

private lemma rpow_tsum_le_tsum_rpow_of_hasSum_one {ι : Type*}
    {p : ℝ} (hp : 1 ≤ p) {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : HasSum w 1)
    (f : ι → ℝ≥0∞) :
    (∑' i, ENNReal.ofReal (w i) * f i) ^ p ≤ ∑' i, ENNReal.ofReal (w i) * (f i) ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, ENNReal.ofReal (w i) * f i) ^ p ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * (f i) ^ p := fun s ↦ by
    by_cases htop : ∃ i ∈ s, 0 < w i ∧ f i = ⊤
    · obtain ⟨i, hi_mem, hi_pos, hi_top⟩ := htop
      refine le_top.trans_eq (eq_top_iff.mpr (le_trans (by
        rw [hi_top, ENNReal.top_rpow_of_pos hp_pos,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr hi_pos).ne'])
        (Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (w j) * (f j) ^ p)
          (fun _ _ ↦ bot_le) hi_mem))).symm
    · push Not at htop; set S : ℝ := ∑ i ∈ s, w i
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hw_nn i
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · have hwi0 : ∀ i ∈ s, w i = 0 := fun i hi ↦ le_antisymm
          (by have := Finset.single_le_sum (fun j _ ↦ hw_nn j) hi; linarith) (hw_nn i)
        rw [Finset.sum_eq_zero fun i hi ↦ by simp [hwi0 i hi], ENNReal.zero_rpow_of_pos hp_pos]
        exact bot_le
      · let a : ι → ℝ := fun i ↦ if w i = 0 then 0 else (f i).toReal
        have ha_nn : ∀ i ∈ s, a i ∈ Set.Ici (0 : ℝ) :=
          fun i _ ↦ by dsimp [a]; split_ifs <;> simp [ENNReal.toReal_nonneg]
        have hconv := (convexOn_rpow hp).map_sum_le (t := s) (w := fun i ↦ w i / S) (p := a)
          (fun i _ ↦ div_nonneg (hw_nn i) hS_nn)
          (by rw [← Finset.sum_div, div_self hS_pos.ne']) ha_nn
        simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hconv
        rw [Real.div_rpow (Finset.sum_nonneg fun i hi ↦
          mul_nonneg (hw_nn i) (ha_nn i hi)) hS_nn] at hconv
        have hSp : S ^ p ≤ S := by
          rw [show S ^ p = S ^ (p - 1) * S from by
            conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hS_pos, Real.rpow_one]]
          exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one hS_nn
            (sum_le_hasSum s (fun i _ ↦ hw_nn i) hw_sum) (sub_nonneg.mpr hp))
            hS_nn).trans_eq (one_mul S)
        have hreal : (∑ i ∈ s, w i * a i) ^ p ≤ ∑ i ∈ s, w i * (a i) ^ p :=
          ((mul_le_mul_of_nonneg_right hconv (Real.rpow_nonneg hS_nn p)).trans'
            (by rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos p).ne'])).trans
            ((mul_le_mul_of_nonneg_left hSp (div_nonneg (Finset.sum_nonneg fun i hi ↦
              mul_nonneg (hw_nn i) (Real.rpow_nonneg (ha_nn i hi) p)) hS_nn)).trans_eq
              (div_mul_cancel₀ _ hS_pos.ne'))
        have h_term : ∀ (r : ℝ), 0 ≤ r →
            ∀ i ∈ s, ENNReal.ofReal (w i) * (f i) ^ r = ENNReal.ofReal (w i * (a i) ^ r) :=
          fun r hr i hi ↦ by
            by_cases hwi : w i = 0
            · simp [hwi]
            · rw [show a i = (f i).toReal by simp [a, ite_eq_right, hwi], ENNReal.ofReal_mul
                (hw_nn i), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr,
                ENNReal.ofReal_toReal (htop i hi (lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)))]
        rw [Finset.sum_congr rfl fun i hi ↦ by simpa using h_term 1 zero_le_one i hi,
          ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hw_nn i) (ha_nn i hi),
          ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i hi ↦
            mul_nonneg (hw_nn i) (ha_nn i hi)) hp_pos.le,
          Finset.sum_congr rfl (h_term p hp_pos.le),
          ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            mul_nonneg (hw_nn i) (Real.rpow_nonneg (ha_nn i hi) p)]
        exact ENNReal.ofReal_le_ofReal hreal
  refine le_of_forall_lt fun r hr ↦ ?_
  have hrp : r ^ (1 / p) < ∑' i, ENNReal.ofReal (w i) * f i := by
    have := ENNReal.rpow_lt_rpow hr (show 0 < 1 / p by positivity)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at this
  rw [tsum_eq_iSup_sum] at hrp; obtain ⟨s, hs⟩ := lt_iSup_iff.mp hrp
  have hs' := ENNReal.rpow_lt_rpow hs hp_pos
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hs'
  exact hs'.trans_le ((hfin s).trans (sum_le_tsum s))

private lemma sobolev_dyadic_shell_l2_le {n : ℕ} (s : ℝ) (φ : 𝓢(Euc n, ℂ)) (k : ℕ) :
    (∫ ξ : Euc n, ‖(dyadicShellWeight k ξ : ℂ) *
        (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) ≤
      max 1 ((5 : ℝ) ^ (-s)) * max 1 ((4 : ℝ) ^ s) * (2 * Real.pi) ^ n *
        ((2 : ℝ) ^ k) ^ (-2 * s) * ‖schwartzFreqRep (n := n) s φ‖ ^ 2 := by
  let F₀ : Euc n → ℂ := fun ξ ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)
  have hF₀ := schwartzFreqRep_ae_fourier (n := n) s φ
  have hsob : ‖schwartzFreqRep (n := n) s φ‖ ^ 2 =
      ∫ ξ : Euc n, (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖F₀ ξ‖ ^ 2 := by
    rw [norm_sobolev_sq]; exact integral_congr_ae (by filter_upwards [hF₀] with ξ hξ; rw [hξ])
  have hint_l : Integrable (fun ξ : Euc n ↦ ‖(dyadicShellWeight k ξ : ℂ) * F₀ ξ‖ ^ 2) volume :=
    (((Complex.continuous_ofReal.comp (continuous_dyadicShellWeight k)).mul ((𝓕 φ).continuous.comp
      (continuous_const_smul (2 * Real.pi)⁻¹))).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Euc n) ((2 : ℝ) ^ (k + 1))) fun ξ hξ ↦ by
          have hχ0 : dyadicShellWeight k ξ ≠ 0 := fun h0 ↦ by apply hξ; simp [h0]
          have hmem := dyadicShellWeight_support k hχ0; rw [Metric.mem_closedBall, dist_zero_right]
          by_cases hk : k = 0
          · rw [hk]; exact (hmem.1 hk).trans (by norm_num)
          · exact (hmem.2 (Nat.pos_of_ne_zero hk)).2)
  set C_s : ℝ := max 1 ((5 : ℝ) ^ (-s)) * max 1 ((4 : ℝ) ^ s)
  have hint_r : Integrable (fun ξ : Euc n ↦ C_s * (2 * Real.pi) ^ n * ((2 : ℝ) ^ k) ^ (-2 * s) *
      ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖F₀ ξ‖ ^ 2)) volume :=
    ((sobolev_integrable_weighted_sq (schwartzFreqRep (n := n) s φ)).congr
      (by filter_upwards [hF₀] with ξ hξ; exact congrArg _ (by rw [hξ]))).const_mul _
  have hCs_4 : (4 : ℝ) ^ s ≤ C_s := by
    simpa only [one_mul] using mul_le_mul (le_max_left 1 ((5 : ℝ) ^ (-s)))
      (le_max_right 1 ((4 : ℝ) ^ s)) (by positivity) (by positivity)
  have hCs_5 : (5 : ℝ) ^ (-s) ≤ C_s := by
    simpa only [mul_one] using mul_le_mul (le_max_right 1 ((5 : ℝ) ^ (-s)))
      (le_max_left 1 ((4 : ℝ) ^ s)) zero_le_one (by positivity)
  have hpt : ∀ ξ : Euc n, ‖(dyadicShellWeight k ξ : ℂ) * F₀ ξ‖ ^ 2 ≤ C_s * (2 * Real.pi) ^ n *
      ((2 : ℝ) ^ k) ^ (-2 * s) * ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖F₀ ξ‖ ^ 2) := fun ξ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicShellWeight_nonneg k ξ), mul_pow]
    by_cases hχ : dyadicShellWeight k ξ = 0
    · simp only [hχ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]; positivity
    · have hsupp := dyadicShellWeight_support k hχ
      have hχ2 : (dyadicShellWeight k ξ) ^ 2 ≤ 1 := by
        nlinarith [dyadicShellWeight_nonneg k ξ, dyadicShellWeight_le_one k ξ]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h1ξ : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hweight : ((2 : ℝ) ^ k) ^ (2 * s) ≤ C_s * (1 + ‖ξ‖ ^ 2) ^ s := by
        rcases le_or_gt 0 s with hs | hs
        · by_cases hk : k = 0
          · subst hk; simp only [pow_zero, Real.one_rpow]
            exact (Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs).trans
              (le_mul_of_one_le_left (Real.rpow_nonneg h1ξ.le s)
                (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)))
          · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
            have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ 4 * (1 + ‖ξ‖ ^ 2) := by
              rw [show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) from by
                rw [← pow_succ', Nat.sub_add_cancel hk_pos], mul_pow]
              nlinarith [pow_le_pow_left₀ (by positivity) (hsupp.2 hk_pos).1 2]
            have hrp := Real.rpow_le_rpow (by positivity) hsq hs
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul h2k.le,
              show ((2 : ℕ) : ℝ) * s = 2 * s by norm_num] at hrp
            exact hrp.trans (mul_le_mul_of_nonneg_right hCs_4 (Real.rpow_nonneg h1ξ.le s))
        · have hhi : ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1) := by
            by_cases hk : k = 0
            · subst hk; simpa using hsupp.1 rfl
            · exact (hsupp.2 (Nat.pos_of_ne_zero hk)).2
          have hsq : 1 + ‖ξ‖ ^ 2 ≤ 5 * ((2 : ℝ) ^ k) ^ 2 := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have h1 : ‖ξ‖ ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 := by
              rw [← pow_succ' 2 k]; exact pow_le_pow_left₀ (norm_nonneg _) hhi 2
            rw [mul_pow] at h1; nlinarith
          have hrp := Real.rpow_le_rpow h1ξ.le hsq (neg_pos.mpr hs).le
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ k) 2,
            ← Real.rpow_mul h2k.le] at hrp
          have h1 := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg h2k.le (2 * s))
          rw [mul_left_comm (((2 : ℝ) ^ k) ^ (2 * s)) ((5 : ℝ) ^ (-s)), ← Real.rpow_add h2k,
            show 2 * s + ((2 : ℕ) : ℝ) * (-s) = 0 by push_cast; ring,
            Real.rpow_zero, mul_one] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1ξ.le s)
          rw [mul_assoc, ← Real.rpow_add h1ξ, neg_add_cancel, Real.rpow_zero, mul_one] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hCs_5 (Real.rpow_nonneg h1ξ.le s))
      have h1_le : 1 ≤ C_s * ((2 : ℝ) ^ k) ^ (-2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
        have hm := mul_le_mul_of_nonneg_left hweight (Real.rpow_nonneg h2k.le (-2 * s))
        rw [← Real.rpow_add h2k, show -2 * s + 2 * s = 0 by ring, Real.rpow_zero] at hm
        linarith only [hm]
      have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := (pow_pos two_pi_pos n).ne'
      calc (dyadicShellWeight k ξ) ^ 2 * ‖F₀ ξ‖ ^ 2 ≤ 1 * ‖F₀ ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hχ2 (sq_nonneg _)
        _ ≤ (C_s * ((2 : ℝ) ^ k) ^ (-2 * s) * (1 + ‖ξ‖ ^ 2) ^ s) * ‖F₀ ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
        _ = _ := by field_simp [hpi_ne]
  exact (integral_mono hint_l hint_r hpt).trans_eq (by rw [integral_const_mul, ← hsob])

private lemma eNorm_le_tsum_of_hasSum {ι : Type*} {f : ι → ℂ} {v : ℂ} (h : HasSum f v) :
    ‖v‖ₑ ≤ ∑' i : ι, ‖f i‖ₑ :=
  le_of_tendsto ((continuous_eNorm.tendsto v).comp h)
    (Eventually.of_forall fun s ↦ (eNorm_sum_le s f).trans (sum_le_tsum s))

private lemma summable_two_pow_neg {ε₀ : ℝ} (hε : 0 < ε₀) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) * ε₀)) := by
  have hr : (2 : ℝ) ^ (-ε₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  refine (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) (-ε₀)) hr).congr fun k ↦ ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε₀)) k, ← Real.rpow_mul (by norm_num)]; congr 1; ring

private lemma hasSum_prod_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) ∧
      HasSum (fun p : α × β ↦ f p.1 * g p.2) ((∑' a, f a) * ∑' b, g b) := by
  have hs : Summable (fun p : α × β ↦ f p.1 * g p.2) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf_nn p.1) (hg_nn p.2)).mpr
      ⟨fun a ↦ hg.mul_left (f a), by simp_rw [tsum_mul_left]; exact hf.mul_right (∑' b, g b)⟩
  exact ⟨hs, hf.hasSum.mul hg.hasSum hs⟩

private noncomputable def dyadicPhase {n : ℕ} (k : ℕ) (ξ : Euc n) : ℝ :=
  if k = 0 then ‖ξ‖ ^ 2 / 4 + 1 else ‖ξ‖ ^ 2 / ((2 : ℝ) ^ (k + 1)) ^ 2

private noncomputable def dyadicBandFn {n : ℕ} (φ : 𝓢(Euc n, ℂ)) (km : ℕ × ℤ) (ξ : Euc n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (km.2 : ℂ) * (dyadicPhase km.1 ξ : ℂ) / 3) *
    ((dyadicShellWeight km.1 ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ))

private lemma continuous_dyadicBandFn {n : ℕ} (φ : 𝓢(Euc n, ℂ)) (km : ℕ × ℤ) :
    Continuous (dyadicBandFn φ km) := by
  have hu : Continuous (dyadicPhase km.1 : Euc n → ℝ) := by
    unfold dyadicPhase; split_ifs
    · exact ((continuous_norm.pow 2).div_const 4).add continuous_const
    · exact (continuous_norm.pow 2).div_const _
  exact (Complex.continuous_exp.comp (((continuous_const.mul
    (Complex.continuous_ofReal.comp hu))).div_const _)).mul
    ((Complex.continuous_ofReal.comp (continuous_dyadicShellWeight km.1)).mul
      ((𝓕 φ).continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹)))

private lemma support_dyadicBandFn {n : ℕ} (φ : 𝓢(Euc n, ℂ)) (km : ℕ × ℤ) :
    Function.support (dyadicBandFn φ km) ⊆
      {ξ | (km.1 = 0 → ‖ξ‖ ≤ 2) ∧
        (0 < km.1 → (2 : ℝ) ^ (km.1 - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (km.1 + 1))} :=
  fun ξ hξ ↦ dyadicShellWeight_support km.1 (fun h0 ↦ by apply hξ; simp [dyadicBandFn, h0])

private lemma hasCompactSupport_dyadicBandFn {n : ℕ} (φ : 𝓢(Euc n, ℂ)) (km : ℕ × ℤ) :
    HasCompactSupport (dyadicBandFn φ km) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euc n) ((2 : ℝ) ^ (km.1 + 1))) fun ξ hξ ↦ by
      have hmem := support_dyadicBandFn φ km hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hk : km.1 = 0
      · rw [hk]; exact (hmem.1 hk).trans (by norm_num)
      · exact (hmem.2 (Nat.pos_of_ne_zero hk)).2

private lemma norm_dyadicBandFn {n : ℕ} (φ : 𝓢(Euc n, ℂ)) (km : ℕ × ℤ) (ξ : Euc n) :
    ‖dyadicBandFn φ km ξ‖ =
      ‖(dyadicShellWeight km.1 ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ := by
  dsimp [dyadicBandFn]
  rw [norm_mul, show (2 * Real.pi * Complex.I * (km.2 : ℂ) * (dyadicPhase km.1 ξ : ℂ) / 3 : ℂ) =
      ((2 * Real.pi * (km.2 : ℝ) * dyadicPhase km.1 ξ / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_fourierDispersiveOp_time {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {g : Euc n → ℂ} (hg : Integrable g volume) (x : Euc n) :
    Continuous fun t : ℝ ↦ fourierDispersiveOp ψ t g x := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_fourierDispersiveOp hψ hg).comp
      (continuous_id.prodMk continuous_const)

private lemma continuous_fourierDispersiveOp_space {n : ℕ} {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {g : Euc n → ℂ} (hg : Integrable g volume) (t : ℝ) :
    Continuous fun x : Euc n ↦ fourierDispersiveOp ψ t g x := by
  simpa only [Function.comp_def, id_eq] using
    (continuous_fourierDispersiveOp hψ hg).comp
      (continuous_const.prodMk continuous_id)

private noncomputable def bumpScale (N k : ℕ) : ℝ :=
  if k = 0 then 4 / (((N + 1 : ℕ) : ℝ) ^ 2)
  else ((2 : ℝ) ^ (k + 1)) ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2)

private noncomputable def bumpPref (N k : ℕ) : ℝ :=
  if k = 0 then Real.exp (4 / (((N + 1 : ℕ) : ℝ) ^ 2)) else 1

section ShellFourier
local instance instFactPosThree' : Fact ((0 : ℝ) < 3) := ⟨by norm_num⟩

private lemma bumpPref_le_exp4 (N k : ℕ) : bumpPref N k ≤ Real.exp 4 := by
  dsimp [bumpPref]; split_ifs
  · exact Real.exp_le_exp.mpr (div_le_self (by norm_num)
      (by exact_mod_cast Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)))
  · exact Real.one_le_exp (by norm_num)

private noncomputable def bumpM₀ : ℝ := Classical.choose exists_uniform_fourier_bound_bumpMod

private noncomputable def bumpC₄ : ℝ :=
  Classical.choose (Classical.choose_spec exists_uniform_fourier_bound_bumpMod)

private lemma bumpM₀_C₄_spec : 0 ≤ bumpM₀ ∧ 0 ≤ bumpC₄ ∧ ∀ {a : ℝ}, 0 ≤ a →
    Continuous (bumpFourierH a) ∧ (∀ m : ℤ, ‖fourierCoeff (bumpFourierH a) m‖ ≤
      if m = 0 then bumpM₀ else bumpC₄ / (m : ℝ) ^ 2) :=
  Classical.choose_spec (Classical.choose_spec exists_uniform_fourier_bound_bumpMod)

private noncomputable def coeffBd (m : ℤ) : ℝ :=
  if m = 0 then bumpM₀ + 1 else bumpC₄ / (m : ℝ) ^ 2

private lemma coeffBd_nonneg (m : ℤ) : 0 ≤ coeffBd m := by
  have ⟨h0, h4, _⟩ := bumpM₀_C₄_spec; dsimp [coeffBd]; split_ifs <;> positivity

private lemma summable_coeffBd : Summable coeffBd := summable_coeffBound_int

private noncomputable def mFour : ℝ := ∑' m : ℤ, coeffBd m

private lemma mFour_def : mFour = ∑' m : ℤ, coeffBd m := rfl

private lemma mFour_pos : 0 < mFour :=
  lt_of_lt_of_le (by have := bumpM₀_C₄_spec.1; dsimp [coeffBd]; positivity)
    (summable_coeffBd.le_tsum 0 fun _ _ ↦ coeffBd_nonneg _)

private lemma fourierCoeff_bump_le (N k : ℕ) (m : ℤ) :
    ‖fourierCoeff (bumpFourierH (bumpScale N k)) m‖ ≤ coeffBd m := by
  have ha : 0 ≤ bumpScale N k := by dsimp [bumpScale]; split_ifs <;> positivity
  have h := (bumpM₀_C₄_spec.2.2 ha).2 m; dsimp [coeffBd]; split_ifs with hm0
  · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hm0 h0)] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hm0)] at h; exact h

private lemma shell_fourier_pointwise_hasSum {n : ℕ} (φ : 𝓢(Euc n, ℂ)) {ψ : ℝ → ℝ}
    (N k : ℕ) (t : ℝ) (x ξ : Euc n) :
    HasSum (fun m : ℤ ↦ ((bumpPref N k : ℂ) * fourierCoeff (bumpFourierH (bumpScale N k)) m) *
        (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * dyadicBandFn φ (k, m) ξ))
      ((dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ((dyadicShellWeight k ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ))) := by
  by_cases hχ : dyadicShellWeight k ξ = 0
  · simp [dyadicBandFn, hχ, hasSum_zero]
  · have hsupp := dyadicShellWeight_support k hχ
    have hu_mem : dyadicPhase k ξ ∈ Set.Icc (1 / 16 : ℝ) 2 := by
      by_cases hk : k = 0
      · have hsq : ‖ξ‖ ^ 2 ≤ 4 := by nlinarith [hsupp.1 hk, norm_nonneg ξ]
        simp only [dyadicPhase, hk, ↓reduceIte]; exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by linarith⟩
      · have hbd := hsupp.2 (Nat.pos_of_ne_zero hk); simp only [dyadicPhase, hk, ↓reduceIte]
        have hden : (0 : ℝ) < ((2 : ℝ) ^ (k + 1)) ^ 2 := by positivity
        have hlo : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ 16 * ‖ξ‖ ^ 2 := by
          rw [show (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) from by
            rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring, mul_pow]
          nlinarith [pow_le_pow_left₀ (by positivity) hbd.1 2]
        exact ⟨(div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hden).mpr (by linarith),
          ((div_le_one hden).mpr (pow_le_pow_left₀ (norm_nonneg _) hbd.2 2)).trans (by norm_num)⟩
    have haNk : 0 ≤ bumpScale N k := by dsimp [bumpScale]; split_ifs <;> positivity
    have hgeq : (dispersiveGaussianCutoff (N + 1) ξ : ℂ) =
        (bumpPref N k : ℂ) * (Real.exp (-bumpScale N k * dyadicPhase k ξ) : ℂ) := by
      rw [dispersiveGaussianCutoff_apply]; by_cases hk : k = 0
      · simp only [bumpPref, bumpScale, dyadicPhase, hk, ↓reduceIte, ← Complex.ofReal_mul,
          ← Real.exp_add]; congr 2; ring
      · simp only [bumpPref, bumpScale, dyadicPhase, hk, ↓reduceIte, Complex.ofReal_one, one_mul]
        congr 2; field_simp
    have hs0 := HasSum.mul_left ((bumpPref N k : ℂ) * (Complex.exp (Complex.I *
      ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * ((dyadicShellWeight k ξ : ℂ) *
        (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)))) (fourier_series_exp_neg_mul haNk hu_mem)
    rw [show (bumpPref N k : ℂ) * (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
          ((dyadicShellWeight k ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ))) *
          (Real.exp (-bumpScale N k * dyadicPhase k ξ) : ℂ) =
        (dispersiveGaussianCutoff (N + 1) ξ : ℂ) * Complex.exp (Complex.I *
          ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * ((dyadicShellWeight k ξ : ℂ) *
          (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) by rw [hgeq]; ring] at hs0
    refine hs0.congr fun s ↦ Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [dyadicBandFn]; ring

private lemma shell_fourier_expansion_hasSum {n : ℕ} (φ : 𝓢(Euc n, ℂ)) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (N k : ℕ) (t : ℝ) (x : Euc n) :
    HasSum (fun m : ℤ ↦ (bumpPref N k : ℂ) * fourierCoeff (bumpFourierH (bumpScale N k)) m *
        fourierDispersiveOp ψ t (dyadicBandFn φ (k, m)) x)
      (((2 * Real.pi) ^ n : ℝ)⁻¹ • ∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ((dyadicShellWeight k ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ))) := by
  let F₀ : Euc n → ℂ := fun ξ ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)
  have hpref_nn : 0 ≤ bumpPref N k := by dsimp [bumpPref]; split_ifs <;> positivity
  have hgShell : Integrable (fun ξ : Euc n ↦ ‖(dyadicShellWeight k ξ : ℂ) * F₀ ξ‖) volume :=
    (integrable_schwartz_fourier_scaled φ).norm.mono'
      (((Complex.continuous_ofReal.comp (continuous_dyadicShellWeight k)).mul ((𝓕 φ).continuous.comp
        (continuous_const_smul (2 * Real.pi)⁻¹))).norm.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (dyadicShellWeight_nonneg k ξ)]
        exact mul_le_of_le_one_left (norm_nonneg _) (dyadicShellWeight_le_one k ξ))
  have hsum_int : HasSum (fun m : ℤ ↦ ∫ ξ : Euc n,
        ((bumpPref N k : ℂ) * fourierCoeff (bumpFourierH (bumpScale N k)) m) *
          (Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * dyadicBandFn φ (k, m) ξ))
      (∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ((dyadicShellWeight k ξ : ℂ) * F₀ ξ)) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (bound := fun m ξ ↦ Real.exp 4 * coeffBd m * ‖(dyadicShellWeight k ξ : ℂ) * F₀ ξ‖)
      (fun m ↦ (measurable_const.mul ((measurable_oscPhase hψ t x).mul
        (continuous_dyadicBandFn φ (k, m)).measurable)).aestronglyMeasurable)
      (fun m ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref_nn,
          norm_mul, norm_exp_I_real, one_mul, norm_dyadicBandFn φ (k, m) ξ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (bumpPref_le_exp4 N k)
          (fourierCoeff_bump_le N k m) (norm_nonneg _) (by positivity)) (norm_nonneg _))
      (ae_of_all _ fun ξ ↦ (summable_coeffBd.mul_left (Real.exp 4)).mul_right _)
      ((hgShell.const_mul (Real.exp 4 * mFour)).congr
        (ae_of_all _ fun ξ ↦ by dsimp only [mFour]; rw [tsum_mul_right, tsum_mul_left]))
      (ae_of_all _ fun ξ ↦ shell_fourier_pointwise_hasSum φ N k t x ξ)
  refine (HasSum.const_smul (((2 * Real.pi) ^ n : ℝ)⁻¹) hsum_int).congr fun s ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only; rw [fourierDispersiveOp_apply, Complex.real_smul, Complex.real_smul,
    integral_const_mul]; ring

private lemma dyadic_shell_split_hasSum {n : ℕ} (s : ℝ) (φ : 𝓢(Euc n, ℂ)) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (N : ℕ) (t : ℝ) (x : Euc n) :
    HasSum (fun k : ℕ ↦ ((2 * Real.pi) ^ n : ℝ)⁻¹ •
        ∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
          ((dyadicShellWeight k ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)))
      (smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x) := by
  let F₀ : Euc n → ℂ := fun ξ ↦ (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ)
  rw [smoothRadialDispersiveOp_apply, show (∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
      Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
      (schwartzFreqRep (n := n) s φ) ξ) = ∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) * F₀ ξ from
    integral_congr_ae (by
      filter_upwards [schwartzFreqRep_ae_fourier (n := n) s φ] with ξ h; rw [h])]
  refine HasSum.const_smul (((2 * Real.pi) ^ n : ℝ)⁻¹)
    (MeasureTheory.hasSum_integral_of_dominated_convergence
      (bound := fun k ξ ↦ dyadicShellWeight k ξ * ‖F₀ ξ‖)
      (fun k ↦ (((Complex.continuous_ofReal.measurable.comp
        (measurable_gaussianCutoff (N + 1))).mul
        (measurable_oscPhase hψ t x)).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp (continuous_dyadicShellWeight k)).mul
          ((𝓕 φ).continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹))).aestronglyMeasurable))
      (fun k ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_real, mul_one,
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (dyadicShellWeight_nonneg k ξ)]
        exact mul_le_of_le_one_left (mul_nonneg (dyadicShellWeight_nonneg k ξ) (norm_nonneg _)) (by
          rw [dispersiveGaussianCutoff_apply, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact neg_nonpos.mpr (by positivity)))
      (ae_of_all _ fun ξ ↦ ((hasSum_dyadicShellWeight ξ).mul_right ‖F₀ ξ‖).summable)
      ((integrable_schwartz_fourier_scaled φ).norm.congr (ae_of_all _ fun ξ ↦ by
        dsimp [F₀]; rw [((hasSum_dyadicShellWeight ξ).mul_right _).tsum_eq, one_mul]))
      (ae_of_all _ fun ξ ↦ by
        have hc : HasSum (fun k : ℕ ↦ (dyadicShellWeight k ξ : ℂ)) (1 : ℂ) := by
          simpa [Function.comp_def] using (hasSum_dyadicShellWeight ξ).map
            (AddMonoidHom.mk' (fun r : ℝ ↦ (r : ℂ)) fun _ _ ↦ by push_cast; rfl)
            Complex.continuous_ofReal
        have hs2 := HasSum.mul_left ((dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)))
          (HasSum.mul_right (F₀ ξ) hc)
        rw [one_mul] at hs2
        refine hs2.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [F₀]))

private noncomputable def dyK₀ (ε₀ : ℝ) : ℝ := ∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * ε₀)

private lemma dyK₀_pos {ε₀ : ℝ} (hε : 0 < ε₀) : 0 < dyK₀ ε₀ :=
  lt_of_lt_of_le (by norm_num) ((summable_two_pow_neg hε).le_tsum 0 fun _ _ ↦
    Real.rpow_nonneg (by norm_num) _)

private noncomputable def dyW (ε₀ : ℝ) (km : ℕ × ℤ) : ℝ :=
  (2 : ℝ) ^ (-(km.1 : ℝ) * ε₀) * coeffBd km.2 / (dyK₀ ε₀ * mFour)

private lemma dyW_nonneg (ε₀ : ℝ) (km : ℕ × ℤ) : 0 ≤ dyW ε₀ km := by
  dsimp [dyW, dyK₀]; exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (coeffBd_nonneg km.2)) (mul_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by norm_num) _)
    mFour_pos.le)

private lemma dyW_hasSum {ε₀ : ℝ} (hε : 0 < ε₀) : HasSum (dyW ε₀) 1 := by
  have h := ((hasSum_prod_nonneg (fun _ ↦ Real.rpow_nonneg (by norm_num) _) coeffBd_nonneg
    (summable_two_pow_neg hε) summable_coeffBd).2).div_const (dyK₀ ε₀ * mFour)
  change HasSum (dyW ε₀) ((dyK₀ ε₀ * mFour) / (dyK₀ ε₀ * mFour)) at h
  rwa [div_self (mul_pos (dyK₀_pos hε) mFour_pos).ne'] at h

private noncomputable def dyCw (n : ℕ) (s : ℝ) : ℝ :=
  max 1 ((5 : ℝ) ^ (-s)) * max 1 ((4 : ℝ) ^ s) * (2 * Real.pi) ^ n

private lemma dyCw_pos (n : ℕ) (s : ℝ) : 0 < dyCw n s := by dsimp [dyCw]; positivity

private noncomputable def dySk (p ε₀ : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * ((p + 1) * ε₀))

private lemma dySk_def (p ε₀ : ℝ) :
    dySk p ε₀ = ∑' k : ℕ, (2 : ℝ) ^ (-(k : ℝ) * ((p + 1) * ε₀)) := rfl

private lemma dyadic_pointwise_maximal_bound {n : ℕ} (s δ₀ : ℝ) (φ : 𝓢(Euc n, ℂ)) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (M_km : ℕ × ℤ → Euc n → ℝ≥0∞)
    (hM_ge : ∀ km x t, t ∈ Set.Ioo (-δ₀) δ₀ →
      ‖fourierDispersiveOp ψ t (dyadicBandFn φ km) x‖ₑ ≤ M_km km x) (x : Euc n) :
    (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
      ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x‖ₑ) ≤
    ENNReal.ofReal (Real.exp 4 * dyK₀ ε₀ * mFour) * ∑' km : ℕ × ℤ, ENNReal.ofReal (dyW ε₀ km) *
      (ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) * M_km km x) := by
  refine iSup_le fun N ↦ iSup₂_le fun t ht ↦ ?_
  have hshell_k : ∀ k : ℕ, ‖((2 * Real.pi) ^ n : ℝ)⁻¹ •
      ∫ ξ : Euc n, (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
        Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + t * ψ ‖ξ‖ : ℝ) : ℂ)) *
        ((dyadicShellWeight k ξ : ℂ) * (𝓕 φ : 𝓢(Euc n, ℂ)) ((2 * Real.pi)⁻¹ • ξ))‖ₑ ≤
      ∑' m : ℤ, ENNReal.ofReal (Real.exp 4 * coeffBd m) * M_km (k, m) x := fun k ↦ by
    have hpref_nn : 0 ≤ bumpPref N k := by dsimp [bumpPref]; split_ifs <;> positivity
    refine (eNorm_le_tsum_of_hasSum (shell_fourier_expansion_hasSum φ hψ N k t x)).trans
      (tsum_le_tsum fun m ↦ ?_)
    rw [eNorm_mul, eNorm_mul, show ‖(bumpPref N k : ℂ)‖ₑ = ENNReal.ofReal (bumpPref N k) by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hpref_nn]]
    calc ENNReal.ofReal (bumpPref N k) * ‖fourierCoeff (bumpFourierH (bumpScale N k)) m‖ₑ *
          ‖fourierDispersiveOp ψ t (dyadicBandFn φ (k, m)) x‖ₑ
        ≤ ENNReal.ofReal (Real.exp 4) * ENNReal.ofReal (coeffBd m) * M_km (k, m) x := by
          gcongr
          · exact bumpPref_le_exp4 N k
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (fourierCoeff_bump_le N k m)
          · exact hM_ge (k, m) x t ht
      _ = ENNReal.ofReal (Real.exp 4 * coeffBd m) * M_km (k, m) x := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc _ ≤ ∑' k : ℕ, _ := eNorm_le_tsum_of_hasSum (dyadic_shell_split_hasSum s φ hψ N t x)
    _ ≤ ∑' k : ℕ, ∑' m : ℤ, ENNReal.ofReal (Real.exp 4 * coeffBd m) * M_km (k, m) x :=
        tsum_le_tsum hshell_k
    _ = ∑' km : ℕ × ℤ, ENNReal.ofReal (Real.exp 4 * coeffBd km.2) * M_km km x :=
        (tsum_prod (f := fun k m ↦ ENNReal.ofReal (Real.exp 4 * coeffBd m) * M_km (k, m) x)).symm
    _ = ENNReal.ofReal (Real.exp 4 * dyK₀ ε₀ * mFour) * ∑' km : ℕ × ℤ,
          ENNReal.ofReal (dyW ε₀ km) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) * M_km km x) := by
        rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun km ↦ ?_
        rw [← mul_assoc, ← mul_assoc]; congr 1
        rw [mul_assoc (ENNReal.ofReal (Real.exp 4 * dyK₀ ε₀ * mFour)),
          ← ENNReal.ofReal_mul (dyW_nonneg ε₀ km),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (dyK₀_pos hε₀).le)
            mFour_pos.le)]
        congr 1; dsimp [dyW]
        have h2 : (2 : ℝ) ^ (-(km.1 : ℝ) * ε₀) * (2 : ℝ) ^ ((km.1 : ℝ) * ε₀) = 1 := by
          rw [← Real.rpow_add (by norm_num), neg_mul, neg_add_cancel, Real.rpow_zero]
        have hKM : dyK₀ ε₀ * mFour ≠ 0 := (mul_pos (dyK₀_pos hε₀) mFour_pos).ne'
        calc Real.exp 4 * coeffBd km.2
            = Real.exp 4 * coeffBd km.2 * ((dyK₀ ε₀ * mFour) / (dyK₀ ε₀ * mFour)) *
                ((2 : ℝ) ^ (-(km.1 : ℝ) * ε₀) * (2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) := by
              rw [div_self hKM, h2, mul_one, mul_one]
          _ = _ := by ring

end ShellFourier

private lemma dyadic_band_km_l2_step {n : ℕ} (s p σ : ℝ) (φ : 𝓢(Euc n, ℂ)) {C_μ : ℝ≥0∞}
    (hσ : σ < s) (hp : 0 ≤ p) (km : ℕ × ℤ) :
    let ε₀ := (s - σ) / 2
    ENNReal.ofReal (dyW ε₀ km) * (ENNReal.ofReal ((2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀)) *
      (C_μ * ENNReal.ofReal (((2 : ℝ) ^ km.1) ^ (p * σ) *
        (∫ ξ, ‖dyadicBandFn φ km ξ‖ ^ 2) ^ (p / 2)))) ≤
    C_μ * ENNReal.ofReal (dyCw n s ^ (p / 2) *
      ((2 : ℝ) ^ (-(km.1 : ℝ) * ((p + 1) * ε₀)) * (coeffBd km.2 / (dyK₀ ε₀ * mFour)))) *
      ENNReal.ofReal (‖schwartzFreqRep s φ‖ ^ p) := by
  intro ε₀; have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hCw_pos := dyCw_pos n s; have hK₀_pos := dyK₀_pos hε₀
  have hl2 : ∫ ξ : Euc n, ‖dyadicBandFn φ km ξ‖ ^ 2 ≤
      dyCw n s * ((2 : ℝ) ^ km.1) ^ (-2 * s) * ‖schwartzFreqRep (n := n) s φ‖ ^ 2 := by
    simpa only [norm_dyadicBandFn φ km, dyCw] using sobolev_dyadic_shell_l2_le s φ km.1
  have hrp := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hl2
    (by positivity : 0 ≤ p / 2)
  rw [Real.mul_rpow (mul_nonneg hCw_pos.le (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _),
    Real.mul_rpow hCw_pos.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast (2 : ℝ) km.1, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ‖schwartzFreqRep (n := n) s φ‖ 2, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring, ← Real.rpow_mul (by norm_num),
    ← mul_assoc ((km.1 : ℝ)) (-2 * s)] at hrp
  have hexp : (2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀) * (2 : ℝ) ^ ((km.1 : ℝ) * (p * σ)) *
      (2 : ℝ) ^ ((km.1 : ℝ) * (-2 * s) * (p / 2)) = (2 : ℝ) ^ (-(km.1 : ℝ) * (p * ε₀)) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; dsimp [ε₀]; ring
  have h1 : ((2 : ℝ) ^ km.1) ^ (p * σ) * (∫ ξ, ‖dyadicBandFn φ km ξ‖ ^ 2) ^ (p / 2) ≤
      (2 : ℝ) ^ ((km.1 : ℝ) * (p * σ)) * (dyCw n s ^ (p / 2) *
        (2 : ℝ) ^ ((km.1 : ℝ) * (-2 * s) * (p / 2)) * ‖schwartzFreqRep (n := n) s φ‖ ^ p) := by
    rw [← Real.rpow_natCast (2 : ℝ) km.1, ← Real.rpow_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by norm_num) _)
  calc _ ≤ ENNReal.ofReal (dyW ε₀ km) * (ENNReal.ofReal ((2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀)) *
          (C_μ * ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * (p * σ)) * (dyCw n s ^ (p / 2) *
            (2 : ℝ) ^ ((km.1 : ℝ) * (-2 * s) * (p / 2)) *
            ‖schwartzFreqRep (n := n) s φ‖ ^ p)))) := by gcongr
    _ = C_μ * ENNReal.ofReal (dyW ε₀ km * ((2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀) *
          ((2 : ℝ) ^ ((km.1 : ℝ) * (p * σ)) * (dyCw n s ^ (p / 2) *
            (2 : ℝ) ^ ((km.1 : ℝ) * (-2 * s) * (p / 2)) *
            ‖schwartzFreqRep (n := n) s φ‖ ^ p)))) := by
        rw [mul_left_comm _ C_μ, ← mul_assoc, mul_comm (ENNReal.ofReal (dyW ε₀ km)) C_μ,
          mul_assoc C_μ, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (dyW_nonneg _ _)]
    _ = C_μ * ENNReal.ofReal (dyCw n s ^ (p / 2) * ((2 : ℝ) ^ (-(km.1 : ℝ) * ((p + 1) * ε₀)) *
          (coeffBd km.2 / (dyK₀ ε₀ * mFour))) * ‖schwartzFreqRep (n := n) s φ‖ ^ p) := by
        congr 2; dsimp [dyW]
        calc _ = dyCw n s ^ (p / 2) * ((2 : ℝ) ^ (-(km.1 : ℝ) * ε₀) *
                ((2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀) * (2 : ℝ) ^ ((km.1 : ℝ) * (p * σ)) *
                  (2 : ℝ) ^ ((km.1 : ℝ) * (-2 * s) * (p / 2))) *
                (coeffBd km.2 / (dyK₀ ε₀ * mFour))) * ‖schwartzFreqRep (n := n) s φ‖ ^ p := by ring
          _ = _ := by rw [hexp, ← Real.rpow_add (by norm_num),
                show -(km.1 : ℝ) * ε₀ + -(km.1 : ℝ) * (p * ε₀) =
                  -(km.1 : ℝ) * ((p + 1) * ε₀) by ring]
    _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCw_pos.le _)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (div_nonneg (coeffBd_nonneg km.2) (mul_nonneg hK₀_pos.le mFour_pos.le)))), mul_assoc]

private lemma dyadic_sum_km_eq {n : ℕ} {s p ε₀ : ℝ} {C_μ : ℝ≥0∞}
    (hp : 0 < p) (hε₀ : 0 < ε₀) :
    ∑' km : ℕ × ℤ, C_μ * ENNReal.ofReal (dyCw n s ^ (p / 2) *
        ((2 : ℝ) ^ (-(km.1 : ℝ) * ((p + 1) * ε₀)) * (coeffBd km.2 / (dyK₀ ε₀ * mFour)))) =
      C_μ * ENNReal.ofReal (dyCw n s ^ (p / 2) * (dySk p ε₀ / dyK₀ ε₀)) := by
  have hK₀ := dyK₀_pos hε₀
  have hCw := dyCw_pos n s
  let fk : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ) * ((p + 1) * ε₀))
  let hm : ℤ → ℝ := fun m ↦ coeffBd m / (dyK₀ ε₀ * mFour)
  have hfk_nn : ∀ k, 0 ≤ fk k := fun k ↦ Real.rpow_nonneg (by norm_num) _
  have hhm_nn : ∀ m, 0 ≤ hm m := fun m ↦
    div_nonneg (coeffBd_nonneg m) (mul_nonneg hK₀.le mFour_pos.le)
  have hprod := hasSum_prod_nonneg hfk_nn hhm_nn
    (summable_two_pow_neg (mul_pos (by positivity : 0 < p + 1) hε₀))
    (summable_coeffBd.div_const (dyK₀ ε₀ * mFour))
  let g : ℕ × ℤ → ℝ := fun km ↦ dyCw n s ^ (p / 2) * (fk km.1 * hm km.2)
  have hg_nn : ∀ km, 0 ≤ g km := fun km ↦
    mul_nonneg (Real.rpow_nonneg hCw.le _) (mul_nonneg (hfk_nn km.1) (hhm_nn km.2))
  have hval : ∑' km : ℕ × ℤ, g km = dyCw n s ^ (p / 2) * (dySk p ε₀ / dyK₀ ε₀) := by
    have hsum_eq : ∑' km : ℕ × ℤ, g km =
        dyCw n s ^ (p / 2) * ∑' km : ℕ × ℤ, fk km.1 * hm km.2 := tsum_mul_left
    have hhm_tsum : ∑' m : ℤ, hm m = (dyK₀ ε₀)⁻¹ := by
      have hdiv : (∑' m : ℤ, coeffBd m / (dyK₀ ε₀ * mFour)) =
          (∑' m : ℤ, coeffBd m) / (dyK₀ ε₀ * mFour) := tsum_div_const
      rw [show (∑' m : ℤ, hm m) = ∑' m : ℤ, coeffBd m / (dyK₀ ε₀ * mFour) from rfl,
        hdiv, ← mFour_def]
      field_simp [mFour_pos.ne']
    rw [hsum_eq, hprod.2.tsum_eq, hhm_tsum, ← div_eq_mul_inv, dySk_def]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have htsum_eq : (∑' km : ℕ × ℤ, ENNReal.ofReal (g km)) = ENNReal.ofReal (∑' km : ℕ × ℤ, g km) :=
    (ENNReal.ofReal_tsum_of_nonneg hg_nn (hprod.1.mul_left (dyCw n s ^ (p / 2)))).symm
  rw [show (∑' km : ℕ × ℤ, ENNReal.ofReal (dyCw n s ^ (p / 2) *
      ((2 : ℝ) ^ (-(km.1 : ℝ) * ((p + 1) * ε₀)) * (coeffBd km.2 / (dyK₀ ε₀ * mFour))))) =
      ∑' km : ℕ × ℤ, ENNReal.ofReal (g km) from rfl, htsum_eq, hval]

private lemma schwartz_maximal_of_dyadic_calc {n : ℕ} (s p σ δ₀ : ℝ) (hp : 1 ≤ p) (hσ : σ < s)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {μ : Measure (Euc n)} {C_μ : ℝ≥0∞} (φ : 𝓢(Euc n, ℂ))
    (M_km : ℕ × ℤ → Euc n → ℝ≥0∞) (hM_meas : ∀ km, Measurable (M_km km))
    (hM_ge : ∀ km x t, t ∈ Set.Ioo (-δ₀) δ₀ →
      ‖fourierDispersiveOp ψ t (dyadicBandFn φ km) x‖ₑ ≤ M_km km x)
    (hband_km : ∀ km : ℕ × ℤ, ∫⁻ x : Euc n, (M_km km x) ^ p ∂μ ≤ C_μ * ENNReal.ofReal
      (((2 : ℝ) ^ km.1) ^ (p * σ) * (∫ ξ, ‖dyadicBandFn φ km ξ‖ ^ 2) ^ (p / 2))) :
    let ε₀ := (s - σ) / 2
    ∫⁻ x : Euc n, (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
      ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x‖ₑ) ^ p ∂μ ≤
    C_μ * ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p *
      (dyCw n s ^ (p / 2) * (dySk p ε₀ / dyK₀ ε₀))) *
      ENNReal.ofReal (‖schwartzFreqRep s φ‖ ^ p) := by
  intro ε₀; have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hK₀_pos := dyK₀_pos hε₀
  have htsum_meas : Measurable fun x : Euc n ↦ ∑' km : ℕ × ℤ, ENNReal.ofReal (dyW ε₀ km) *
      (ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) * M_km km x) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun km _ ↦
      ((hM_meas km).const_mul _).const_mul _
  calc ∫⁻ x : Euc n, (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
          ‖smoothRadialDispersiveOp ψ (N + 1) t (schwartzFreqRep s φ) x‖ₑ) ^ p ∂μ
      ≤ ∫⁻ x : Euc n, (ENNReal.ofReal (Real.exp 4 * dyK₀ ε₀ * mFour) *
          ∑' km : ℕ × ℤ, ENNReal.ofReal (dyW ε₀ km) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) * M_km km x)) ^ p ∂μ :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
          (dyadic_pointwise_maximal_bound s δ₀ φ hψ hε₀ M_km hM_ge x) hp_pos.le
    _ = ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p) *
          ∫⁻ x : Euc n, (∑' km : ℕ × ℤ, ENNReal.ofReal (dyW ε₀ km) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) * M_km km x)) ^ p ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hK₀_pos.le) mFour_pos.le) hp_pos.le]
        rw [lintegral_const_mul _ (htsum_meas.pow_const p)]
    _ ≤ ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p) *
          ∫⁻ x : Euc n, ∑' km : ℕ × ℤ, ENNReal.ofReal (dyW ε₀ km) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((km.1 : ℝ) * ε₀)) * M_km km x) ^ p ∂μ := by
        gcongr with x
        exact rpow_tsum_le_tsum_rpow_of_hasSum_one hp (dyW_nonneg ε₀) (dyW_hasSum hε₀) _
    _ = ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p) * ∑' km : ℕ × ℤ,
          ENNReal.ofReal (dyW ε₀ km) * (ENNReal.ofReal ((2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀)) *
            ∫⁻ x : Euc n, (M_km km x) ^ p ∂μ) := by
        rw [lintegral_tsum
          fun km ↦ (((hM_meas km).const_mul _).pow_const p |>.const_mul _).aemeasurable]
        congr 1; refine tsum_congr fun km ↦ ?_
        rw [lintegral_const_mul _ (((hM_meas km).const_mul _).pow_const p)]; congr 1
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul _ ((hM_meas km).pow_const p),
          ENNReal.ofReal_rpow_of_nonneg
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((km.1 : ℝ) * ε₀)) hp_pos.le,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (km.1 : ℝ) * ε₀ * p = p * (km.1 : ℝ) * ε₀ by ring]
    _ ≤ ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p) * ∑' km : ℕ × ℤ,
          ENNReal.ofReal (dyW ε₀ km) * (ENNReal.ofReal ((2 : ℝ) ^ (p * (km.1 : ℝ) * ε₀)) *
            (C_μ * ENNReal.ofReal (((2 : ℝ) ^ km.1) ^ (p * σ) *
              (∫ ξ, ‖dyadicBandFn φ km ξ‖ ^ 2) ^ (p / 2)))) := by gcongr with km; exact hband_km km
    _ ≤ ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p) *
          ∑' km : ℕ × ℤ, (C_μ * ENNReal.ofReal (dyCw n s ^ (p / 2) *
            ((2 : ℝ) ^ (-(km.1 : ℝ) * ((p + 1) * ε₀)) * (coeffBd km.2 / (dyK₀ ε₀ * mFour))))) *
            ENNReal.ofReal (‖schwartzFreqRep s φ‖ ^ p) :=
        mul_le_mul_of_nonneg_left (tsum_le_tsum fun km ↦
          dyadic_band_km_l2_step s p σ φ hσ hp_pos.le km) bot_le
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← mul_assoc, dyadic_sum_km_eq hp_pos hε₀,
          mul_left_comm (ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p)) C_μ,
          ← mul_assoc C_μ, mul_assoc C_μ, ← ENNReal.ofReal_mul (Real.rpow_nonneg
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le hK₀_pos.le) mFour_pos.le) _)]

/-- **Dyadic frequency-shell $N$-elimination on Schwartz test functions.** -/
theorem schwartz_maximal_of_dyadic_band_maximal
    {n : ℕ} {s p σ δ₀ : ℝ} (hp : 1 ≤ p) (hσ : σ < s) (_hδ₀ : 0 < δ₀)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {C_μ : ℝ≥0∞} (hC_μ : C_μ ≠ ⊤)
    (hband : ∀ (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ),
      Continuous g → HasCompactSupport g →
      Function.support g ⊆
        {ξ | (k = 0 → ‖ξ‖ ≤ 2) ∧ (0 < k → (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1))} →
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖fourierDispersiveOp ψ t g x‖ₑ) ^ p ∂μ ≤
        C_μ * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p * σ) * (∫ ξ, ‖g ξ‖ ^ 2) ^ (p / 2))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (⨆ N : ℕ, ⨆ t ∈ Set.Ioo (-δ₀) δ₀,
          ‖smoothRadialDispersiveOp ψ (N + 1) t
            (physFourierCLE n s
              (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)) x‖ₑ) ^ p ∂μ ≤
        C * ENNReal.ofReal (‖physFourierCLE n s
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ)‖ ^ p) := by
  let ε₀ : ℝ := (s - σ) / 2
  refine ⟨C_μ * ENNReal.ofReal ((Real.exp 4 * dyK₀ ε₀ * mFour) ^ p *
    (dyCw n s ^ (p / 2) * (dySk p ε₀ / dyK₀ ε₀))),
    ENNReal.mul_ne_top hC_μ ENNReal.ofReal_ne_top, fun φ ↦ ?_⟩
  let M_km : ℕ × ℤ → Euc n → ℝ≥0∞ := fun km x ↦
    ⨆ t ∈ Set.Ioo (-δ₀) δ₀, ‖fourierDispersiveOp ψ t (dyadicBandFn φ km) x‖ₑ
  have hM_meas : ∀ km, Measurable (M_km km) := fun km ↦
    have hint_km : Integrable (dyadicBandFn φ km) volume :=
      (continuous_dyadicBandFn φ km).integrable_of_hasCompactSupport
        (hasCompactSupport_dyadicBandFn φ km)
    measurable_iSup_Ioo_eNorm δ₀
      (continuous_fourierDispersiveOp_time hψ hint_km)
      (continuous_fourierDispersiveOp_space hψ hint_km)
  exact schwartz_maximal_of_dyadic_calc s p σ δ₀ hp hσ hψ φ M_km hM_meas
    (fun km x t ht ↦ le_iSup₂ (f := fun t' _ ↦
      ‖fourierDispersiveOp ψ t' (dyadicBandFn φ km) x‖ₑ) t ht)
    (fun km ↦ hband km.1 (dyadicBandFn φ km) (continuous_dyadicBandFn φ km)
      (hasCompactSupport_dyadicBandFn φ km) (support_dyadicBandFn φ km))

/-- **Main dyadic-band Frostman maximal-to-dimension transfer theorem.** -/
theorem dispersiveDivergenceDim_le_of_dyadic_band_maximal
    {n : ℕ} {s α₀ p σ δ₀ : ℝ} (hα₀ : 0 ≤ α₀) (hp : 1 ≤ p) (hσ : σ < s) (hδ₀ : 0 < δ₀)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hband : ∀ {α : ℝ}, α₀ < α →
      ∀ {B : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet B →
        ∀ {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
          {C_F : ℝ≥0∞}, MeasureTheory.IsFrostmanMeasure μ α C_F ⊤ →
          C_F ≠ ⊤ → μ Bᶜ = 0 →
          ∃ C_μ : ℝ≥0∞, C_μ ≠ ⊤ ∧
            ∀ (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ),
              Continuous g → HasCompactSupport g →
              Function.support g ⊆
                {ξ | (k = 0 → ‖ξ‖ ≤ 2) ∧
                  (0 < k → (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1))} →
              ∫⁻ x in B, (⨆ t ∈ Set.Ioo (-δ₀) δ₀,
                ‖fourierDispersiveOp ψ t g x‖ₑ) ^ p ∂μ ≤
                C_μ * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p * σ) * (∫ ξ, ‖g ξ‖ ^ 2) ^ (p / 2))) :
    dispersiveDivergenceDim ψ n s ≤ ENNReal.ofReal α₀ := by
  refine dispersiveDivergenceDim_le_of_frostman_schwartz_maximal hα₀ hp hδ₀ hψ
    fun {α} hα {B} hB {μ} _ {C_F} hμ hCF hsupp ↦ ?_
  obtain ⟨C_μ, hCμ_top, hCμ_bd⟩ := hband hα hB hμ hCF hsupp
  exact schwartz_maximal_of_dyadic_band_maximal (μ := μ.restrict B) hp hσ hδ₀ hψ hCμ_top hCμ_bd

/-- $L^2(\mu)$ specialization (`p = 2`) of `dispersiveDivergenceDim_le_of_dyadic_band_maximal`. -/
theorem dispersiveDivergenceDim_le_of_dyadic_band_l2_maximal
    {n : ℕ} {s α₀ σ δ₀ : ℝ} (hα₀ : 0 ≤ α₀) (hσ : σ < s) (hδ₀ : 0 < δ₀)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hband : ∀ {α : ℝ}, α₀ < α →
      ∀ {B : Set (EuclideanSpace ℝ (Fin n))}, MeasurableSet B →
        ∀ {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
          {C_F : ℝ≥0∞}, MeasureTheory.IsFrostmanMeasure μ α C_F ⊤ →
          C_F ≠ ⊤ → μ Bᶜ = 0 →
          ∃ C_μ : ℝ≥0∞, C_μ ≠ ⊤ ∧
            ∀ (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ),
              Continuous g → HasCompactSupport g →
              Function.support g ⊆
                {ξ | (k = 0 → ‖ξ‖ ≤ 2) ∧
                  (0 < k → (2 : ℝ) ^ (k - 1) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 1))} →
              ∫⁻ x in B, (⨆ t ∈ Set.Ioo (-δ₀) δ₀,
                ‖fourierDispersiveOp ψ t g x‖ₑ) ^ (2 : ℝ) ∂μ ≤
                C_μ * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (2 * σ) * ∫ ξ, ‖g ξ‖ ^ 2)) :
    dispersiveDivergenceDim ψ n s ≤ ENNReal.ofReal α₀ := by
  refine dispersiveDivergenceDim_le_of_dyadic_band_maximal hα₀ (by norm_num : (1 : ℝ) ≤ 2) hσ hδ₀ hψ
    fun {α} hα {B} hB {μ} _ {C_F} hμ hCF hsupp ↦ ?_
  obtain ⟨C_μ, hCμ_top, hCμ_bd⟩ := hband hα hB hμ hCF hsupp
  refine ⟨C_μ, hCμ_top, fun k g hg_c hg_supp hsupp_k ↦ ?_⟩
  simpa using hCμ_bd k g hg_c hg_supp hsupp_k

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
