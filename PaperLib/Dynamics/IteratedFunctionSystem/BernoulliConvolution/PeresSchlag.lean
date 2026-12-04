module

public import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.Basic

import PaperLib.Dynamics.IteratedFunctionSystem.BernoulliConvolution.SobolevDecay
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Peres–Schlag Fractional Sobolev Regularity and Sharpness for Bernoulli Convolutions

This module develops the homogeneous fractional $L^2$-Sobolev Fourier energy theory of unbiased
infinite Bernoulli convolutions $\mu_r$, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Homogeneous fractional $L^2$-Sobolev integrand**:
   `PaperLib.Dynamics.sobolevEnergyIntegrand` representing
   $|\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$,
   nonnegativity, joint Borel measurability on $\mathbb{R} \times \mathbb{R}$, monotonicity in the
   Sobolev exponent $\gamma \ge 0$, and $L^2(\mathbb{R})$ Fourier integrability (`MemLp · 2`).
2. **Peres–Schlag fractional Sobolev energy theorem**:
   `PaperLib.Dynamics.peres_schlag_bernoulliConvolution_sobolev_energy`, stating that on every
   compact
   subinterval $[a, b] \subset (1/2, 1)$ there exists $\gamma \in (0, 1/2)$ for which
   $(r, \xi) \mapsto |\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ is integrable with respect to
   $\mathrm{Leb}|_{[a, b]} \otimes \mathrm{Leb}$ (Peres and Schlag, *Duke Math. J.* **102**(2)
   (2000), 193–251, Theorem 5.1, Corollary 5.2, and Lemma 5.5), proved via the three-window
   transversality and Littlewood–Paley decay theorem on $(1/2, 0.712]$
   (`PaperLib.Dynamics.exists_integrable_sobolevWeight_Icc_le`), modulo-$n$ convolution
   factorization, and
   $u = r^n$ Jacobian rescaling across overlapping intervals $[a_0^{1/n}, b_0^{1/n}]$.
3. **Supercritical regularity consequences**:
   transversality-window integrability on $[1/2 + \varepsilon, 2^{-1/2}]$
   (`PaperLib.Dynamics.peres_schlag_sobolev_energy_inv_sqrt_two`), compact-interval
   almost-everywhere
   fractional Sobolev finiteness (`PaperLib.Dynamics.ae_integrable_sobolevEnergy_of_Icc`), and
   Solomyak's
   Lebesgue-almost-everywhere $L^2$ Fourier integrability on $(1/2, 1)$
   (`PaperLib.Dynamics.ae_integrable_charFun_sq_bernoulliConvolution`,
   `PaperLib.Dynamics.ae_memLp_charFun_bernoulliConvolution_two`).
4. **Base-case finiteness and hypothesis sharpness across $0 < r \le 1/2$**:
   - Exact critical threshold at $r = 1/2$: fractional Sobolev energy is integrable for
     $0 \le \gamma < 1/2$ (`PaperLib.Dynamics.integrable_sobolevEnergy_bernoulliConvolution_half`)
     and
     diverges for $\gamma \ge 1/2$
     (`PaperLib.Dynamics.not_integrable_sobolevEnergy_bernoulliConvolution_half_of_half_le`,
     `PaperLib.Dynamics.integrable_sobolevEnergy_bernoulliConvolution_half_iff`).
   - Gaussian heat-kernel Fourier identity (`PaperLib.Dynamics.gaussian_heat_energy_probMeasure`)
     and
     subcritical divergence for all $0 < r < 1/2$ and $\gamma \ge 0$, both pointwise in $r$ and on
     every nondegenerate compact interval $[a, b] \subseteq (0, 1/2]$
     (`PaperLib.Dynamics.not_integrable_charFun_sq_bernoulliConvolution_of_lt_half`,
     `PaperLib.Dynamics.not_integrable_sobolevEnergy_bernoulliConvolution_of_lt_half`,
     `PaperLib.Dynamics.not_integrable_prod_sobolevEnergy_of_lt_half`).

## Main declarations

- `PaperLib.Dynamics.sobolevEnergyIntegrand`, `PaperLib.Dynamics.sobolevEnergyIntegrand_def`,
  `PaperLib.Dynamics.sobolevEnergyIntegrand_apply`,
  `PaperLib.Dynamics.sobolevEnergyIntegrand_nonneg`,
  `PaperLib.Dynamics.measurable_uncurry_sobolevEnergyIntegrand`,
  `PaperLib.Dynamics.measurable_sobolevEnergyIntegrand`,
  `PaperLib.Dynamics.integrable_sobolevEnergy_of_nonneg_of_le`,
  `PaperLib.Dynamics.integrable_charFun_sq_of_integrable_sobolevEnergy`.
- `PaperLib.Dynamics.peres_schlag_bernoulliConvolution_sobolev_energy`,
  `PaperLib.Dynamics.peres_schlag_sobolev_energy_inv_sqrt_two`,
  `PaperLib.Dynamics.ae_integrable_sobolevEnergy_of_Icc`,
  `PaperLib.Dynamics.ae_integrable_charFun_sq_bernoulliConvolution`,
  `PaperLib.Dynamics.ae_memLp_charFun_bernoulliConvolution_two`.
- `PaperLib.Dynamics.integrable_sobolevEnergy_bernoulliConvolution_half`,
  `PaperLib.Dynamics.not_integrable_sobolevEnergy_bernoulliConvolution_half_of_half_le`,
  `PaperLib.Dynamics.integrable_sobolevEnergy_bernoulliConvolution_half_iff`,
  `PaperLib.Dynamics.gaussian_heat_energy_probMeasure`,
  `PaperLib.Dynamics.not_integrable_charFun_sq_bernoulliConvolution_of_lt_half`,
  `PaperLib.Dynamics.not_integrable_sobolevEnergy_bernoulliConvolution_of_lt_half`,
  `PaperLib.Dynamics.not_integrable_prod_sobolevEnergy_of_lt_half`.
-/

public section

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Homogeneous Fractional Sobolev Energy Integrand -/

/-- The homogeneous fractional $L^2$-Sobolev Fourier energy integrand
$|\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ of `PaperLib.Dynamics.bernoulliConvolution r` at exponent
$\gamma \in \mathbb{R}$ and frequency $\xi \in \mathbb{R}$. -/
noncomputable def sobolevEnergyIntegrand (γ r ξ : ℝ) : ℝ :=
  ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 * |ξ| ^ (2 * γ)

/-- Definitional unfolding of `PaperLib.Dynamics.sobolevEnergyIntegrand`. -/
lemma sobolevEnergyIntegrand_def (γ r ξ : ℝ) :
    sobolevEnergyIntegrand γ r ξ =
      ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 * |ξ| ^ (2 * γ) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.sobolevEnergyIntegrand`. -/
@[simp, grind =]
lemma sobolevEnergyIntegrand_apply (γ r ξ : ℝ) :
    sobolevEnergyIntegrand γ r ξ =
      ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 * |ξ| ^ (2 * γ) := by rfl

/-- `PaperLib.Dynamics.sobolevEnergyIntegrand` is pointwise nonnegative for all $\gamma, r, \xi \in
\mathbb{R}$. -/
lemma sobolevEnergyIntegrand_nonneg (γ r ξ : ℝ) :
    0 ≤ sobolevEnergyIntegrand γ r ξ := by
  rw [sobolevEnergyIntegrand_apply]
  positivity

/-- At exponent $\gamma = 0$, `PaperLib.Dynamics.sobolevEnergyIntegrand` reduces to the squared
modulus
$|\widehat{\mu}_r(\xi)|^2$ of the characteristic function. -/
lemma sobolevEnergyIntegrand_zero_left (r ξ : ℝ) :
    sobolevEnergyIntegrand 0 r ξ = ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 := by
  simp [sobolevEnergyIntegrand_apply]

/-- Uniform bound $|\widehat{\mu}_r(\xi)|^2 \le 1$ for all $r, \xi \in \mathbb{R}$. -/
lemma norm_charFun_bernoulliConvolution_sq_le_one (r ξ : ℝ) :
    ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤ 1 := by
  have h1 : ‖charFun (bernoulliConvolution r) ξ‖ ≤ 1 := norm_charFun_le_one ξ
  nlinarith [norm_nonneg (charFun (bernoulliConvolution r) ξ)]

/-- Joint Borel measurability of `(r, ξ) ↦ sobolevEnergyIntegrand γ r ξ` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_uncurry_sobolevEnergyIntegrand (γ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2) := by
  have hchar : Measurable (fun p : ℝ × ℝ ↦ ‖charFun (bernoulliConvolution p.1) p.2‖ ^ 2) :=
    (measurable_uncurry_charFun_bernoulliConvolution.norm).pow_const (2 : ℕ)
  have hpow : Measurable (fun p : ℝ × ℝ ↦ |p.2| ^ (2 * γ)) :=
    (measurable_norm.comp measurable_snd).pow_const (2 * γ)
  exact hchar.mul hpow

/-- Borel measurability of `ξ ↦ sobolevEnergyIntegrand γ r ξ` for fixed $\gamma, r \in
\mathbb{R}$. -/
theorem measurable_sobolevEnergyIntegrand (γ r : ℝ) :
    Measurable (sobolevEnergyIntegrand γ r) :=
  (measurable_uncurry_sobolevEnergyIntegrand γ).comp (measurable_const.prodMk measurable_id)

/-- On $[-1, 1]$, `sobolevEnergyIntegrand γ r ξ ≤ 1` whenever $\gamma \ge 0$. -/
lemma sobolevEnergyIntegrand_le_one_of_abs_le_one {γ : ℝ} (hγ : 0 ≤ γ) (r : ℝ)
    {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    sobolevEnergyIntegrand γ r ξ ≤ 1 := by
  rw [sobolevEnergyIntegrand_apply]
  have hpow : |ξ| ^ (2 * γ) ≤ 1 := Real.rpow_le_one (abs_nonneg ξ) hξ (by positivity)
  have hsq : ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤ 1 :=
    norm_charFun_bernoulliConvolution_sq_le_one r ξ
  nlinarith [Real.rpow_nonneg (abs_nonneg ξ) (2 * γ),
    sq_nonneg ‖charFun (bernoulliConvolution r) ξ‖]

/-- For $|\xi| \ge 1$, `sobolevEnergyIntegrand` is monotone in the Sobolev exponent $\gamma$. -/
lemma sobolevEnergyIntegrand_mono_of_one_le_abs {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (r : ℝ)
    {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    sobolevEnergyIntegrand γ₁ r ξ ≤ sobolevEnergyIntegrand γ₂ r ξ := by
  rw [sobolevEnergyIntegrand_apply, sobolevEnergyIntegrand_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hξ (by linarith)) (sq_nonneg _)

/-- Monotonicity of fractional Sobolev integrability: if $0 \le \gamma_1 \le \gamma_2$ and
`sobolevEnergyIntegrand γ₂ r` is integrable on $\mathbb{R}$, then `sobolevEnergyIntegrand γ₁ r`
is also integrable on $\mathbb{R}$. -/
theorem integrable_sobolevEnergy_of_nonneg_of_le {r γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hint : Integrable (sobolevEnergyIntegrand γ₂ r) volume) :
    Integrable (sobolevEnergyIntegrand γ₁ r) volume := by
  have hind_int : Integrable ((Set.Icc (-1 : ℝ) 1).indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine (hind_int.add hint).mono' (measurable_sobolevEnergyIntegrand γ₁ r).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sobolevEnergyIntegrand_nonneg γ₁ r ξ)]
  by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
  · rw [Pi.add_apply, Set.indicator_of_mem hξ]
    linarith [sobolevEnergyIntegrand_le_one_of_abs_le_one hγ₁ r (abs_le.mpr hξ),
      sobolevEnergyIntegrand_nonneg γ₂ r ξ]
  · rw [Pi.add_apply, Set.indicator_of_notMem hξ, zero_add]
    have h1 : 1 ≤ |ξ| := by
      rcases not_and_or.mp (Set.mem_Icc.not.mp hξ) with hlt | hgt
      · exact (le_of_lt (by linarith)).trans ((le_abs_self (-ξ)).trans_eq (abs_neg ξ))
      · exact (le_of_lt (not_le.mp hgt)).trans (le_abs_self ξ)
    exact sobolevEnergyIntegrand_mono_of_one_le_abs hγ r h1

/-- If `sobolevEnergyIntegrand γ r` is integrable on $\mathbb{R}$ for some $\gamma \ge 0$, then
$\xi \mapsto |\widehat{\mu}_r(\xi)|^2$ is integrable on $\mathbb{R}$. -/
theorem integrable_charFun_sq_of_integrable_sobolevEnergy {r γ : ℝ} (hγ : 0 ≤ γ)
    (hint : Integrable (sobolevEnergyIntegrand γ r) volume) :
    Integrable (fun ξ : ℝ ↦ ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) volume :=
  (integrable_sobolevEnergy_of_nonneg_of_le le_rfl hγ hint).congr
    (Eventually.of_forall fun ξ ↦ sobolevEnergyIntegrand_zero_left r ξ)

/-- Square-integrability (`MemLp · 2`) of `charFun (bernoulliConvolution r)` from integrability of
`ξ ↦ ‖charFun (bernoulliConvolution r) ξ‖ ^ 2`. -/
lemma memLp_charFun_two_of_integrable_charFun_sq {r : ℝ}
    (hint : Integrable (fun ξ : ℝ ↦ ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) volume) :
    MemLp (charFun (bernoulliConvolution r)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm measurable_charFun.aestronglyMeasurable).mpr hint

/-! ### Section 2: Peres–Schlag Fractional Sobolev Energy Theorem -/

private lemma image_pow_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    (fun r : ℝ ↦ r ^ n) '' Set.Icc a b = Set.Icc (a ^ n) (b ^ n) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨r, ⟨hra, hrb⟩, rfl⟩
    exact ⟨pow_le_pow_left₀ ha hra n, pow_le_pow_left₀ (ha.trans hra) hrb n⟩
  · rintro ⟨hya, hyb⟩
    have hy0 : 0 ≤ y := (pow_nonneg ha n).trans hya
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨y ^ (1 / (n : ℝ)), ⟨?_, ?_⟩, ?_⟩
    · calc a = (a ^ n) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hn_ne, Real.rpow_one]
        _ ≤ y ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (pow_nonneg ha n) hya (by positivity)
    · calc y ^ (1 / (n : ℝ)) ≤ (b ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow hy0 hyb (by positivity)
        _ = b := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (ha.trans hab), mul_one_div_cancel hn_ne,
              Real.rpow_one]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hy0, one_div_mul_cancel hn_ne, Real.rpow_one]

private lemma integrable_prod_sobolevEnergy_pow_of_Icc {a b γ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n)
    (hint : Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
      ((volume.restrict (Set.Icc (a ^ n) (b ^ n))).prod volume)) :
    Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ (p.1 ^ n) p.2)
      ((volume.restrict (Set.Icc a b)).prod volume) := by
  let S : Set ℝ := Set.Icc a b
  let f : ℝ → ℝ := fun r ↦ r ^ n
  let f' : ℝ → ℝ := fun r ↦ (n : ℝ) * r ^ (n - 1)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hf_img : f '' S = Set.Icc (a ^ n) (b ^ n) := image_pow_Icc ha.le hab hn
  have hf_deriv : ∀ r ∈ S, HasDerivWithinAt f (f' r) S r :=
    fun r _ ↦ (hasDerivAt_pow n r).hasDerivWithinAt
  have hf_inj : Set.InjOn f S := fun r₁ hr₁ r₂ hr₂ heq ↦
    (pow_left_inj₀ (ha.le.trans hr₁.1) (ha.le.trans hr₂.1) hn.ne').mp heq
  have hc_pos : 0 < (n : ℝ) * a ^ (n - 1) := mul_pos (Nat.cast_pos.mpr hn) (pow_pos ha _)
  have hf'_ge : ∀ r ∈ S, (n : ℝ) * a ^ (n - 1) ≤ |f' r| := fun r hr ↦ by
    dsimp [f']
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (ha.le.trans hr.1) _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.1 (n - 1)) (Nat.cast_nonneg n)
  have hmeas_comp : Measurable (fun p : ℝ × ℝ ↦
      sobolevEnergyIntegrand γ (p.1 ^ n) p.2) :=
    (measurable_uncurry_sobolevEnergyIntegrand γ).comp
      ((measurable_fst.pow_const n).prodMk measurable_snd)
  rw [integrable_prod_iff hmeas_comp.aestronglyMeasurable]
  constructor
  · rw [ae_iff]
    let E : Set ℝ := {u | ¬ Integrable (sobolevEnergyIntegrand γ u) volume}
    have hE_vol : volume.restrict (f '' S) E = 0 := by
      rw [hf_img, ← ae_iff]; exact hint.prod_right_ae
    obtain ⟨N, hEN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hE_vol
    have hlin : ∫⁻ u in f '' S, N.indicator 1 u = 0 := by
      rw [lintegral_indicator_one hN_meas, hN_zero]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hS_meas hf_deriv hf_inj] at hlin
    have hpre_meas : MeasurableSet (f ⁻¹' N) := hN_meas.preimage (continuous_pow n).measurable
    have hle_lin : ENNReal.ofReal ((n : ℝ) * a ^ (n - 1)) * (volume.restrict S) (f ⁻¹' N) ≤
        ∫⁻ r in S, ENNReal.ofReal |f' r| * N.indicator 1 (f r) := by
      calc ENNReal.ofReal ((n : ℝ) * a ^ (n - 1)) * (volume.restrict S) (f ⁻¹' N)
          = ∫⁻ r in S, (f ⁻¹' N).indicator
              (fun _ ↦ ENNReal.ofReal ((n : ℝ) * a ^ (n - 1))) r := by
            rw [lintegral_indicator hpre_meas, setLIntegral_const]
        _ ≤ ∫⁻ r in S, ENNReal.ofReal |f' r| * N.indicator 1 (f r) := by
            refine setLIntegral_mono' hS_meas fun r hr ↦ ?_
            by_cases hrN : f r ∈ N
            · have hmem : r ∈ f ⁻¹' N := hrN
              rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hrN, Pi.one_apply, mul_one]
              exact ENNReal.ofReal_le_ofReal (hf'_ge r hr)
            · have hnot : r ∉ f ⁻¹' N := hrN
              rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hrN, mul_zero]
    rw [hlin, nonpos_iff_eq_zero, mul_eq_zero] at hle_lin
    have hpreN_zero : (volume.restrict S) (f ⁻¹' N) = 0 :=
      hle_lin.resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'
    exact measure_mono_null (fun r hr ↦ @hEN (f r) hr) hpreN_zero
  · let G : ℝ → ℝ := fun u ↦ ∫ ξ : ℝ, ‖sobolevEnergyIntegrand γ u ξ‖
    have hG_int : IntegrableOn G (f '' S) volume := by
      rw [hf_img]; exact hint.integral_norm_prod_left
    have hG_pull : IntegrableOn (fun r : ℝ ↦ |f' r| * G (f r)) S volume := by
      simpa only [smul_eq_mul] using
        (integrableOn_image_iff_integrableOn_abs_deriv_smul hS_meas hf_deriv hf_inj G).mp hG_int
    refine (hG_pull.const_mul (((n : ℝ) * a ^ (n - 1))⁻¹)).mono'
      hmeas_comp.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with r hr
    have hG_nn : 0 ≤ G (f r) := integral_nonneg fun _ ↦ norm_nonneg _
    change ‖G (f r)‖ ≤ ((n : ℝ) * a ^ (n - 1))⁻¹ * (|f' r| * G (f r))
    rw [Real.norm_of_nonneg hG_nn]
    calc G (f r) = (((n : ℝ) * a ^ (n - 1))⁻¹ * ((n : ℝ) * a ^ (n - 1))) * G (f r) := by
          rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ (((n : ℝ) * a ^ (n - 1))⁻¹ * |f' r|) * G (f r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hf'_ge r hr) (inv_nonneg.mpr hc_pos.le)) hG_nn
      _ = ((n : ℝ) * a ^ (n - 1))⁻¹ * (|f' r| * G (f r)) := by ring

private lemma integrable_sobolevEnergy_Icc_rpow_inv_nat {a₀ b₀ γ : ℝ} (ha₀_pos : 0 < a₀)
    (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hint : Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
      ((volume.restrict (Set.Icc a₀ b₀)).prod volume)) :
    Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
      ((volume.restrict (Set.Icc (a₀ ^ (1 / (n : ℝ))) (b₀ ^ (1 / (n : ℝ))))).prod volume) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one hn
  have hb₀_pos : 0 < b₀ := ha₀_pos.trans_le hab₀
  set a₁ : ℝ := a₀ ^ (1 / (n : ℝ))
  set b₁ : ℝ := b₀ ^ (1 / (n : ℝ))
  have ha₁_pos : 0 < a₁ := Real.rpow_pos_of_pos ha₀_pos _
  have hab₁ : a₁ ≤ b₁ := Real.rpow_le_rpow ha₀_pos.le hab₀ (by positivity)
  have hb₁_lt : b₁ < 1 := Real.rpow_lt_one hb₀_pos.le hb₀ (by positivity)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have ha₁_pow : a₁ ^ n = a₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha₀_pos.le, one_div_mul_cancel hn_ne, Real.rpow_one]
  have hb₁_pow : b₁ ^ n = b₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb₀_pos.le, one_div_mul_cancel hn_ne, Real.rpow_one]
  have hpull : Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ (p.1 ^ n) p.2)
      ((volume.restrict (Set.Icc a₁ b₁)).prod volume) := by
    refine integrable_prod_sobolevEnergy_pow_of_Icc ha₁_pos hab₁ hn_pos ?_
    rwa [ha₁_pow, hb₁_pow]
  refine hpull.mono' (measurable_uncurry_sobolevEnergyIntegrand γ).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
    with ⟨r, ξ⟩ hr
  dsimp only at hr ⊢
  rw [Real.norm_of_nonneg (sobolevEnergyIntegrand_nonneg γ r ξ),
    sobolevEnergyIntegrand_apply, sobolevEnergyIntegrand_apply]
  have hnorm_le : ‖charFun (bernoulliConvolution r) ξ‖ ≤
      ‖charFun (bernoulliConvolution (r ^ n)) ξ‖ := by
    rw [charFun_bernoulliConvolution_pow_prod (ha₁_pos.le.trans hr.1)
      (hr.2.trans_lt hb₁_lt) hn_pos ξ,
      ← Finset.mul_prod_erase (Finset.range n) _ (Finset.mem_range.mpr hn_pos),
      pow_zero, one_mul, norm_mul, norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_charFun_le_one _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
    (Real.rpow_nonneg (abs_nonneg ξ) _)

private lemma rpow_inv_succ_le_rpow_inv {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (ha₀_le : a₀ ≤ 501 / 1000)
    (hb₀_eq : b₀ = 712 / 1000) (k : ℕ) (hk : 1 ≤ k) :
    a₀ ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ b₀ ^ (1 / (k : ℝ)) := by
  have hpow : a₀ ^ k ≤ b₀ ^ (k + 1) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [pow_one, hb₀_eq]
      nlinarith
    | succ m _ ih =>
      have ha_le_b : a₀ ≤ b₀ := ha₀_le.trans (by rw [hb₀_eq]; norm_num)
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih ha_le_b ha₀.le (by rw [hb₀_eq]; positivity)
  have hb₀_pos : 0 < b₀ := by rw [hb₀_eq]; norm_num
  let e : ℝ := 1 / ((k * (k + 1) : ℕ) : ℝ)
  have he : 0 ≤ e := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have h1 : (a₀ ^ k) ^ e = a₀ ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha₀.le]
    congr 1
    dsimp [e]
    push_cast
    field_simp [hk_ne, hk1_ne]
  have h2 : (b₀ ^ (k + 1)) ^ e = b₀ ^ (1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb₀_pos.le]
    congr 1
    dsimp [e]
    push_cast
    field_simp [hk_ne, hk1_ne]
  calc a₀ ^ (1 / ((k + 1 : ℕ) : ℝ)) = (a₀ ^ k) ^ e := h1.symm
    _ ≤ (b₀ ^ (k + 1)) ^ e := Real.rpow_le_rpow (pow_nonneg ha₀.le k) hpow he
    _ = b₀ ^ (1 / (k : ℝ)) := h2

private lemma Icc_subset_biUnion_rpow_inv {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (ha₀_le : a₀ ≤ 501 / 1000)
    (hb₀_eq : b₀ = 712 / 1000) :
    ∀ {n : ℕ}, 1 ≤ n →
      Set.Icc a₀ (b₀ ^ (1 / (n : ℝ))) ⊆
        ⋃ k ∈ Finset.Icc 1 n, Set.Icc (a₀ ^ (1 / (k : ℝ))) (b₀ ^ (1 / (k : ℝ))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro r hr
    refine Set.mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    simpa using hr
  | succ k hk ih =>
    intro r hr
    by_cases hle : r ≤ b₀ ^ (1 / (k : ℝ))
    · obtain ⟨i, hi, hri⟩ := Set.mem_iUnion₂.mp (ih ⟨hr.1, hle⟩)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.Icc_subset_Icc_right (Nat.le_succ k) hi, hri⟩
    · refine Set.mem_iUnion₂.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      exact ⟨(rpow_inv_succ_le_rpow_inv ha₀ ha₀_le hb₀_eq k hk).trans (not_le.mp hle).le, hr.2⟩

private lemma integrable_restrict_prod_biUnion_finset {f : ℝ × ℝ → ℝ} (S : Finset ℕ)
    (A : ℕ → Set ℝ)
    (hA : ∀ k ∈ S, Integrable f ((volume.restrict (A k)).prod volume)) :
    Integrable f ((volume.restrict (⋃ k ∈ S, A k)).prod volume) := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Measure.restrict_empty, Measure.zero_prod]
    exact integrable_zero_measure
  | insert k S hk ih =>
    have hprod_eq : ∀ s : Set ℝ, (volume.restrict s).prod (volume : Measure ℝ) =
        (volume.prod (volume : Measure ℝ)).restrict (s ×ˢ (Set.univ : Set ℝ)) := fun s ↦ by
      symm
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have h1 : Integrable f ((volume.restrict (A k)).prod volume) :=
      hA k (Finset.mem_insert_self k S)
    have h2 : Integrable f ((volume.restrict (⋃ i ∈ S, A i)).prod volume) :=
      ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    rw [hprod_eq] at h1 h2 ⊢
    have h_sub : ((⋃ i ∈ insert k S, A i) ×ˢ (Set.univ : Set ℝ)) ⊆
        (A k ×ˢ (Set.univ : Set ℝ)) ∪ ((⋃ i ∈ S, A i) ×ˢ (Set.univ : Set ℝ)) := by
      rintro ⟨r, ξ⟩ ⟨hr, _⟩
      rw [Finset.set_biUnion_insert, Set.mem_union] at hr
      rcases hr with hr | hr
      · exact Or.inl ⟨hr, trivial⟩
      · exact Or.inr ⟨hr, trivial⟩
    exact (h1.add_measure h2).mono_measure
      ((Measure.restrict_mono h_sub le_rfl).trans (Measure.restrict_union_le _ _))

/-- **Peres–Schlag Fractional Sobolev Energy Theorem for Infinite Bernoulli Convolutions**
(Y. Peres and W. Schlag, *Smoothness of projections, Bernoulli convolutions, and the dimension of
exceptions*, Duke Math. J. **102**(2) (2000), 193–251, Theorem 5.1, Corollary 5.2, and Lemma 5.5):
for every compact subinterval $[a, b] \subset (1/2, 1)$ (with $1/2 < a \le b < 1$), there exists a
fractional Sobolev exponent $\gamma \in (0, 1/2)$ such that
$(r, \xi) \mapsto |\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ is integrable with respect to
$(\mathrm{volume}|_{[a, b]}) \otimes \mathrm{volume}$.

Proved under standard Lean axioms by combining
`PaperLib.Dynamics.exists_integrable_sobolevWeight_Icc_le` on
the three-window cover of $(1/2, 0.712]$ with modulo-$n$ convolution factorization and Jacobian
rescaling $u = r^n$ over overlapping intervals $[a_0^{1/n}, b_0^{1/n}]$. -/
theorem peres_schlag_bernoulliConvolution_sobolev_energy
    {a b : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧
      Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
        ((volume.restrict (Set.Icc a b)).prod volume) := by
  let a₀ : ℝ := min a (501 / 1000)
  let b₀ : ℝ := 712 / 1000
  have ha₀ : 1 / 2 < a₀ := lt_min ha (by norm_num)
  have ha₀_pos : 0 < a₀ := by linarith
  have ha₀_le : a₀ ≤ 501 / 1000 := min_le_right _ _
  have hab₀ : a₀ ≤ b₀ := ha₀_le.trans (by norm_num)
  have hb₀_lt : b₀ < 1 := by norm_num
  obtain ⟨γ, hγ0, hγ2, hbase⟩ := exists_integrable_sobolevWeight_Icc_le ha₀ hab₀ le_rfl
  have hbase' : Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
      ((volume.restrict (Set.Icc a₀ b₀)).prod volume) := hbase
  have hb_pos : 0 < b := (by linarith : (0 : ℝ) < 1 / 2).trans (ha.trans_le hab)
  have htend : Tendsto (fun n : ℕ ↦ b ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb_pos.le hb
  obtain ⟨N, hN1, hNb⟩ := ((eventually_ge_atTop 1).and
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < b₀)))).exists
  have hb_le : b ≤ b₀ ^ (1 / (N : ℝ)) := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc b = (b ^ N) ^ (1 / (N : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le,
            mul_one_div_cancel hN_ne, Real.rpow_one]
      _ ≤ b₀ ^ (1 / (N : ℝ)) := Real.rpow_le_rpow (pow_nonneg hb_pos.le N) hNb.le (by positivity)
  have hcov : Set.Icc a b ⊆
      ⋃ k ∈ Finset.Icc 1 N, Set.Icc (a₀ ^ (1 / (k : ℝ))) (b₀ ^ (1 / (k : ℝ))) :=
    (Set.Icc_subset_Icc (min_le_left a _) hb_le).trans
      (Icc_subset_biUnion_rpow_inv ha₀_pos ha₀_le rfl hN1)
  have hwin : Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
      ((volume.restrict (⋃ k ∈ Finset.Icc 1 N,
        Set.Icc (a₀ ^ (1 / (k : ℝ))) (b₀ ^ (1 / (k : ℝ))))).prod volume) :=
    integrable_restrict_prod_biUnion_finset (Finset.Icc 1 N)
      (fun k ↦ Set.Icc (a₀ ^ (1 / (k : ℝ))) (b₀ ^ (1 / (k : ℝ)))) fun k hk ↦
      integrable_sobolevEnergy_Icc_rpow_inv_nat ha₀_pos hab₀ hb₀_lt (Finset.mem_Icc.mp hk).1 hbase'
  have hprod_eq : ∀ s : Set ℝ, (volume.restrict s).prod (volume : Measure ℝ) =
      (volume.prod (volume : Measure ℝ)).restrict (s ×ˢ (Set.univ : Set ℝ)) := fun s ↦ by
    symm
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine ⟨γ, hγ0, hγ2, ?_⟩
  rw [hprod_eq] at hwin ⊢
  exact hwin.mono_measure (Measure.restrict_mono (Set.prod_mono_left hcov) le_rfl)

/-! ### Section 3: Supercritical Regularity Corollaries -/

/-- **Peres–Schlag Transversality-Window Sobolev Energy** (Y. Peres and W. Schlag, *Duke Math. J.*
**102**(2) (2000), Lemma 5.5): for every $\varepsilon > 0$, there exists $\gamma \in (0, 1/2)$ such
that $(r, \xi) \mapsto |\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ is integrable on
$[1/2 + \varepsilon, 2^{-1/2}] \times \mathbb{R}$. -/
theorem peres_schlag_sobolev_energy_inv_sqrt_two {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧
      Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
        ((volume.restrict (Set.Icc (1 / 2 + ε) (Real.sqrt 2)⁻¹)).prod volume) := by
  rcases le_or_gt (1 / 2 + ε) (Real.sqrt 2)⁻¹ with hle | hgt
  · have hsqrt : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hb : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt
    exact peres_schlag_bernoulliConvolution_sobolev_energy (by linarith) hle hb
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    rw [Set.Icc_eq_empty (not_le.mpr hgt), Measure.restrict_empty, Measure.zero_prod]
    exact integrable_zero_measure

/-- On every compact subinterval $[a, b] \subset (1/2, 1)$, there exists $\gamma \in (0, 1/2)$ such
that `sobolevEnergyIntegrand γ r` is integrable on $\mathbb{R}$ for Lebesgue-almost every
$r \in [a, b]$. -/
theorem ae_integrable_sobolevEnergy_of_Icc {a b : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧
      ∀ᵐ r ∂(volume.restrict (Set.Icc a b)),
        Integrable (sobolevEnergyIntegrand γ r) volume := by
  obtain ⟨γ, hγ0, hγ2, hint⟩ := peres_schlag_bernoulliConvolution_sobolev_energy ha hab hb
  exact ⟨γ, hγ0, hγ2, hint.prod_right_ae⟩

/-- **Solomyak's Almost-Everywhere $L^2$ Fourier Integrability Theorem** (B. Solomyak, *On the
random series $\sum \pm \lambda^n$ (an Erdős problem)*, Ann. of Math. (2) **142**(3) (1995),
611–625, Theorem 1.1; deduced from Peres–Schlag): for Lebesgue-almost every $r \in (1/2, 1)$, the
squared characteristic function $\xi \mapsto |\widehat{\mu}_r(\xi)|^2$ is integrable on
$\mathbb{R}$. -/
theorem ae_integrable_charFun_sq_bernoulliConvolution :
    ∀ᵐ r ∂(volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)),
      Integrable (fun ξ : ℝ ↦ ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) volume := by
  let I : ℕ → Set ℝ := fun k ↦
    Set.Icc (1 / 2 + (2 : ℝ)⁻¹ ^ (k + 2)) (1 - (2 : ℝ)⁻¹ ^ (k + 2))
  have hcov : Set.Ioo (1 / 2 : ℝ) 1 = ⋃ k : ℕ, I k := by
    ext r
    simp only [Set.mem_Ioo, Set.mem_iUnion, I, Set.mem_Icc]
    constructor
    · rintro ⟨hr1, hr2⟩
      have hδ : 0 < min (r - 1 / 2) (1 - r) := lt_min (by linarith) (by linarith)
      have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
          (tendsto_add_atTop_nat 2)
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
      exact ⟨k, by linarith [lt_of_lt_of_le hk (min_le_left _ _)],
        by linarith [lt_of_lt_of_le hk (min_le_right _ _)]⟩
    · rintro ⟨k, hk1, hk2⟩
      have hpos : 0 < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro k
  have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
  have hpow_le : (2 : ℝ)⁻¹ ^ (k + 2) ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ (k + 2)
        ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 2 k)
      _ = 1 / 4 := by norm_num
  obtain ⟨γ, hγ0, _, hae⟩ := ae_integrable_sobolevEnergy_of_Icc
    (a := 1 / 2 + (2 : ℝ)⁻¹ ^ (k + 2)) (b := 1 - (2 : ℝ)⁻¹ ^ (k + 2))
    (by linarith) (by linarith) (by linarith)
  filter_upwards [hae] with r hr
  exact integrable_charFun_sq_of_integrable_sobolevEnergy hγ0.le hr

/-- For Lebesgue-almost every $r \in (1/2, 1)$, the characteristic function
`charFun (bernoulliConvolution r)` belongs to $L^2(\mathbb{R})$. -/
theorem ae_memLp_charFun_bernoulliConvolution_two :
    ∀ᵐ r ∂(volume.restrict (Set.Ioo (1 / 2 : ℝ) 1)),
      MemLp (charFun (bernoulliConvolution r)) 2 volume := by
  filter_upwards [ae_integrable_charFun_sq_bernoulliConvolution] with r hr
  exact memLp_charFun_two_of_integrable_charFun_sq hr

/-! ### Section 4: Base Case at `r = 1 / 2` and Sharpness Across `0 < r ≤ 1 / 2` -/

/-! #### 4.1 Critical Parameter Base Case (`r = 1 / 2`, `0 ≤ γ < 1 / 2`) -/

private lemma integrableOn_abs_rpow_compl_Icc_of_lt {c : ℝ} (hc : c < -1) :
    IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ c) (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
  have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext ξ
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi]
  have h_pos : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ c) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_Ioi_rpow_of_lt hc zero_lt_one).congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (zero_lt_one.trans hξ)]
  have h_neg : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ c) (Set.Iio (-1 : ℝ)) volume := by
    have hmp : MeasurePreserving (fun ξ : ℝ ↦ -ξ) volume volume := Measure.measurePreserving_neg _
    have hpre : (fun ξ : ℝ ↦ -ξ) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by ext ξ; simp
    have hcomp : (fun ξ : ℝ ↦ |ξ| ^ c) = ((fun ξ : ℝ ↦ |ξ| ^ c) ∘ fun ξ : ℝ ↦ -ξ) := by
      ext ξ; simp
    rw [← hpre, hcomp]
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr h_pos
  rw [hcompl]
  exact h_neg.union h_pos

private lemma sobolevEnergyIntegrand_half_eq_of_ne_zero (γ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    sobolevEnergyIntegrand γ (1 / 2) ξ =
      (Real.sin (2 * ξ) ^ 2 / 4) * |ξ| ^ (2 * γ - 2) := by
  have hpos : 0 < |ξ| := abs_pos.mpr hξ
  rw [sobolevEnergyIntegrand_apply, charFun_bernoulliConvolution_half]
  split_ifs with h0
  · exact (hξ h0).elim
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, ← sq_abs ξ,
      show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv, mul_inv,
      ← mul_assoc (Real.sin (2 * ξ) ^ 2) 4⁻¹, ← div_eq_mul_inv (Real.sin (2 * ξ) ^ 2) 4,
      mul_assoc, ← Real.rpow_natCast |ξ| 2, Nat.cast_ofNat, ← Real.rpow_neg hpos.le,
      ← Real.rpow_add hpos, show (-2 : ℝ) + 2 * γ = 2 * γ - 2 by ring]

/-- **Base-Case Fractional Sobolev Finiteness at $r = 1/2$**: for every $\gamma \in [0, 1/2)$,
`sobolevEnergyIntegrand γ (1 / 2)` is integrable on $\mathbb{R}$. -/
theorem integrable_sobolevEnergy_bernoulliConvolution_half {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ2 : γ < 1 / 2) :
    Integrable (sobolevEnergyIntegrand γ (1 / 2)) volume := by
  let S : Set ℝ := Set.Icc (-1 : ℝ) 1
  have h1 : Integrable (S.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have h2_on : IntegrableOn (fun ξ : ℝ ↦ (1 / 4 : ℝ) * |ξ| ^ (2 * γ - 2)) Sᶜ volume :=
    (integrableOn_abs_rpow_compl_Icc_of_lt (c := 2 * γ - 2) (by linarith)).const_mul (1 / 4)
  have h2 : Integrable (Sᶜ.indicator fun ξ : ℝ ↦ (1 / 4 : ℝ) * |ξ| ^ (2 * γ - 2)) volume :=
    h2_on.integrable_indicator measurableSet_Icc.compl
  refine (h1.add h2).mono' (measurable_sobolevEnergyIntegrand γ (1 / 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sobolevEnergyIntegrand_nonneg γ (1 / 2) ξ)]
  by_cases hξ : ξ ∈ S
  · have hnot : ξ ∉ Sᶜ := fun hc ↦ hc hξ
    rw [Pi.add_apply, Set.indicator_of_mem hξ, Set.indicator_of_notMem hnot, add_zero]
    exact sobolevEnergyIntegrand_le_one_of_abs_le_one hγ0 (1 / 2) (abs_le.mpr hξ)
  · have hmem : ξ ∈ Sᶜ := hξ
    have hne : ξ ≠ 0 := fun h0 ↦ hξ (by rw [h0]; exact ⟨by norm_num, by norm_num⟩)
    rw [Pi.add_apply, Set.indicator_of_notMem hξ, Set.indicator_of_mem hmem, zero_add,
      sobolevEnergyIntegrand_half_eq_of_ne_zero γ hne]
    have hsin_sq : Real.sin (2 * ξ) ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (2 * ξ), abs_le.mp (Real.abs_sin_le_one (2 * ξ))]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg ξ) _)

/-! #### 4.2 Critical Exponent Divergence at `r = 1 / 2` (`γ ≥ 1 / 2`) -/

private noncomputable def harmonicInterval (k : ℕ) : Set ℝ :=
  Set.Icc (((k + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 8)
    (((k + 1 : ℕ) : ℝ) * Real.pi / 2 + 3 * Real.pi / 8)

private lemma mem_harmonicInterval_bounds {k : ℕ} {ξ : ℝ} (hξ : ξ ∈ harmonicInterval k) :
    1 ≤ ξ ∧ ξ ≤ ((k + 2 : ℕ) : ℝ) * Real.pi / 2 ∧ (1 / 2 : ℝ) ≤ Real.sin (2 * ξ) ^ 2 := by
  rcases hξ with ⟨hlo, hhi⟩
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hξ1 : 1 ≤ ξ := by nlinarith
  have hξ_hi : ξ ≤ ((k + 2 : ℕ) : ℝ) * Real.pi / 2 := by
    have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hk2]
    linarith [Real.pi_pos]
  let θ : ℝ := 4 * ξ - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have h4ξ : 4 * ξ = θ + (k + 1 : ℕ) * (2 * Real.pi) := by dsimp [θ]; ring
  have hθ_lo : Real.pi / 2 ≤ θ := by dsimp [θ]; linarith
  have hθ_hi : θ ≤ Real.pi + Real.pi / 2 := by dsimp [θ]; linarith
  have hcos : Real.cos (4 * ξ) ≤ 0 := by
    rw [h4ξ, Real.cos_add_nat_mul_two_pi]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ_lo hθ_hi
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (2 * ξ) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (2 * ξ) = 4 * ξ by ring]
    linarith
  exact ⟨hξ1, hξ_hi, hsin⟩

private lemma pairwise_disjoint_harmonicInterval :
    Pairwise (Disjoint on harmonicInterval) := by
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (harmonicInterval m) (harmonicInterval n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ξ hm hn ↦ ?_
    have hmn_cast : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 2 ≤ n + 1 by omega)
    rcases hm with ⟨_, hm_hi⟩
    rcases hn with ⟨hn_lo, _⟩
    nlinarith [Real.pi_pos]
  intro m n hne
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt h
  · exact (hne rfl).elim
  · exact (hlt h).symm

private lemma sobolevEnergyIntegrand_half_ge_on_harmonicInterval {γ : ℝ} (hγ : 1 / 2 ≤ γ)
    {k : ℕ} {ξ : ℝ} (hξ : ξ ∈ harmonicInterval k) :
    1 / (4 * ((k + 2 : ℕ) : ℝ) * Real.pi) ≤ sobolevEnergyIntegrand γ (1 / 2) ξ := by
  obtain ⟨hξ1, hξ_hi, hsin⟩ := mem_harmonicInterval_bounds hξ
  have hξ_pos : 0 < ξ := zero_lt_one.trans_le hξ1
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hhi_pos : 0 < ((k + 2 : ℕ) : ℝ) * Real.pi / 2 := by positivity
  rw [sobolevEnergyIntegrand_half_eq_of_ne_zero γ hξ_pos.ne', abs_of_pos hξ_pos]
  have hrpow : ξ⁻¹ ≤ ξ ^ (2 * γ - 2) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith)
  have hinv : (((k + 2 : ℕ) : ℝ) * Real.pi / 2)⁻¹ ≤ ξ⁻¹ := inv_anti₀ hξ_pos hξ_hi
  calc 1 / (4 * ((k + 2 : ℕ) : ℝ) * Real.pi)
      = ((1 / 2 : ℝ) / 4) * (((k + 2 : ℕ) : ℝ) * Real.pi / 2)⁻¹ := by
        field_simp [hk2_pos.ne', Real.pi_ne_zero]
    _ ≤ (Real.sin (2 * ξ) ^ 2 / 4) * ξ ^ (2 * γ - 2) := by
        exact mul_le_mul (by linarith) (hinv.trans hrpow) (by positivity) (by positivity)

/-- **Sharpness of $\gamma < 1/2$ at $r = 1/2$**: for every $\gamma \ge 1/2$,
`sobolevEnergyIntegrand γ (1 / 2)` is not integrable on $\mathbb{R}$. -/
theorem not_integrable_sobolevEnergy_bernoulliConvolution_half_of_half_le
    {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    ¬ Integrable (sobolevEnergyIntegrand γ (1 / 2)) volume := by
  intro hint
  have hmeas_J : ∀ k : ℕ, MeasurableSet (harmonicInterval k) := fun _ ↦ measurableSet_Icc
  have hterm_ge : ∀ k : ℕ, (1 / 16 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) ≤
      ∫ ξ in harmonicInterval k, sobolevEnergyIntegrand γ (1 / 2) ξ := fun k ↦ by
    have hconst : IntegrableOn (fun _ : ℝ ↦ 1 / (4 * ((k + 2 : ℕ) : ℝ) * Real.pi))
        (harmonicInterval k) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono := setIntegral_mono_on hconst hint.integrableOn (hmeas_J k)
      (fun ξ hξ ↦ sobolevEnergyIntegrand_half_ge_on_harmonicInterval hγ hξ)
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : volume.real (harmonicInterval k) = Real.pi / 4 := by
      rw [measureReal_def, harmonicInterval, Real.volume_Icc]
      have hdiff : ((k + 1 : ℕ) : ℝ) * Real.pi / 2 + 3 * Real.pi / 8 -
          (((k + 1 : ℕ) : ℝ) * Real.pi / 2 + Real.pi / 8) = Real.pi / 4 := by ring
      rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
    rw [hvol] at hmono
    have hk2_ne : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    refine (le_of_eq ?_).trans hmono
    field_simp [hk2_ne, Real.pi_ne_zero]
    ring
  have hsum_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 / 16 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) ≤
        ∫ ξ, sobolevEnergyIntegrand γ (1 / 2) ξ := fun N ↦ by
    calc ∑ k ∈ Finset.range N, (1 / 16 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.range N, ∫ ξ in harmonicInterval k, sobolevEnergyIntegrand γ (1 / 2) ξ :=
          Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ = ∫ ξ in ⋃ k ∈ Finset.range N, harmonicInterval k,
            sobolevEnergyIntegrand γ (1 / 2) ξ := by
          rw [integral_biUnion_finset (Finset.range N) (fun k _ ↦ hmeas_J k)
            (pairwise_disjoint_harmonicInterval.set_pairwise _) (fun _ _ ↦ hint.integrableOn)]
      _ ≤ ∫ ξ, sobolevEnergyIntegrand γ (1 / 2) ξ :=
          setIntegral_le_integral hint
            (Eventually.of_forall (sobolevEnergyIntegrand_nonneg γ (1 / 2)))
  have htend_shift : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / ((k + 2 : ℕ) : ℝ)))
      atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), (1 / ((i : ℝ) + 1)))
        atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range (N + 1), (1 / ((i : ℝ) + 1))) - 1)
        atTop atTop := Tendsto.atTop_add h1 tendsto_const_nhds
    refine h2.congr fun N ↦ ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have htend_div : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 / 16 : ℝ) * (1 / ((k + 2 : ℕ) : ℝ))) atTop atTop := by
    simp_rw [← Finset.mul_sum]
    exact Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 16) htend_shift
  obtain ⟨N, hN⟩ := (htend_div.eventually
    (eventually_gt_atTop (∫ ξ, sobolevEnergyIntegrand γ (1 / 2) ξ))).exists
  linarith [hsum_le N]

/-- **Exact Fractional Sobolev Threshold at $r = 1/2$**: for $\gamma \ge 0$,
`sobolevEnergyIntegrand γ (1 / 2)` is integrable on $\mathbb{R}$ if and only if $\gamma < 1/2$. -/
theorem integrable_sobolevEnergy_bernoulliConvolution_half_iff {γ : ℝ} (hγ0 : 0 ≤ γ) :
    Integrable (sobolevEnergyIntegrand γ (1 / 2)) volume ↔ γ < 1 / 2 :=
  ⟨fun hint ↦ lt_of_not_ge fun hge ↦
      not_integrable_sobolevEnergy_bernoulliConvolution_half_of_half_le hge hint,
   integrable_sobolevEnergy_bernoulliConvolution_half hγ0⟩

/-! #### 4.3 Gaussian Heat-Kernel Identity and Subcritical Divergence (`0 < r < 1 / 2`) -/

private lemma integral_gaussian_fourier_real {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ∫ ξ : ℝ, ((Real.exp (-t * ξ ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (2 * Real.pi / t) * Real.exp (-z ^ 2 / (2 * t)) : ℝ) : ℂ) := by
  have hb : 0 < ((t / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hfg := fourierIntegral_gaussian hb (z : ℂ)
  have hlhs : (∫ ξ : ℝ, ((Real.exp (-t * ξ ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I)) =
      ∫ ξ : ℝ, Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp, mul_comm]
    congr 1 <;> (congr 1; push_cast; ring)
  rw [hlhs, hfg, Complex.ofReal_mul]
  congr 1
  · have hdiv : (Real.pi : ℂ) / ((t / 2 : ℝ) : ℂ) = ((2 * Real.pi / t : ℝ) : ℂ) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast; field_simp [htC]
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  · rw [Complex.ofReal_exp]
    congr 1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp [htC]; ring

private lemma integral_prod_cexp_sub_eq_charFun_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ξ : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp (((p.1 - p.2) * ξ : ℝ) * Complex.I) ∂(μ.prod μ) =
      ((‖charFun μ ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hsplit : (fun p : ℝ × ℝ ↦ Complex.exp (((p.1 - p.2) * ξ : ℝ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp ((ξ : ℂ) * (p.1 : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((ξ : ℂ) * (p.2 : ℂ) * Complex.I)) := by
    ext ⟨x, y⟩
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [hsplit, integral_prod_mul (fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I))
      (fun y : ℝ ↦ (starRingEnd ℂ) (Complex.exp ((ξ : ℂ) * (y : ℂ) * Complex.I))),
    integral_conj, ← charFun_apply_real, Complex.ofReal_pow]
  exact RCLike.mul_conj (charFun μ ξ)

/-- **Gaussian Heat-Kernel Fourier Identity** for any Borel probability measure $\mu$ on
$\mathbb{R}$ and scale $t > 0$:
$\frac{1}{2\pi}\int_{\mathbb{R}} e^{-t\xi^2/2} |\widehat{\mu}(\xi)|^2 \, d\xi =
\frac{1}{\sqrt{2\pi t}} \iint_{\mathbb{R}^2} e^{-(x - y)^2 / (2t)} \,
d(\mu \otimes \mu)(x, y)$. -/
theorem gaussian_heat_energy_probMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, Real.exp (-t * ξ ^ 2 / 2) * ‖charFun μ ξ‖ ^ 2 =
      (Real.sqrt (2 * Real.pi * t))⁻¹ *
        ∫ p : ℝ × ℝ, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) := by
  let F : ℝ → ℝ × ℝ → ℂ := fun ξ p ↦
    ((Real.exp (-t * ξ ^ 2 / 2) : ℝ) : ℂ) *
      Complex.exp (((p.1 - p.2) * ξ : ℝ) * Complex.I)
  have hF_int : Integrable (uncurry F) (volume.prod (μ.prod μ)) := by
    have hg : Integrable (fun ξ : ℝ ↦ Real.exp (-(t / 2) * ξ ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have hprod := hg.mul_prod (integrable_const (1 : ℝ) (μ := μ.prod μ))
    refine hprod.mono' (by dsimp [uncurry, F]; fun_prop) (Eventually.of_forall fun ⟨ξ, p⟩ ↦ ?_)
    dsimp [uncurry, F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal, mul_one, mul_one]
    exact le_of_eq (by congr 1; ring)
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ ξ : ℝ, (∫ p : ℝ × ℝ, F ξ p ∂(μ.prod μ)) ∂volume =
      ((∫ ξ : ℝ, Real.exp (-t * ξ ^ 2 / 2) * ‖charFun μ ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ ξ : ℝ, ∫ p : ℝ × ℝ, F ξ p ∂(μ.prod μ) =
        ((Real.exp (-t * ξ ^ 2 / 2) * ‖charFun μ ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
      dsimp [F]
      rw [integral_const_mul, integral_prod_cexp_sub_eq_charFun_sq, Complex.ofReal_mul]
    simp_rw [hinner]
    exact integral_ofReal
  have hrhs : ∫ p : ℝ × ℝ, (∫ ξ : ℝ, F ξ p ∂volume) ∂(μ.prod μ) =
      ((Real.sqrt (2 * Real.pi / t) *
        ∫ p : ℝ × ℝ, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) : ℝ) : ℂ) := by
    have hinner : ∀ p : ℝ × ℝ, ∫ ξ : ℝ, F ξ p ∂volume =
        ((Real.sqrt (2 * Real.pi / t) * Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) : ℝ) : ℂ) :=
      fun p ↦ integral_gaussian_fourier_real ht (p.1 - p.2)
    simp_rw [hinner]
    exact (integral_ofReal (f := fun p : ℝ × ℝ ↦
      Real.sqrt (2 * Real.pi / t) * Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)))).trans
      (congrArg Complex.ofReal (integral_const_mul _ _))
  rw [hlhs, hrhs] at hswap
  have hre : ∫ ξ : ℝ, Real.exp (-t * ξ ^ 2 / 2) * ‖charFun μ ξ‖ ^ 2 =
      Real.sqrt (2 * Real.pi / t) *
        ∫ p : ℝ × ℝ, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) :=
    Complex.ofReal_injective hswap
  rw [hre, ← mul_assoc]
  congr 1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
  have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [Real.sqrt_div h2pi_pos.le, Real.sqrt_mul h2pi_pos.le]
  field_simp [h2pi_pos.ne', hs_ne, ht_ne]
  rw [Real.sq_sqrt h2pi_pos.le]

private lemma subcritical_gaussian_energy_lower_bound {r : ℝ} (hr0 : 0 < r) (hr2 : r < 1 / 2)
    (m : ℕ) :
    let t : ℝ := (2 * r ^ m / (1 - r)) ^ 2
    ((1 - r) * Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) * ((2 * r)⁻¹) ^ m ≤
      (2 * Real.pi)⁻¹ *
        ∫ ξ : ℝ, Real.exp (-t * ξ ^ 2 / 2) * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 := by
  intro t
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hlen : 0 < 2 * r ^ m / (1 - r) := div_pos (mul_pos zero_lt_two (pow_pos hr0 m)) h1r
  have ht : 0 < t := sq_pos_of_pos hlen
  have hsqrt_t : Real.sqrt t = 2 * r ^ m / (1 - r) := Real.sqrt_sq hlen.le
  rw [gaussian_heat_energy_probMeasure (bernoulliConvolution r) ht]
  set μ := bernoulliConvolution r
  let W : Finset (Word Bool) := wordsOfLengthFinset Bool m
  let Sq : Word Bool → Set (ℝ × ℝ) := fun w ↦ bernoulliCylinder r w ×ˢ bernoulliCylinder r w
  have hSq_meas : ∀ w, MeasurableSet (Sq w) := fun w ↦ by
    dsimp [Sq]; rw [bernoulliCylinder_eq_Icc hr0.le hr1 w]
    exact measurableSet_Icc.prod measurableSet_Icc
  have hSq_disj : (W : Set (Word Bool)).PairwiseDisjoint Sq := by
    intro w₁ hw₁ w₂ hw₂ hne
    have hlen₁ : w₁.length = m := mem_wordsOfLengthFinset_iff.mp hw₁
    have hlen₂ : w₂.length = m := mem_wordsOfLengthFinset_iff.mp hw₂
    exact (disjoint_bernoulliCylinder_of_lt_half hr0 hr2 (hlen₁.trans hlen₂.symm) hne).set_prod_left
      _ _
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) ^ 2 / (2 * t))) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hSq_int : ∀ w ∈ W,
      Real.exp (-(1 / 2 : ℝ)) * ((2 : ℝ)⁻¹ ^ m) ^ 2 ≤
        ∫ p in Sq w, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) := by
    intro w hw
    have hw_len : w.length = m := mem_wordsOfLengthFinset_iff.mp hw
    have hp_ge : ∀ p ∈ Sq w, Real.exp (-(1 / 2 : ℝ)) ≤
        Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy ⊢
      rw [bernoulliCylinder_eq_Icc hr0.le hr1 w, hw_len, Set.mem_Icc] at hx
      rw [bernoulliCylinder_eq_Icc hr0.le hr1 w, hw_len, Set.mem_Icc] at hy
      have h2d : 2 * r ^ m / (1 - r) = r ^ m / (1 - r) + r ^ m / (1 - r) := by ring
      have habs : |x - y| ≤ 2 * r ^ m / (1 - r) :=
        abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hsq : (x - y) ^ 2 ≤ t := by
        dsimp [t]
        nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
      refine Real.exp_le_exp.mpr ?_
      rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
      linarith
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hg_int.integrableOn (hSq_meas w) hp_ge
    rw [setIntegral_const, smul_eq_mul, mul_comm _ (Real.exp _)] at hmono
    have hvol : (μ.prod μ).real (Sq w) = ((2 : ℝ)⁻¹ ^ m) ^ 2 := by
      dsimp [Sq]
      rw [measureReal_def, Measure.prod_prod,
        bernoulliConvolution_bernoulliCylinder_of_lt_half hr0 hr2 w, hw_len,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, sq]
    rwa [hvol] at hmono
  have hsum_int : Real.exp (-(1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ m ≤
      ∫ p : ℝ × ℝ, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) := by
    calc Real.exp (-(1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ m
        = ∑ _w ∈ W, Real.exp (-(1 / 2 : ℝ)) * ((2 : ℝ)⁻¹ ^ m) ^ 2 := by
          rw [Finset.sum_const, card_wordsOfLengthFinset, Fintype.card_bool, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          have h2m : (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m) ^ 2 = (2 : ℝ)⁻¹ ^ m := by
            rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
          linear_combination -Real.exp (-(1 / 2 : ℝ)) * h2m
      _ ≤ ∑ w ∈ W, ∫ p in Sq w, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) :=
          Finset.sum_le_sum hSq_int
      _ = ∫ p in ⋃ w ∈ W, Sq w, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) := by
          rw [integral_biUnion_finset W (fun w _ ↦ hSq_meas w) hSq_disj
            (fun _ _ ↦ hg_int.integrableOn)]
      _ ≤ ∫ p : ℝ × ℝ, Real.exp (-(p.1 - p.2) ^ 2 / (2 * t)) ∂(μ.prod μ) :=
          setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcoeff : ((1 - r) * Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) *
        ((2 * r)⁻¹) ^ m =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.exp (-(1 / 2 : ℝ)) * (2 : ℝ)⁻¹ ^ m) := by
    rw [Real.sqrt_mul h2pi_pos.le, hsqrt_t, mul_inv (2 : ℝ) r, mul_pow, inv_pow r m]
    have hs_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    have hrm_ne : r ^ m ≠ 0 := (pow_pos hr0 m).ne'
    field_simp [hs_ne, hrm_ne, h1r.ne']
  rw [hcoeff]
  exact mul_le_mul_of_nonneg_left hsum_int (by positivity)

/-- **Subcritical $L^2$ Fourier Divergence**: for every $0 < r < 1/2$, the squared characteristic
function $\xi \mapsto |\widehat{\mu}_r(\xi)|^2$ is not integrable on $\mathbb{R}$. -/
theorem not_integrable_charFun_sq_bernoulliConvolution_of_lt_half {r : ℝ} (hr0 : 0 < r)
    (hr2 : r < 1 / 2) :
    ¬ Integrable (fun ξ : ℝ ↦ ‖charFun (bernoulliConvolution r) ξ‖ ^ 2) volume := by
  intro hint
  have hbound : ∀ m : ℕ,
      ((1 - r) * Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) * ((2 * r)⁻¹) ^ m ≤
        (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 := fun m ↦ by
    let t : ℝ := (2 * r ^ m / (1 - r)) ^ 2
    have h1r : 0 < 1 - r := by linarith
    have ht : 0 < t := sq_pos_of_pos (div_pos (mul_pos zero_lt_two (pow_pos hr0 m)) h1r)
    have hle_pt : ∀ ξ : ℝ, Real.exp (-t * ξ ^ 2 / 2) * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 ≤
        ‖charFun (bernoulliConvolution r) ξ‖ ^ 2 := fun ξ ↦ by
      have hexp : Real.exp (-t * ξ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg ξ]) zero_le_two)
      nlinarith [sq_nonneg ‖charFun (bernoulliConvolution r) ξ‖]
    have hg_int : Integrable
        (fun ξ : ℝ ↦ Real.exp (-t * ξ ^ 2 / 2) * ‖charFun (bernoulliConvolution r) ξ‖ ^ 2)
        volume := by
      refine hint.mono' ((Continuous.measurable (by fun_prop)).mul
        (measurable_charFun.norm.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle_pt ξ
    exact (subcritical_gaussian_energy_lower_bound hr0 hr2 m).trans
      (mul_le_mul_of_nonneg_left (integral_mono hg_int hint hle_pt) (by positivity))
  have hC_pos : 0 < (1 - r) * Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt (2 * Real.pi)) :=
    div_pos (mul_pos (by linarith) (Real.exp_pos _)) (by positivity)
  have h2r_gt : 1 < (2 * r)⁻¹ := (one_lt_inv₀ (by positivity)).mpr (by linarith)
  have htend : Tendsto (fun m : ℕ ↦
      ((1 - r) * Real.exp (-(1 / 2 : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) * ((2 * r)⁻¹) ^ m)
      atTop atTop :=
    Tendsto.const_mul_atTop hC_pos (tendsto_pow_atTop_atTop_of_one_lt h2r_gt)
  obtain ⟨m, hm⟩ := (htend.eventually (eventually_gt_atTop
    ((2 * Real.pi)⁻¹ * ∫ ξ : ℝ, ‖charFun (bernoulliConvolution r) ξ‖ ^ 2))).exists
  linarith [hbound m]

/-- **Subcritical Fractional Sobolev Divergence**: for every $0 < r < 1/2$ and every $\gamma \ge 0$,
`sobolevEnergyIntegrand γ r` is not integrable on $\mathbb{R}$. -/
theorem not_integrable_sobolevEnergy_bernoulliConvolution_of_lt_half {r γ : ℝ} (hr0 : 0 < r)
    (hr2 : r < 1 / 2) (hγ : 0 ≤ γ) :
    ¬ Integrable (sobolevEnergyIntegrand γ r) volume :=
  fun hint ↦ not_integrable_charFun_sq_bernoulliConvolution_of_lt_half hr0 hr2
    (integrable_charFun_sq_of_integrable_sobolevEnergy hγ hint)

/-- **Sharpness of the Supercritical Lower Endpoint $a > 1/2$**: for every nondegenerate compact
interval $[a, b] \subseteq (0, 1/2]$ (with $0 < a < b \le 1/2$) and every $\gamma \ge 0$, the joint
fractional Sobolev energy $(r, \xi) \mapsto |\widehat{\mu}_r(\xi)|^2 |\xi|^{2\gamma}$ is not
integrable with respect to $(\mathrm{volume}|_{[a, b]}) \otimes \mathrm{volume}$. -/
theorem not_integrable_prod_sobolevEnergy_of_lt_half {a b γ : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1 / 2) (hγ : 0 ≤ γ) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ sobolevEnergyIntegrand γ p.1 p.2)
      ((volume.restrict (Set.Icc a b)).prod volume) := by
  intro hint
  have hae_Icc : ∀ᵐ r ∂(volume.restrict (Set.Icc a b)),
      Integrable (sobolevEnergyIntegrand γ r) volume := hint.prod_right_ae
  have hae_Ioo : ∀ᵐ r ∂(volume.restrict (Set.Ioo a b)),
      r ∈ Set.Ioo a b ∧ Integrable (sobolevEnergyIntegrand γ r) volume :=
    (ae_restrict_mem measurableSet_Ioo).and
      (ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hae_Icc)
  have hne_zero : (volume.restrict (Set.Ioo a b)) ≠ 0 := by
    intro h0
    have hvol : volume (Set.Ioo a b) = 0 := by
      simpa using congrArg (fun ν : Measure ℝ ↦ ν Set.univ) h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
    linarith
  have : NeBot (ae (volume.restrict (Set.Ioo a b))) := ae_neBot.mpr hne_zero
  obtain ⟨r, ⟨hra, hrb⟩, hr_int⟩ := hae_Ioo.exists
  exact not_integrable_sobolevEnergy_bernoulliConvolution_of_lt_half
    (ha.trans hra) (hrb.trans_le hb) hγ hr_int

end PaperLib.Dynamics
