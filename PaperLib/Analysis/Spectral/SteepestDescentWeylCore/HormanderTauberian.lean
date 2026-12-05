module

public import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bandlimited Hörmander–Levitan Tauberian Theorem for Spectral Counting Functions

Unconditional Hörmander–Levitan Tauberian framework under standard Lean axioms, building the even
unit-mass mollifier $\rho(s) := \int_{\mathbb{R}} \Psi(t)\,\Psi(t - s)\,\mathrm{d}t$ and
$\rho_R(s) := R\,\rho(R s)$ from `LaplaceTransform.bandlimitedWeight1D`, proving their cosine
Fourier representations and trace identity, and deducing sharp $O(\mu^{d-1})$ and
$O(\lambda^{(d-1)/2})$ Weyl remainders for $N(\lambda) := \#\{k : \lambda_k \le \lambda\}$.

## Main declarations
- `MeasureTheory.spectralCountLe`, `spectralCountLe_mono`, `spectralCountLe_eq_zero_of_lt`,
  `spectralCountLe_sqrt_eq`: spectral counting function API.
- `MeasureTheory.hormanderSymbol`, `MeasureTheory.hormanderMollifier`, `hormanderMollifierScale`,
  `hormanderMollifier_eq_cosine_integral`, `hormanderMollifierScale_eq_cosine_integral`,
  `sum_hormanderMollifierScale_eq_cosine_trace`: mollifier, cosine Fourier, and trace API.
- `MeasureTheory.spectralCountLe_sub_le_of_mollifier_bound`,
  `abs_spectralCountLe_sub_le_of_unit_cluster`, `abs_convolution_sub_spectralCountLe_le`,
  `integral_tsum_mollifier_eq_convolution`,
  `spectralCountLe_weyl_remainder_of_mollified_asymptotic`,
  `eigenvalueCountingLe_weyl_remainder_of_cosine_tauberian`,
  `hormanderTauberian_1d_quadratic_witness`,
  `hormanderMollifier_positive_and_compact_support_witness`: Tauberian chain and witnesses.
-/

public section

open Filter Set Asymptotics LaplaceTransform
open scoped Topology FourierTransform ENNReal

namespace MeasureTheory

/-! ### Spectral Counting Function -/

/-- Spectral counting function $N(\lambda) := \#\{k \in \mathbb{N} : \lambda_k \le \lambda\}$. -/
noncomputable def spectralCountLe (ev : ℕ → ℝ) (lam : ℝ) : ℕ := ({k : ℕ | ev k ≤ lam}).ncard

/-- Unfolding lemma for `MeasureTheory.spectralCountLe`. -/
lemma spectralCountLe_def : spectralCountLe =
    fun (ev : ℕ → ℝ) (lam : ℝ) ↦ ({k : ℕ | ev k ≤ lam}).ncard := by ext; simp only [spectralCountLe]

/-- Pointwise evaluation of `MeasureTheory.spectralCountLe`. -/
@[simp, grind =] lemma spectralCountLe_apply (ev : ℕ → ℝ) (lam : ℝ) :
    spectralCountLe ev lam = ({k : ℕ | ev k ≤ lam}).ncard := by simp only [spectralCountLe]

private lemma finite_setOf_le_of_tendsto {ev : ℕ → ℝ} (hev : Tendsto ev atTop atTop) (lam : ℝ) :
    ({k : ℕ | ev k ≤ lam}).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.eventually_gt_atTop lam)
  exact (Set.finite_Iio N).subset fun k hk ↦ lt_of_not_ge fun h ↦ not_le.mpr (hN k h) hk

/-- When `ev` tends to $+\infty$, `spectralCountLe ev` is monotone. -/
theorem spectralCountLe_mono {ev : ℕ → ℝ} (hev : Tendsto ev atTop atTop) :
    Monotone (spectralCountLe ev) := fun _ b hab ↦ by
  simp only [spectralCountLe_apply]
  exact Set.ncard_le_ncard (fun _ hk ↦ le_trans hk hab) (finite_setOf_le_of_tendsto hev b)

/-- If every entry of `ev` strictly exceeds `lam`, then `spectralCountLe ev lam = 0`. -/
theorem spectralCountLe_eq_zero_of_lt {ev : ℕ → ℝ} {lam : ℝ} (h : ∀ k, lam < ev k) :
    spectralCountLe ev lam = 0 := by
  have he : {k : ℕ | ev k ≤ lam} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ (not_le.mpr (h k)) hk
  simp [spectralCountLe_apply, he]

/-- For nonnegative `ev` and `lam ≥ 0`, taking square roots preserves `spectralCountLe`. -/
theorem spectralCountLe_sqrt_eq {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) {lam : ℝ} (hlam : 0 ≤ lam) :
    spectralCountLe (fun k ↦ Real.sqrt (ev k)) (Real.sqrt lam) = spectralCountLe ev lam := by
  simp only [spectralCountLe_apply]; congr 1; ext k; constructor
  · intro h; have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (hev k), Real.sq_sqrt hlam] at hsq
  · exact Real.sqrt_le_sqrt

/-! ### Bandlimited Even Hörmander–Levitan Tauberian Mollifier -/

/-- Normalized unit-mass bandlimited Schwartz weight $\Psi(v) := w_1(v) / \int_{\mathbb{R}} w_1$. -/
noncomputable def unitBandWeight (v : ℝ) : ℝ :=
  bandlimitedWeight1D v / ∫ t : ℝ, bandlimitedWeight1D t

/-- Unfolding lemma for `MeasureTheory.unitBandWeight`. -/
lemma unitBandWeight_def :
    unitBandWeight = fun v : ℝ ↦ bandlimitedWeight1D v / ∫ t : ℝ, bandlimitedWeight1D t := by
  ext; simp only [unitBandWeight]

private lemma unitBandWeight_nonneg (v : ℝ) : 0 ≤ unitBandWeight v :=
  div_nonneg (bandlimitedWeight1D_nonneg v) integral_bandlimitedWeight1D_pos.le

@[fun_prop]
private lemma continuous_unitBandWeight : Continuous unitBandWeight :=
  continuous_bandlimitedWeight1D.div_const _

private lemma integrable_unitBandWeight : Integrable unitBandWeight :=
  integrable_bandlimitedWeight1D.div_const _

private lemma integral_unitBandWeight : (∫ v : ℝ, unitBandWeight v) = 1 := by
  dsimp only [unitBandWeight]; rw [integral_div, div_self integral_bandlimitedWeight1D_pos.ne']

private lemma unitBandWeight_decay (E : ℝ) :
    ∃ C > 0, ∀ v : ℝ, unitBandWeight v ≤ C * (1 + |v|) ^ (-E) := by
  obtain ⟨C₀, hC₀, hle⟩ := bandlimitedWeight1D_decay E
  have hI := integral_bandlimitedWeight1D_pos
  refine ⟨C₀ / ∫ t : ℝ, bandlimitedWeight1D t, div_pos hC₀ hI, fun v ↦ ?_⟩
  dsimp only [unitBandWeight]; rw [div_mul_eq_mul_div, mul_comm C₀]
  exact div_le_div_of_nonneg_right (by linarith [hle v]) hI.le

private lemma integrable_unitBandWeight_mul_rpow (s : ℝ) :
    Integrable (fun v : ℝ ↦ unitBandWeight v * (1 + |v|) ^ s) := by
  have h : (fun v : ℝ ↦ unitBandWeight v * (1 + |v|) ^ s) =
      fun v : ℝ ↦ bandlimitedPower1D s v / ∫ t : ℝ, bandlimitedWeight1D t := by
    ext v; dsimp only [unitBandWeight]; rw [bandlimitedPower1D_apply, div_mul_eq_mul_div]
  rw [h]; exact (integrable_bandlimitedPower1D s).div_const _

private lemma integrable_unitBandWeight_ofReal :
    Integrable (fun v : ℝ ↦ (unitBandWeight v : ℂ)) :=
  Complex.ofRealCLM.integrable_comp integrable_unitBandWeight

/-- Fourier symbol $\widehat{\Psi}(u)$ of the unit-mass bandlimited weight $\Psi$. -/
noncomputable def hormanderSymbol (u : ℝ) : ℂ := 𝓕 (fun v : ℝ ↦ (unitBandWeight v : ℂ)) u

/-- Unfolding lemma for `MeasureTheory.hormanderSymbol`. -/
lemma hormanderSymbol_def :
    hormanderSymbol = fun u : ℝ ↦ 𝓕 (fun v : ℝ ↦ (unitBandWeight v : ℂ)) u := by
  ext; simp only [hormanderSymbol]

/-- Pointwise evaluation of `MeasureTheory.hormanderSymbol`. -/
@[grind =] lemma hormanderSymbol_apply (u : ℝ) :
    hormanderSymbol u = 𝓕 (fun v : ℝ ↦ (unitBandWeight v : ℂ)) u := by
  simp only [hormanderSymbol]

/-- At $u = 0$, `hormanderSymbol 0 = 1`. -/
@[simp, grind =] theorem hormanderSymbol_zero : hormanderSymbol 0 = 1 := by
  rw [hormanderSymbol_apply, Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hcomm := (Complex.ofRealCLM.integral_comp_comm integrable_unitBandWeight).symm
  simp_rw [Complex.ofRealCLM_apply] at hcomm
  rw [← hcomm, integral_unitBandWeight, Complex.ofReal_one]

/-- The Fourier symbol `hormanderSymbol` vanishes for $|u| \ge 1$. -/
theorem hormanderSymbol_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) :
    hormanderSymbol u = 0 := by
  rw [hormanderSymbol_apply, Real.fourier_real_eq_integral_exp_smul]
  have hcongr : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * u) * Complex.I) •
      (unitBandWeight v : ℂ)) =
      fun v : ℝ ↦ ((∫ t : ℝ, bandlimitedWeight1D t : ℝ) : ℂ)⁻¹ *
        ((bandlimitedWeight1D v : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * u * v)) := by
    ext v; dsimp only [unitBandWeight]
    rw [smul_eq_mul, Complex.ofReal_div, div_eq_mul_inv,
      show (↑(-2 * Real.pi * v * u) * Complex.I : ℂ) = -2 * Real.pi * Complex.I * u * v by
        push_cast; ring]
    ring
  rw [hcongr, integral_const_mul, fourierIntegral_bandlimitedWeight1D_eq_zero hu, mul_zero]

/-- Continuity of `hormanderSymbol`. -/
@[fun_prop] theorem continuous_hormanderSymbol : Continuous hormanderSymbol :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) integrable_unitBandWeight_ofReal

private lemma integrable_hormanderSymbol : Integrable hormanderSymbol := by
  refine continuous_hormanderSymbol.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc
    fun u hu ↦ ?_
  rw [Function.mem_support] at hu; by_contra hnot; apply hu
  apply hormanderSymbol_eq_zero_of_one_le_abs
  rw [mem_Icc, not_and_or] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private lemma unitBandWeight_eq_fourierIntegral (v : ℝ) :
    (unitBandWeight v : ℂ) =
      ∫ u in Ioc (-1 : ℝ) 1, hormanderSymbol u * Complex.exp (2 * Real.pi * Complex.I * u * v) := by
  have hinv := congr_fun
    ((Complex.continuous_ofReal.comp continuous_unitBandWeight).fourierInv_fourier_eq
      integrable_unitBandWeight_ofReal integrable_hormanderSymbol) v
  dsimp only [Function.comp_apply] at hinv
  have hinv2 : (unitBandWeight v : ℂ) =
      ∫ w : ℝ, hormanderSymbol w * Complex.exp (2 * Real.pi * Complex.I * w * v) := by
    rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1 with w
    rw [smul_eq_mul, hormanderSymbol_apply, mul_comm]
    congr 2; push_cast; ring
  rw [hinv2, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hdiff : ({(-1 : ℝ), 1} : Set ℝ).Countable := by simp
  filter_upwards [hdiff.ae_notMem volume] with w hw
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
  by_cases hmem : w ∈ Ioc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    have hge : 1 ≤ |w| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hmem
      rcases hmem with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hormanderSymbol_eq_zero_of_one_le_abs hge, zero_mul]

/-- Even unit-mass mollifier $\rho(s) := \int_{\mathbb{R}} \Psi(t)\,\Psi(t - s)\,\mathrm{d}t$. -/
noncomputable def hormanderMollifier (s : ℝ) : ℝ :=
  ∫ t : ℝ, unitBandWeight t * unitBandWeight (t - s)

/-- Rescaled Hörmander–Levitan mollifier $\rho_R(s) := R\,\rho(R s)$. -/
noncomputable def hormanderMollifierScale (R s : ℝ) : ℝ := R * hormanderMollifier (R * s)

/-- Unfolding lemma for `MeasureTheory.hormanderMollifier`. -/
lemma hormanderMollifier_def : hormanderMollifier =
    fun s : ℝ ↦ ∫ t : ℝ, unitBandWeight t * unitBandWeight (t - s) := by
  ext; simp only [hormanderMollifier]

/-- Unfolding lemma for `MeasureTheory.hormanderMollifierScale`. -/
lemma hormanderMollifierScale_def (R : ℝ) : hormanderMollifierScale R =
    fun s : ℝ ↦ R * hormanderMollifier (R * s) := by ext; simp only [hormanderMollifierScale]

/-- Pointwise evaluation of `MeasureTheory.hormanderMollifier`. -/
lemma hormanderMollifier_apply (s : ℝ) : hormanderMollifier s =
    ∫ t : ℝ, unitBandWeight t * unitBandWeight (t - s) := by simp only [hormanderMollifier]

/-- Pointwise evaluation of `MeasureTheory.hormanderMollifierScale`. -/
lemma hormanderMollifierScale_apply (R s : ℝ) :
    hormanderMollifierScale R s = R * hormanderMollifier (R * s) := by
  simp only [hormanderMollifierScale]

/-- At bandwidth $R = 0$, the rescaled mollifier vanishes identically. -/
@[simp, grind =] lemma hormanderMollifierScale_zero_left (s : ℝ) :
    hormanderMollifierScale 0 s = 0 := by simp [hormanderMollifierScale_apply]

/-- The Hörmander–Levitan mollifier is nonnegative everywhere on $\mathbb{R}$. -/
theorem hormanderMollifier_nonneg (s : ℝ) : 0 ≤ hormanderMollifier s := by
  rw [hormanderMollifier_apply]
  exact integral_nonneg fun t ↦ mul_nonneg (unitBandWeight_nonneg t) (unitBandWeight_nonneg _)

/-- The Hörmander–Levitan mollifier is even: $\rho(-s) = \rho(s)$. -/
theorem hormanderMollifier_even (s : ℝ) : hormanderMollifier (-s) = hormanderMollifier s := by
  simp only [hormanderMollifier_apply, sub_neg_eq_add]
  rw [← integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ ↦ unitBandWeight t * unitBandWeight (t + s)) s]
  congr 1 with t; rw [sub_add_cancel, mul_comm]

private lemma integrable_unitBandWeight_prod :
    Integrable (Function.uncurry fun s t : ℝ ↦ unitBandWeight t * unitBandWeight (t - s))
      (volume.prod volume) := by
  have hcont : Continuous (Function.uncurry fun s t : ℝ ↦
      unitBandWeight t * unitBandWeight (t - s)) :=
    (continuous_unitBandWeight.comp continuous_snd).mul
      (continuous_unitBandWeight.comp (continuous_snd.sub continuous_fst))
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun t ↦ by
    simpa only [Function.uncurry_apply_pair] using
      (integrable_unitBandWeight.comp_sub_left t).const_mul (unitBandWeight t), ?_⟩
  have hnorm : (fun t : ℝ ↦ ∫ s : ℝ, ‖unitBandWeight t * unitBandWeight (t - s)‖) =
      unitBandWeight := by
    ext t
    simp_rw [Real.norm_of_nonneg (mul_nonneg (unitBandWeight_nonneg t) (unitBandWeight_nonneg _))]
    rw [integral_const_mul, integral_sub_left_eq_self, integral_unitBandWeight, mul_one]
  simpa only [Function.uncurry_apply_pair, hnorm] using integrable_unitBandWeight

/-- The Hörmander–Levitan mollifier is integrable on $\mathbb{R}$. -/
theorem integrable_hormanderMollifier : Integrable hormanderMollifier :=
  integrable_unitBandWeight_prod.integral_prod_left

/-- The Hörmander–Levitan mollifier has total integral $1$ over $\mathbb{R}$. -/
@[simp, grind =] theorem integral_hormanderMollifier : (∫ s : ℝ, hormanderMollifier s) = 1 := by
  simp_rw [hormanderMollifier_apply]; rw [integral_integral_swap integrable_unitBandWeight_prod]
  have hinner : (fun t : ℝ ↦ ∫ s : ℝ, unitBandWeight t * unitBandWeight (t - s)) =
      unitBandWeight := by
    ext t; rw [integral_const_mul, integral_sub_left_eq_self, integral_unitBandWeight, mul_one]
  rw [hinner, integral_unitBandWeight]

private lemma star_hormanderSymbol_eq (u : ℝ) :
    star (hormanderSymbol u) =
      ∫ t : ℝ, (unitBandWeight t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * u * t) := by
  rw [hormanderSymbol_apply, Real.fourier_real_eq_integral_exp_smul, Complex.star_def,
    ← integral_conj]
  congr 1 with t; rw [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm]
  congr 2; rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

/-- Cosine Fourier representation of `hormanderMollifier` on $[-1, 1]$. -/
theorem hormanderMollifier_eq_cosine_integral (s : ℝ) :
    hormanderMollifier s =
      ∫ u in (-1 : ℝ)..1, ‖hormanderSymbol u‖ ^ 2 * Real.cos (2 * Real.pi * u * s) := by
  let Φ := hormanderSymbol; let e : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * x)
  let F : ℝ → ℂ := fun u ↦ ((‖Φ u‖ ^ 2 : ℝ) : ℂ) * e (-(u * s))
  have hker (v : ℝ) : (unitBandWeight v : ℂ) = ∫ u in Ioc (-1 : ℝ) 1, Φ u * e (u * v) := by
    simpa only [e, Complex.ofReal_mul, mul_assoc] using unitBandWeight_eq_fourierIntegral v
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (unitBandWeight p.1 : ℂ) * (Φ p.2 *
      e (p.2 * (p.1 - s)))) (volume.prod (volume.restrict (Ioc (-1 : ℝ) 1))) :=
    (integrable_unitBandWeight.mul_prod continuous_hormanderSymbol.norm.integrableOn_Ioc).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (unitBandWeight_nonneg p.1),
          show e (p.2 * (p.1 - s)) = Complex.exp (↑(2 * Real.pi * (p.2 * (p.1 - s))) * Complex.I) by
            dsimp only [e]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hker_int : Integrable (fun t : ℝ ↦ unitBandWeight t * unitBandWeight (t - s)) := by
    obtain ⟨C, _, hC⟩ := unitBandWeight_decay 0
    exact (integrable_unitBandWeight.mul_const C).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (unitBandWeight_nonneg t) (unitBandWeight_nonneg _))]
        exact mul_le_mul_of_nonneg_left (by simpa using hC (t - s)) (unitBandWeight_nonneg t))
  have hexp (u t : ℝ) : e (u * (t - s)) =
      e (-(u * s)) * Complex.exp (2 * Real.pi * Complex.I * u * t) := by
    dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcomplex : ((hormanderMollifier s : ℝ) : ℂ) = ∫ u in Ioc (-1 : ℝ) 1, F u := by
    rw [hormanderMollifier_apply, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm hker_int,
      show (∫ t : ℝ, Complex.ofRealCLM (unitBandWeight t * unitBandWeight (t - s))) =
        ∫ t : ℝ, ∫ u in Ioc (-1 : ℝ) 1, (unitBandWeight t : ℂ) * (Φ u * e (u * (t - s))) by
        congr 1 with t; simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, hker,
          integral_const_mul], integral_integral_swap hprod]
    congr 1 with u
    rw [show (fun t : ℝ ↦ (unitBandWeight t : ℂ) * (Φ u * e (u * (t - s)))) = fun t : ℝ ↦
        (Φ u * e (-(u * s))) *
          ((unitBandWeight t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * u * t)) by
        ext t; rw [hexp u t]; ring,
      integral_const_mul, ← star_hormanderSymbol_eq u, mul_right_comm,
      show Φ u * star (Φ u) = ((‖Φ u‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  rw [← Complex.ofReal_re (hormanderMollifier s), hcomplex,
    show (∫ u in Ioc (-1 : ℝ) 1, F u).re = ∫ u in Ioc (-1 : ℝ) 1, (F u).re from
      (Complex.reCLM.integral_comp_comm (by fun_prop : Continuous F).integrableOn_Ioc).symm,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1 with u; dsimp only [F, e]
  rw [show (2 * Real.pi * Complex.I * ↑(-(u * s)) : ℂ) = ↑(-(2 * Real.pi * u * s)) * Complex.I by
    push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Rescaled cosine Fourier representation for $R > 0$. -/
theorem hormanderMollifierScale_eq_cosine_integral {R : ℝ} (hR : 0 < R) (s : ℝ) :
    hormanderMollifierScale R s =
      ∫ u in (-R : ℝ)..R, ‖hormanderSymbol (u / R)‖ ^ 2 * Real.cos (2 * Real.pi * u * s) := by
  rw [hormanderMollifierScale_apply, hormanderMollifier_eq_cosine_integral (R * s)]
  have hchg := intervalIntegral.integral_comp_div
    (fun w : ℝ ↦ ‖hormanderSymbol w‖ ^ 2 * Real.cos (2 * Real.pi * w * (R * s)))
    hR.ne' (a := -R) (b := R)
  rw [neg_div, div_self hR.ne', smul_eq_mul] at hchg; rw [← hchg]
  exact intervalIntegral.integral_congr fun u _ ↦ by congr 2; field_simp [hR.ne']

/-- Finite-time cosine-wave trace identity for `hormanderMollifierScale`. -/
theorem sum_hormanderMollifierScale_eq_cosine_trace {R : ℝ} (hR : 0 < R) (M : ℕ)
    (μs : ℕ → ℝ) (μ : ℝ) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range M,
        (hormanderMollifierScale R (μ - μs k) + hormanderMollifierScale R (μ + μs k)) =
      ∫ u in (-R : ℝ)..R, ‖hormanderSymbol (u / R)‖ ^ 2 * Real.cos (2 * Real.pi * u * μ) *
        (∑ k ∈ Finset.range M, Real.cos (2 * Real.pi * u * μs k)) := by
  have hterm (k : ℕ) : (1 / 2 : ℝ) * (hormanderMollifierScale R (μ - μs k) +
      hormanderMollifierScale R (μ + μs k)) = ∫ u in (-R : ℝ)..R, ‖hormanderSymbol (u / R)‖ ^ 2 *
        Real.cos (2 * Real.pi * u * μ) * Real.cos (2 * Real.pi * u * μs k) := by
    rw [hormanderMollifierScale_eq_cosine_integral hR,
      hormanderMollifierScale_eq_cosine_integral hR,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable (-R) R)
        ((by fun_prop : Continuous _).intervalIntegrable (-R) R),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show 2 * Real.pi * u * (μ - μs k) = 2 * Real.pi * u * μ - 2 * Real.pi * u * μs k by ring,
        show 2 * Real.pi * u * (μ + μs k) = 2 * Real.pi * u * μ + 2 * Real.pi * u * μs k by ring,
        Real.cos_sub, Real.cos_add]; ring
  rw [Finset.mul_sum]; simp_rw [hterm]
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable (-R) R)
      ((by fun_prop : Continuous _).intervalIntegrable (-R) R)]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Finset.sum_range_succ]; ring

/-- The Hörmander–Levitan mollifier is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_hormanderMollifier : Continuous hormanderMollifier := by
  rw [show hormanderMollifier = fun s : ℝ ↦ ∫ u in Ioc (-1 : ℝ) 1,
      ‖hormanderSymbol u‖ ^ 2 * Real.cos (2 * Real.pi * u * s) by
    ext s; rw [hormanderMollifier_eq_cosine_integral,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]]
  refine continuous_of_dominated (bound := fun u : ℝ ↦ ‖hormanderSymbol u‖ ^ 2)
    (fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun u ↦ by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
    (by fun_prop : Continuous _).integrableOn_Ioc (Filter.Eventually.of_forall fun _ ↦ by fun_prop)

/-- The Hörmander–Levitan mollifier is strictly positive at the origin: $0 < \rho(0)$. -/
theorem hormanderMollifier_zero_pos : 0 < hormanderMollifier 0 := by
  rw [hormanderMollifier_eq_cosine_integral,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [mul_zero, Real.cos_zero, mul_one]
  have hcont : Continuous (fun u : ℝ ↦ ‖hormanderSymbol u‖ ^ 2) := by fun_prop
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hcont.integrableOn_Ioc]
  refine lt_of_lt_of_le (((isOpen_ne_fun hcont continuous_const).inter isOpen_Ioo).measure_pos
      volume ⟨0, by simp [hormanderSymbol_zero], by norm_num, by norm_num⟩)
    (measure_mono (Set.inter_subset_inter_right _ Ioo_subset_Ioc_self))

/-- Uniform strictly positive lower bound for `hormanderMollifier` on $[-a, a]$. -/
theorem exists_pos_lower_bound_hormanderMollifier :
    ∃ a > 0, ∃ c₀ > 0, ∀ s ∈ Icc (-a) a, c₀ ≤ hormanderMollifier s := by
  have h0 := hormanderMollifier_zero_pos
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    continuous_hormanderMollifier.continuousAt (hormanderMollifier 0 / 2) (half_pos h0)
  refine ⟨δ / 2, half_pos hδ, hormanderMollifier 0 / 2, half_pos h0, fun s hs ↦ ?_⟩
  have hv := h (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [Real.dist_eq, abs_lt] at hv; linarith [hv.1]

/-- Rapid polynomial decay: for every $E \in \mathbb{R}$, $\rho(s) \le C (1 + |s|)^{-E}$. -/
theorem hormanderMollifier_decay (E : ℝ) :
    ∃ C > 0, ∀ s : ℝ, hormanderMollifier s ≤ C * (1 + |s|) ^ (-E) := by
  let Ψ := unitBandWeight; set E' : ℝ := max E 0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := unitBandWeight_decay E'
  have hint := integrable_unitBandWeight_mul_rpow E'
  have hI1 : 1 ≤ ∫ t : ℝ, Ψ t * (1 + |t|) ^ E' :=
    integral_unitBandWeight.symm.trans_le <| integral_mono integrable_unitBandWeight hint fun t ↦
      le_mul_of_one_le_right (unitBandWeight_nonneg t)
        (Real.one_le_rpow (by linarith [abs_nonneg t]) (le_max_right E 0))
  refine ⟨C₁ * ∫ t : ℝ, Ψ t * (1 + |t|) ^ E', mul_pos hC₁_pos (by linarith), fun s ↦ ?_⟩
  have hpeetre (t : ℝ) : Ψ t * Ψ (t - s) ≤ (C₁ * (1 + |s|) ^ (-E')) * (Ψ t * (1 + |t|) ^ E') := by
    have hp (x : ℝ) : 0 < 1 + |x| := by positivity
    have hpow1 : (1 + |s|) ^ E' ≤ (1 + |t|) ^ E' * (1 + |t - s|) ^ E' := by
      rw [← Real.mul_rpow (hp t).le (hp (t - s)).le]
      have : |s| ≤ |t| + |t - s| := by simpa [sub_sub_cancel] using abs_sub t (t - s)
      exact Real.rpow_le_rpow (hp s).le (by nlinarith [abs_nonneg t, abs_nonneg (t - s)])
        (le_max_right E 0)
    have hpow2 : (1 + |t - s|) ^ (-E') ≤ (1 + |t|) ^ E' * (1 + |s|) ^ (-E') := by
      rw [Real.rpow_neg (hp (t - s)).le, Real.rpow_neg (hp s).le, mul_comm, ← div_eq_inv_mul,
        le_div_iff₀ (Real.rpow_pos_of_pos (hp s) E')]
      have h' := (div_le_iff₀ (Real.rpow_pos_of_pos (hp (t - s)) E')).mpr hpow1
      rwa [div_eq_mul_inv, mul_comm] at h'
    have := mul_le_mul_of_nonneg_left
      ((hC₁ (t - s)).trans (mul_le_mul_of_nonneg_left hpow2 hC₁_pos.le)) (unitBandWeight_nonneg t)
    linarith
  have hker_int : Integrable (fun t : ℝ ↦ Ψ t * Ψ (t - s)) :=
    (hint.const_mul _).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (unitBandWeight_nonneg t) (unitBandWeight_nonneg _))]
        exact hpeetre t)
  rw [hormanderMollifier_apply]
  exact ((integral_mono hker_int (hint.const_mul _) hpeetre).trans_eq
    (by rw [integral_const_mul]; ring)).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s])
        (neg_le_neg (le_max_left E 0))) (mul_nonneg hC₁_pos.le (by linarith))

/-- For every $m \in \mathbb{N}$, $s \mapsto \rho(s) (1 + |s|)^m$ is integrable on $\mathbb{R}$. -/
theorem integrable_hormanderMollifier_mul_one_add_abs_pow (m : ℕ) :
    Integrable (fun s : ℝ ↦ hormanderMollifier s * (1 + |s|) ^ m) := by
  obtain ⟨C, hC_pos, hC⟩ := hormanderMollifier_decay ((m : ℝ) + 2)
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
  have hpos : 0 < 1 + |s| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (hormanderMollifier_nonneg s) (pow_nonneg hpos.le m))]
  have hpow : (1 + |s|) ^ (-((m : ℝ) + 2)) * (1 + |s|) ^ m = ((1 + |s|) ^ (2 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast (1 + |s|) m, ← Real.rpow_add hpos,
      show -((m : ℝ) + 2) + (m : ℝ) = -((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ (2 : ℕ) := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
  exact ((mul_le_mul_of_nonneg_right (hC s) (pow_nonneg hpos.le m)).trans_eq
    (by rw [mul_assoc, hpow])).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq)
      hC_pos.le)

private lemma hormanderMollifierScale_nonneg {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    0 ≤ hormanderMollifierScale R s := mul_nonneg hR (hormanderMollifier_nonneg (R * s))

private lemma integral_hormanderMollifierScale {R : ℝ} (hR : 0 < R) :
    (∫ s : ℝ, hormanderMollifierScale R s) = 1 := by
  simp_rw [hormanderMollifierScale_apply]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv, abs_of_pos hR, smul_eq_mul,
    integral_hormanderMollifier, mul_one, mul_inv_cancel₀ hR.ne']

private lemma exists_pos_lower_bound_hormanderMollifierScale {R : ℝ} (hR : 0 < R) :
    ∃ a > 0, ∃ c₀ > 0, ∀ s ∈ Icc (-a) a, c₀ ≤ hormanderMollifierScale R s := by
  obtain ⟨a, ha, c₀, hc₀, hbound⟩ := exists_pos_lower_bound_hormanderMollifier
  refine ⟨a / R, div_pos ha hR, R * c₀, mul_pos hR hc₀, fun s hs ↦ ?_⟩
  rw [hormanderMollifierScale_apply]
  refine mul_le_mul_of_nonneg_left (hbound (R * s) ⟨?_, ?_⟩) hR.le
  · have h1 := mul_le_mul_of_nonneg_left hs.1 hR.le; rwa [mul_neg, mul_div_cancel₀ _ hR.ne'] at h1
  · have h2 := mul_le_mul_of_nonneg_left hs.2 hR.le; rwa [mul_div_cancel₀ _ hR.ne'] at h2

private lemma integrable_hormanderMollifierScale_mul_one_add_abs_pow {R : ℝ} (hR : 0 < R) (m : ℕ) :
    Integrable (fun s : ℝ ↦ hormanderMollifierScale R s * (1 + |s|) ^ m) := by
  set K : ℝ := max 1 R⁻¹
  have hcont : Continuous (fun s : ℝ ↦ hormanderMollifierScale R s * (1 + |s|) ^ m) := by
    simp_rw [hormanderMollifierScale_apply]; fun_prop
  refine (((integrable_hormanderMollifier_mul_one_add_abs_pow m).comp_mul_left' hR.ne').const_mul
    (R * K ^ m)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hormanderMollifierScale_nonneg hR.le s) (by positivity)),
    hormanderMollifierScale_apply]
  have hlin : 1 + |s| ≤ K * (1 + |R * s|) := by
    rw [abs_mul, abs_of_pos hR]
    have : |s| ≤ K * (R * |s|) := (by field_simp [hR.ne'] : |s| = R⁻¹ * (R * |s|)).trans_le <|
      mul_le_mul_of_nonneg_right (le_max_right 1 R⁻¹) (by positivity)
    linarith [le_max_left 1 R⁻¹]
  have hpow : (1 + |s|) ^ m ≤ K ^ m * (1 + |R * s|) ^ m :=
    (mul_pow K _ m).symm ▸ pow_le_pow_left₀ (by positivity) hlin m
  have := mul_le_mul_of_nonneg_left hpow (mul_nonneg hR.le (hormanderMollifier_nonneg (R * s)))
  linarith

private lemma abs_integral_mul_sub_le {ρ f g : ℝ → ℝ} {c : ℝ}
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_int : Integrable ρ) (hρ_int1 : (∫ s : ℝ, ρ s) = 1)
    (hf_meas : AEStronglyMeasurable f volume) (hg_int : Integrable (fun s ↦ ρ s * g s))
    (hbound : ∀ s, |f s - c| ≤ g s) : |(∫ s : ℝ, ρ s * f s) - c| ≤ ∫ s : ℝ, ρ s * g s := by
  have hpt (s : ℝ) : ‖ρ s * (f s - c)‖ ≤ ρ s * g s := by
    rw [norm_mul, Real.norm_of_nonneg (hρ_nonneg s), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbound s) (hρ_nonneg s)
  have hdiff : Integrable (fun s ↦ ρ s * (f s - c)) := hg_int.mono'
    (hρ_int.aestronglyMeasurable.mul (hf_meas.sub aestronglyMeasurable_const))
    (Filter.Eventually.of_forall hpt)
  have hconv : Integrable (fun s ↦ ρ s * f s) :=
    (show (fun s ↦ ρ s * f s) = fun s ↦ ρ s * (f s - c) + ρ s * c by ext s; ring) ▸
      hdiff.add (hρ_int.mul_const c)
  have hrew : (∫ s : ℝ, ρ s * f s) - c = ∫ s : ℝ, ρ s * (f s - c) := by
    calc (∫ s : ℝ, ρ s * f s) - c = (∫ s : ℝ, ρ s * f s) - ∫ s : ℝ, ρ s * c := by
          rw [integral_mul_const, hρ_int1, one_mul]
      _ = ∫ s : ℝ, (ρ s * f s - ρ s * c) := (integral_sub hconv (hρ_int.mul_const c)).symm
      _ = _ := by congr 1 with s; ring
  rw [hrew, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hdiff.norm hg_int hpt)

/-! ### Sharp Hörmander–Levitan Tauberian Theorem -/

/-- Unit-interval spectral cluster bound: $\sum_k \rho(\mu - \mu_k) \le C_0 (1 + \mu)^p$
implies $N(\mu + 1) - N(\mu) \le M (1 + \mu)^p$ for $\mu \ge 0$. -/
theorem spectralCountLe_sub_le_of_mollifier_bound {μs : ℕ → ℝ} {ρ : ℝ → ℝ} {C₀ : ℝ} {p : ℕ}
    (hμs_top : Tendsto μs atTop atTop) (hρ_nonneg : ∀ s, 0 ≤ ρ s)
    (hρ_pos : ∃ a > 0, ∃ c₀ > 0, ∀ s ∈ Icc (-a) a, c₀ ≤ ρ s)
    (hbound : ∀ μ ≥ 0,
      Summable (fun k ↦ ρ (μ - μs k)) ∧ ∑' k, ρ (μ - μs k) ≤ C₀ * (1 + μ) ^ p) :
    ∃ M > 0, ∀ μ ≥ 0,
      (spectralCountLe μs (μ + 1) : ℝ) - (spectralCountLe μs μ : ℝ) ≤ M * (1 + μ) ^ p := by
  obtain ⟨a, ha, c₀, hc₀, hlower⟩ := hρ_pos
  set m : ℕ := Nat.ceil (1 / a) + 1; set C₁ : ℝ := max C₀ 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  refine ⟨(m : ℝ) * (C₁ / c₀) * (1 + (m : ℝ) * a) ^ p, by positivity, fun μ hμ ↦ ?_⟩
  have hfin1 := finite_setOf_le_of_tendsto hμs_top (μ + 1)
  have hfin0 := finite_setOf_le_of_tendsto hμs_top μ
  have hsub01 : hfin0.toFinset ⊆ hfin1.toFinset := fun k hk ↦
    hfin1.mem_toFinset.mpr (le_trans (hfin0.mem_toFinset.mp hk) (by linarith : μ ≤ μ + 1))
  rw [spectralCountLe_apply, spectralCountLe_apply, Set.ncard_eq_toFinset_card _ hfin1,
    Set.ncard_eq_toFinset_card _ hfin0, ← Nat.cast_sub (Finset.card_le_card hsub01),
    ← Finset.card_sdiff_of_subset hsub01]
  let S : ℕ → Set ℕ := fun j ↦ {k : ℕ | μ + (j : ℝ) * a ≤ μs k ∧ μs k ≤ μ + ((j : ℝ) + 1) * a}
  have hS (j : ℕ) : (S j).Finite :=
    (finite_setOf_le_of_tendsto hμs_top (μ + ((j : ℝ) + 1) * a)).subset fun _ hk ↦ hk.2
  have hcov : hfin1.toFinset \ hfin0.toFinset ⊆
      (Finset.range m).biUnion fun j ↦ (hS j).toFinset := fun k hk ↦ by
    rw [Finset.mem_sdiff, hfin1.mem_toFinset, hfin0.mem_toFinset] at hk
    have hk1 : μ < μs k := not_le.mp hk.2; have hk2 : μs k ≤ μ + 1 := hk.1
    set j : ℕ := Nat.floor ((μs k - μ) / a)
    have hj_le := Nat.floor_le (div_nonneg (by linarith : 0 ≤ μs k - μ) ha.le)
    have hj1 := Nat.lt_floor_add_one ((μs k - μ) / a)
    have hjm : j ≤ Nat.ceil (1 / a) := by
      exact_mod_cast hj_le.trans
        ((div_le_div_of_nonneg_right (by linarith) ha.le).trans (Nat.le_ceil _))
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjm),
      (hS j).mem_toFinset.mpr ⟨by have := (le_div_iff₀ ha).mp hj_le; linarith,
        by have := (div_lt_iff₀ ha).mp hj1; linarith⟩⟩
  have hSj (j : ℕ) (hj : j ∈ Finset.range m) : (((hS j).toFinset.card : ℕ) : ℝ) ≤
      (C₁ / c₀) * (1 + (m : ℝ) * a) ^ p * (1 + μ) ^ p := by
    set t : ℝ := μ + (j : ℝ) * a; have ht : 0 ≤ t := by positivity
    have hsum : (((hS j).toFinset.card : ℕ) : ℝ) * c₀ ≤ ∑' k, ρ (t - μs k) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun k hk ↦ by
        rw [(hS j).mem_toFinset] at hk
        exact hlower _ ⟨by linarith [hk.2], by linarith [hk.1]⟩).trans
        ((hbound t ht).1.sum_le_tsum _ fun _ _ ↦ hρ_nonneg _)
    have hpow : (1 + t) ^ p ≤ (1 + (m : ℝ) * a) ^ p * (1 + μ) ^ p := by
      have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith)
        (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ha.le]) p
    exact ((le_div_iff₀ hc₀).mpr <| hsum.trans <| (hbound t ht).2.trans <|
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (pow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left hpow hC₁.le)).trans_eq (by ring)
  exact ((show (((hfin1.toFinset \ hfin0.toFinset).card : ℕ) : ℝ) ≤
    ∑ j ∈ Finset.range m, (((hS j).toFinset.card : ℕ) : ℝ) by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum hSj)).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

/-- Uniform shift variation bound: from $N(\mu + 1) - N(\mu) \le M (1 + \mu)^{d - 1}$ ($d \ge 1$,
$\mu_k \ge 0$), $|N(\mu - s) - N(\mu)| \le M' (1 + |s|)^d (1 + \mu)^{d - 1}$. -/
theorem abs_spectralCountLe_sub_le_of_unit_cluster {μs : ℕ → ℝ} {M : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hμs_nonneg : ∀ k, 0 ≤ μs k) (hμs_top : Tendsto μs atTop atTop)
    (hunit : ∀ μ ≥ 0,
      (spectralCountLe μs (μ + 1) : ℝ) - (spectralCountLe μs μ : ℝ) ≤ M * (1 + μ) ^ (d - 1)) :
    ∃ M' > 0, ∀ μ ≥ 0, ∀ s : ℝ,
      |(spectralCountLe μs (μ - s) : ℝ) - (spectralCountLe μs μ : ℝ)| ≤
        M' * (1 + |s|) ^ d * (1 + μ) ^ (d - 1) := by
  let N : ℝ → ℝ := fun x ↦ (spectralCountLe μs x : ℝ)
  have hmono : Monotone N := Nat.mono_cast.comp (spectralCountLe_mono hμs_top)
  have hM : 0 ≤ M := by
    have h0 := hunit 0 le_rfl; have := hmono (by norm_num : (0 : ℝ) ≤ 0 + 1)
    simp only [add_zero, one_pow, mul_one] at h0; linarith
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      N b - N a ≤ (1 + (b - a)) * M * (1 + b) ^ (d - 1) := by
    set n : ℕ := Nat.ceil (b - a)
    have hle : N b ≤ N (a + (n : ℝ)) := hmono (by linarith [Nat.le_ceil (b - a)])
    have htele := (Finset.sum_range_sub (fun j : ℕ ↦ N (a + (j : ℝ))) n).symm
    simp only [Nat.cast_zero, add_zero] at htele
    have hsum : ∑ j ∈ Finset.range n, (N (a + ((j + 1 : ℕ) : ℝ)) - N (a + (j : ℝ))) ≤
        (n : ℝ) * (M * (1 + b) ^ (d - 1)) :=
      (Finset.sum_le_sum (g := fun _ ↦ M * (1 + b) ^ (d - 1)) fun j hj ↦ by
        have : (j : ℝ) < b - a := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
        rw [show a + ((j + 1 : ℕ) : ℝ) = (a + (j : ℝ)) + 1 by push_cast; ring]
        exact (hunit (a + (j : ℝ)) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) (d - 1))
            hM)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have := mul_le_mul_of_nonneg_right (by linarith [Nat.ceil_lt_add_one (sub_nonneg.mpr hab)] :
      (n : ℝ) ≤ 1 + (b - a)) (mul_nonneg hM (pow_nonneg (by linarith : 0 ≤ 1 + b) (d - 1)))
    linarith
  refine ⟨M + N 0 + 1, by positivity, fun μ hμ s ↦ ?_⟩
  have h1s : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  have hpow_ge : 1 + |s| ≤ (1 + |s|) ^ d := by simpa only [pow_one] using pow_le_pow_right₀ h1s hd
  have hpow_sp : (1 + |s|) * (1 + |s|) ^ (d - 1) = (1 + |s|) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hp : 0 ≤ (1 + |s|) ^ d * (1 + μ) ^ (d - 1) := by positivity
  have hN0_nn : 0 ≤ N 0 := Nat.cast_nonneg _
  change |N (μ - s) - N μ| ≤ (M + N 0 + 1) * (1 + |s|) ^ d * (1 + μ) ^ (d - 1)
  have hmain : |N (μ - s) - N μ| ≤ (M + N 0) * ((1 + |s|) ^ d * (1 + μ) ^ (d - 1)) := by
    by_cases hs : s ≤ 0
    · have habs : |s| = -s := abs_of_nonpos hs
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono (by linarith)))]
      have h3 : (1 + (μ - s)) ^ (d - 1) ≤ (1 + |s|) ^ (d - 1) * (1 + μ) ^ (d - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith [abs_nonneg s]) (d - 1)
      have hsub := hint μ (μ - s) hμ (by linarith)
      rw [show 1 + (μ - s - μ) = 1 + |s| by linarith] at hsub
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith : 0 ≤ 1 + |s|) hM)
      have h5 : (1 + |s|) * M * ((1 + |s|) ^ (d - 1) * (1 + μ) ^ (d - 1)) =
          M * ((1 + |s|) ^ d * (1 + μ) ^ (d - 1)) := by rw [← hpow_sp]; ring
      nlinarith
    · push Not at hs; have habs : |s| = s := abs_of_pos hs
      rw [abs_of_nonpos (sub_nonpos.mpr (hmono (by linarith))), neg_sub]
      have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hM)
        (pow_nonneg (by linarith : 0 ≤ 1 + μ) (d - 1))
      by_cases hms : 0 ≤ μ - s
      · have hsub := hint (μ - s) μ hms (by linarith)
        rw [show 1 + (μ - (μ - s)) = 1 + |s| by linarith] at hsub; nlinarith
      · push Not at hms
        have hN0 : N (μ - s) = 0 := by
          have hz := spectralCountLe_eq_zero_of_lt fun k ↦ lt_of_lt_of_le hms (hμs_nonneg k)
          dsimp only [N]; rw [hz, Nat.cast_zero]
        have hpg : 1 ≤ (1 + |s|) ^ d * (1 + μ) ^ (d - 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1s) (one_le_pow₀ (by linarith))
        have hsub := hint 0 μ le_rfl hμ
        have hstep1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : 1 + (μ - 0) ≤ 1 + |s|) hM)
          (pow_nonneg (by linarith : 0 ≤ 1 + μ) (d - 1))
        nlinarith
  nlinarith

/-- Mollification-to-unsmoothed comparison: $|\rho * N(\mu) - N(\mu)| \le C (1 + \mu)^{d - 1}$. -/
theorem abs_convolution_sub_spectralCountLe_le {μs : ℕ → ℝ} {ρ : ℝ → ℝ} {M : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hμs_nonneg : ∀ k, 0 ≤ μs k) (hμs_top : Tendsto μs atTop atTop)
    (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_int1 : (∫ s : ℝ, ρ s) = 1)
    (hρ_mom : Integrable (fun s : ℝ ↦ ρ s * (1 + |s|) ^ d))
    (hunit : ∀ μ ≥ 0,
      (spectralCountLe μs (μ + 1) : ℝ) - (spectralCountLe μs μ : ℝ) ≤ M * (1 + μ) ^ (d - 1)) :
    ∃ C > 0, ∀ μ ≥ 0,
      |(∫ s : ℝ, ρ s * (spectralCountLe μs (μ - s) : ℝ)) - (spectralCountLe μs μ : ℝ)| ≤
        C * (1 + μ) ^ (d - 1) := by
  obtain ⟨M', hM'_pos, hshift⟩ :=
    abs_spectralCountLe_sub_le_of_unit_cluster hd hμs_nonneg hμs_top hunit
  have hρ_meas : AEStronglyMeasurable ρ volume := by
    rw [show ρ = fun s : ℝ ↦ (ρ s * (1 + |s|) ^ d) * ((1 + |s|) ^ d)⁻¹ by
      ext s; exact (mul_inv_cancel_right₀ (pow_ne_zero d (by linarith [abs_nonneg s])) _).symm]
    exact hρ_mom.aestronglyMeasurable.mul (Continuous.inv₀ (by fun_prop) fun s ↦
      pow_ne_zero d (by linarith [abs_nonneg s])).aestronglyMeasurable
  have hρ_le (s : ℝ) : ρ s ≤ ρ s * (1 + |s|) ^ d :=
    le_mul_of_one_le_right (hρ_nonneg s) (one_le_pow₀ (by linarith [abs_nonneg s]))
  have hρ_int : Integrable ρ := hρ_mom.mono' hρ_meas
    (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hρ_nonneg s)]; exact hρ_le s)
  have hmom1 : 1 ≤ ∫ s : ℝ, ρ s * (1 + |s|) ^ d :=
    hρ_int1.symm.trans_le (integral_mono hρ_int hρ_mom hρ_le)
  refine ⟨M' * ∫ s : ℝ, ρ s * (1 + |s|) ^ d, mul_pos hM'_pos (by linarith), fun μ hμ ↦ ?_⟩
  have hrew : (fun s : ℝ ↦ ρ s * (M' * (1 + |s|) ^ d * (1 + μ) ^ (d - 1))) =
      fun s : ℝ ↦ (M' * (1 + μ) ^ (d - 1)) * (ρ s * (1 + |s|) ^ d) := by ext s; ring
  exact (abs_integral_mul_sub_le hρ_nonneg hρ_int hρ_int1
    ((Nat.mono_cast.comp (spectralCountLe_mono hμs_top)).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
    (by rw [hrew]; exact hρ_mom.const_mul _) (hshift μ hμ)).trans_eq
    (by rw [hrew, integral_const_mul]; ring)

/-- Exact Tonelli identity: $\int_{-\infty}^\mu \sum_k \rho(t - \mu_k)\,\mathrm{d}t =
\int_{\mathbb{R}} \rho(s) N(\mu - s)\,\mathrm{d}s$. -/
theorem integral_tsum_mollifier_eq_convolution {μs : ℕ → ℝ} {ρ : ℝ → ℝ}
    (hμs_top : Tendsto μs atTop atTop) (hρ_nonneg : ∀ s, 0 ≤ ρ s) (hρ_meas : Measurable ρ)
    {μ : ℝ} (hint : Integrable (fun s : ℝ ↦ ρ s * (spectralCountLe μs (μ - s) : ℝ))) :
    (∫ t in Iic μ, ∑' k : ℕ, ρ (t - μs k)) =
      ∫ s : ℝ, ρ s * (spectralCountLe μs (μ - s) : ℝ) := by
  let g : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ ENNReal.ofReal (ρ (t - μs k))
  let S : ℕ → Set ℝ := fun k ↦ {s : ℝ | μs k ≤ μ - s}
  have hmk (k : ℕ) : Measurable (g k) :=
    ENNReal.measurable_ofReal.comp (hρ_meas.comp (measurable_id.sub measurable_const))
  have hton : (∫⁻ t in Iic μ, ∑' k : ℕ, g k t) =
      ∫⁻ s : ℝ, ENNReal.ofReal (ρ s * (spectralCountLe μs (μ - s) : ℝ)) := by
    rw [lintegral_tsum fun k ↦ (hmk k).aemeasurable]
    have hsh (k : ℕ) : (∫⁻ t in Iic μ, g k t) =
        ∫⁻ s : ℝ, (S k).indicator (fun s ↦ ENNReal.ofReal (ρ s)) s := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_add_right_eq_self _ (μs k)]
      congr 1 with s; by_cases h : μs k ≤ μ - s
      · rw [indicator_of_mem (show s + μs k ∈ Iic μ by simp only [mem_Iic]; linarith),
          indicator_of_mem h]; dsimp only [g]; rw [add_sub_cancel_right]
      · rw [indicator_of_notMem (show s + μs k ∉ Iic μ by simp only [mem_Iic, not_le]; linarith),
          indicator_of_notMem h]
    simp_rw [hsh]
    rw [← lintegral_tsum (f := fun k s ↦ (S k).indicator (fun s ↦ ENNReal.ofReal (ρ s)) s)
      fun k ↦ ((ENNReal.measurable_ofReal.comp hρ_meas).indicator
        (measurableSet_le measurable_const (measurable_const.sub measurable_id))).aemeasurable]
    congr 1 with s; have hfin := finite_setOf_le_of_tendsto hμs_top (μ - s)
    rw [tsum_eq_sum (s := hfin.toFinset) fun k hk ↦
          indicator_of_notMem (show s ∉ S k from mt hfin.mem_toFinset.mpr hk) _,
      Finset.sum_congr rfl fun k hk ↦
        indicator_of_mem (show s ∈ S k from hfin.mem_toFinset.mp hk) _,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
      ← spectralCountLe_apply, mul_comm, ENNReal.ofReal_mul (hρ_nonneg s), ENNReal.ofReal_natCast]
  have hlt : (∫⁻ t in Iic μ, ∑' k : ℕ, g k t) < ⊤ := hton.trans_lt <|
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun s ↦
      mul_nonneg (hρ_nonneg s) (Nat.cast_nonneg _))).mp hint.2
  have hae := ae_lt_top (Measurable.tsum hmk) hlt.ne
  have heq : (fun t : ℝ ↦ ∑' k : ℕ, ρ (t - μs k)) =ᵐ[volume.restrict (Iic μ)]
      fun t : ℝ ↦ (∑' k : ℕ, g k t).toReal := by
    filter_upwards [hae] with t ht
    have hs : Summable (fun k : ℕ ↦ ρ (t - μs k)) := by
      simpa only [g, ENNReal.toReal_ofReal (hρ_nonneg _)] using ENNReal.summable_toReal ht.ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hρ_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ hρ_nonneg _)]
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ hρ_nonneg _)
      ((ENNReal.measurable_toReal.comp (Measurable.tsum hmk)).aestronglyMeasurable.congr heq.symm),
    lintegral_congr_ae (by
      filter_upwards [hae, heq] with t ht h; rw [h, ENNReal.ofReal_toReal ht.ne]),
    hton, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (hρ_nonneg s) (Nat.cast_nonneg _))
      hint.aestronglyMeasurable]

/-- Sharp Hörmander–Levitan Weyl remainder theorem in $\mu$: $N(\mu) - W \mu^d = O(\mu^{d - 1})$. -/
theorem spectralCountLe_weyl_remainder_of_mollified_asymptotic
    {μs : ℕ → ℝ} {d : ℕ} {R W C₀ C₁ : ℝ} (hd : 1 ≤ d) (hR : 0 < R)
    (hμs_nonneg : ∀ k, 0 ≤ μs k) (hμs_top : Tendsto μs atTop atTop)
    (hcluster : ∀ μ ≥ 0, Summable (fun k ↦ hormanderMollifierScale R (μ - μs k)) ∧
      ∑' k, hormanderMollifierScale R (μ - μs k) ≤ C₀ * (1 + μ) ^ (d - 1))
    (hasymp : ∀ μ ≥ 0,
      |(∫ s : ℝ, hormanderMollifierScale R s * (spectralCountLe μs (μ - s) : ℝ)) - W * μ ^ d| ≤
        C₁ * (1 + μ) ^ (d - 1)) :
    (fun μ : ℝ ↦ (spectralCountLe μs μ : ℝ) - W * μ ^ d) =O[atTop]
      (fun μ : ℝ ↦ μ ^ ((d : ℝ) - 1)) := by
  obtain ⟨_, _, hunit⟩ := spectralCountLe_sub_le_of_mollifier_bound hμs_top
    (hormanderMollifierScale_nonneg hR.le) (exists_pos_lower_bound_hormanderMollifierScale hR)
    hcluster
  obtain ⟨C₂, _, hcomp⟩ := abs_convolution_sub_spectralCountLe_le hd hμs_nonneg hμs_top
    (hormanderMollifierScale_nonneg hR.le) (integral_hormanderMollifierScale hR)
    (integrable_hormanderMollifierScale_mul_one_add_abs_pow hR d) hunit
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C₂ + max C₁ 0) * 2 ^ (d - 1), eventually_atTop.mpr ⟨1, fun μ hμ ↦ ?_⟩⟩
  have hμ0 : 0 ≤ μ := by linarith
  set conv := ∫ s : ℝ, hormanderMollifierScale R s * (spectralCountLe μs (μ - s) : ℝ)
  have htri : |(spectralCountLe μs μ : ℝ) - W * μ ^ d| ≤ (C₂ + max C₁ 0) * (1 + μ) ^ (d - 1) := by
    have habs := abs_add_le (-(conv - (spectralCountLe μs μ : ℝ))) (conv - W * μ ^ d)
    rw [abs_neg] at habs
    have := mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity : 0 ≤ (1 + μ) ^ (d - 1))
    rw [show (spectralCountLe μs μ : ℝ) - W * μ ^ d =
      -(conv - (spectralCountLe μs μ : ℝ)) + (conv - W * μ ^ d) by ring]
    linarith [hcomp μ hμ0, hasymp μ hμ0]
  have h1μ : (1 + μ) ^ (d - 1) ≤ 2 ^ (d - 1) * μ ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hμ0 _),
    show μ ^ ((d : ℝ) - 1) = μ ^ (d - 1) by rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]]
  nlinarith [le_max_right C₁ 0]

/-- Sharp Hörmander–Levitan Weyl remainder theorem in $\lambda$:
$N(\lambda) - W \lambda^{d/2} = O(\lambda^{(d - 1)/2})$. -/
theorem eigenvalueCountingLe_weyl_remainder_of_cosine_tauberian
    {ev : ℕ → ℝ} {d : ℕ} {R W C₀ C₁ : ℝ} (hd : 1 ≤ d) (hR : 0 < R)
    (hev_nonneg : ∀ k, 0 ≤ ev k) (hev_top : Tendsto ev atTop atTop)
    (hcluster : ∀ μ ≥ 0, Summable (fun k ↦ hormanderMollifierScale R (μ - Real.sqrt (ev k))) ∧
      ∑' k, hormanderMollifierScale R (μ - Real.sqrt (ev k)) ≤ C₀ * (1 + μ) ^ (d - 1))
    (hasymp : ∀ μ ≥ 0, |(∫ s : ℝ, hormanderMollifierScale R s *
        (spectralCountLe (fun k ↦ Real.sqrt (ev k)) (μ - s) : ℝ)) - W * μ ^ d| ≤
      C₁ * (1 + μ) ^ (d - 1)) :
    (fun lam : ℝ ↦ (spectralCountLe ev lam : ℝ) - W * lam ^ ((d : ℝ) / 2)) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (((d : ℝ) - 1) / 2)) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max 0 (b ^ 2), fun x hx ↦ (le_abs_self b).trans (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hx))⟩
  refine ((spectralCountLe_weyl_remainder_of_mollified_asymptotic hd hR
    (fun k ↦ Real.sqrt_nonneg (ev k)) (hsqrt_top.comp hev_top) hcluster hasymp).comp_tendsto
      hsqrt_top).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    dsimp only [Function.comp_apply]; rw [spectralCountLe_sqrt_eq hev_nonneg hlam,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam, one_div, inv_mul_eq_div]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam, one_div, inv_mul_eq_div]

/-! ### Unconditional Sharpness and Non-Vacuity Witnesses -/

/-- Unconditional 1D quadratic spectrum witness: $\lambda_k = (k + 1)^2$ satisfies all hypotheses
with $d = 1, W = 1$, giving $N(\lambda) - \lambda^{1/2} = O(1)$. -/
theorem hormanderTauberian_1d_quadratic_witness :
    (fun lam : ℝ ↦
      (spectralCountLe (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) lam : ℝ) - 1 * lam ^ ((1 : ℝ) / 2))
      =O[atTop] (fun lam : ℝ ↦ lam ^ (((1 : ℝ) - 1) / 2)) := by
  let u : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) ^ (2 : ℕ))⁻¹; let ρ₁ := hormanderMollifierScale 1
  have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨Nat.ceil (max b 0), fun k hk ↦ by
      have : max b 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      linarith [le_max_left b 0]⟩
  have hsq_pt (k : ℕ) : Real.sqrt (((k : ℝ) + 1) ^ 2) = (k : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hcnt (x : ℝ) (hx : 0 ≤ x) : spectralCountLe (fun k : ℕ ↦ (k : ℝ) + 1) x = Nat.floor x := by
    have hset : {k : ℕ | (k : ℝ) + 1 ≤ x} = Set.Iio (Nat.floor x) := by
      ext k; simp only [Set.mem_ofPred_eq, mem_Iio, ← Nat.cast_succ, ← Nat.le_floor_iff hx,
        Nat.succ_le_iff]
    rw [spectralCountLe_apply, hset, Set.ncard_eq_toFinset_card _ (Set.finite_Iio _),
      show (Set.finite_Iio (Nat.floor x)).toFinset = Finset.range (Nat.floor x) by ext; simp,
      Finset.card_range]
  obtain ⟨C, hC_pos, hC⟩ := hormanderMollifier_decay 2
  have hsu : Summable u := by
    simpa only [u, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
  have hinv {x : ℝ} {n : ℕ} (h1 : (n : ℝ) + 1 ≤ 1 + |x|) : ρ₁ x ≤ C * u n := by
    dsimp only [ρ₁, u]; rw [hormanderMollifierScale_apply, one_mul, one_mul]
    refine (hC x).trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [abs_nonneg x]),
      Real.rpow_natCast]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)
  have hcl (μ : ℝ) (hμ : 0 ≤ μ) : Summable (fun k : ℕ ↦ ρ₁ (μ - Real.sqrt (((k : ℝ) + 1) ^ 2))) ∧
      ∑' k : ℕ, ρ₁ (μ - Real.sqrt (((k : ℝ) + 1) ^ 2)) ≤
        (2 * C * ∑' n, u n) * (1 + μ) ^ (1 - 1) := by
    simp_rw [hsq_pt]; set m : ℕ := Nat.floor μ
    have hm := Nat.floor_le hμ; have hμlt := Nat.lt_floor_add_one μ
    have htl (n : ℕ) : ρ₁ (μ - (((n + m : ℕ) : ℝ) + 1)) ≤ C * u n := hinv (by
      rw [abs_of_neg (show μ - (((n + m : ℕ) : ℝ) + 1) < 0 by push_cast; linarith)]
      push_cast; linarith)
    have hst := Summable.of_nonneg_of_le (fun _ ↦ hormanderMollifierScale_nonneg zero_le_one _)
      htl (hsu.mul_left C)
    have hsa : Summable (fun k : ℕ ↦ ρ₁ (μ - ((k : ℝ) + 1))) := (summable_nat_add_iff m).mp hst
    refine ⟨hsa, ?_⟩; simp only [Nat.sub_self, pow_zero, mul_one]
    rw [← Summable.sum_add_tsum_nat_add m hsa]
    have hhd : ∑ k ∈ Finset.range m, ρ₁ (μ - ((k : ℝ) + 1)) ≤ C * ∑' n, u n :=
      (Finset.sum_le_sum fun k hk ↦ hinv (by
        have hkm : k < m := Finset.mem_range.mp hk
        have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
        rw [abs_of_nonneg (by linarith), Nat.cast_sub (Nat.le_sub_one_of_lt hkm),
          Nat.cast_sub (Nat.one_le_of_lt hkm), Nat.cast_one]; linarith)).trans <|
      (by rw [← Finset.mul_sum, Finset.sum_range_reflect u m] :
        ∑ k ∈ Finset.range m, C * u (m - 1 - k) = C * ∑ n ∈ Finset.range m, u n).trans_le
        (mul_le_mul_of_nonneg_left (hsu.sum_le_tsum _ fun _ _ ↦ by positivity) hC_pos.le)
    have htail := hst.tsum_le_tsum htl (hsu.mul_left C); rw [tsum_mul_left] at htail; linarith
  have hasymp (μ : ℝ) (hμ : 0 ≤ μ) : |(∫ s : ℝ, ρ₁ s *
        (spectralCountLe (fun k : ℕ ↦ Real.sqrt (((k : ℝ) + 1) ^ 2)) (μ - s) : ℝ)) - 1 * μ ^ 1| ≤
      (∫ s : ℝ, hormanderMollifier s * (1 + |s|) ^ 1) * (1 + μ) ^ (1 - 1) := by
    dsimp only [ρ₁]; simp_rw [hsq_pt, hormanderMollifierScale_apply, one_mul, pow_one,
      Nat.sub_self, pow_zero, mul_one]
    have hmom := integrable_hormanderMollifier_mul_one_add_abs_pow 1; simp only [pow_one] at hmom
    exact abs_integral_mul_sub_le hormanderMollifier_nonneg integrable_hormanderMollifier
      integral_hormanderMollifier ((Nat.mono_cast.comp (spectralCountLe_mono hlin)).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable hmom fun s ↦ by
      by_cases hms : 0 ≤ μ - s
      · rw [hcnt (μ - s) hms, abs_le]
        exact ⟨by linarith [Nat.lt_floor_add_one (μ - s), le_abs_self s],
          by linarith [Nat.floor_le hms, neg_abs_le s]⟩
      · push Not at hms
        rw [spectralCountLe_eq_zero_of_lt fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k],
          Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hμ]; linarith [le_abs_self s]
  simpa only [Nat.cast_one] using eigenvalueCountingLe_weyl_remainder_of_cosine_tauberian (d := 1)
    le_rfl zero_lt_one (fun _ ↦ sq_nonneg _)
    (tendsto_atTop_mono (fun k ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hlin) hcl hasymp

/-- Witness for `hormanderMollifier`: positivity, evenness, unit mass, and compact support. -/
theorem hormanderMollifier_positive_and_compact_support_witness :
    0 < hormanderMollifier 0 ∧ hormanderMollifier (-1) = hormanderMollifier 1 ∧
      (∫ s : ℝ, hormanderMollifier s) = 1 ∧ ∀ u : ℝ, 1 ≤ |u| → hormanderSymbol u = 0 :=
  ⟨hormanderMollifier_zero_pos, hormanderMollifier_even 1, integral_hormanderMollifier,
    fun _ hu ↦ hormanderSymbol_eq_zero_of_one_le_abs hu⟩

end MeasureTheory
