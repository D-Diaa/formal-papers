module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Real Local Zeta Integrals, Euler Factors, and Shared Archimedean Helpers

This module develops Tate's local archimedean zeta theory for the real place `ℝ` and the complex
place `ℂ` on canonical Mathlib Schwartz spaces `𝓢(ℝ, ℂ)` and `𝓢(ℂ, ℂ)`.

## Main declarations

- **Real place (`F_v = ℝ`)**: `realEulerFactor`, `realLocalEpsilon`, `realLocalRho`,
  `realZetaIntegral`, `realZetaIntegral_eq_full_integral`, `analyticOnNhd_realZetaIntegral_re_pos`,
  `exists_strip_schwartz_realZetaIntegral`, `realGaussianEven`, `realGaussianOdd`,
  `fourier_realGaussianEven`, `fourier_realGaussianOdd`, `realZetaIntegral_gaussian_even`,
  `realZetaIntegral_gaussian_odd`, `realZetaIntegral_mul_fourier_eq`,
  `realZetaIntegral_div_euler_eq_functional_eq`, `realZetaIntegral_eq_rho_mul_fourier`,
  `realZetaDivEuler`, `differentiable_realZetaDivEuler`, `realZetaDivEuler_eq_div_of_re_pos`,
  `realZetaDivEuler_functional_eq`.
-/

public section

noncomputable section

open Filter Asymptotics Set Real Complex MeasureTheory SchwartzMap
open scoped Topology FourierTransform ContDiff RealInnerProductSpace LineDeriv Pointwise

namespace IdelicZeta

/-! ### Shared Analytic Helpers: 1D Schwartz Mellin Strip Theory, Gluing, and Tate Fubini -/

private lemma schwartz_isBigO_atTop (g : 𝓢(ℝ, ℂ)) (M : ℝ) :
    (g : ℝ → ℂ) =O[atTop] fun t : ℝ ↦ t ^ (-M) := by
  let m : ℕ := ⌈max M 0⌉₊
  refine Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℝ m 0 g) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsem : ‖t‖ ^ m * ‖g t‖ ≤ SchwartzMap.seminorm ℝ m 0 g := by
    simpa [norm_iteratedFDeriv_zero] using g.le_seminorm ℝ m 0 t
  rw [Real.norm_of_nonneg (rpow_nonneg ht0.le _), Real.rpow_neg ht0.le,
    le_mul_inv_iff₀ (rpow_pos_of_pos ht0 M)]
  calc ‖g t‖ * t ^ M ≤ ‖g t‖ * t ^ (m : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht ((le_max_left M 0).trans (Nat.le_ceil _)))
        (norm_nonneg _)
    _ = ‖t‖ ^ m * ‖g t‖ := by rw [Real.rpow_natCast, Real.norm_of_nonneg ht0.le, mul_comm]
    _ ≤ _ := hsem

private lemma schwartz_isBigO_nhdsGT_zero (g : 𝓢(ℝ, ℂ)) :
    (g : ℝ → ℂ) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
  Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℝ 0 0 g)
    (.of_forall fun t ↦ by simpa using g.norm_le_seminorm ℝ t)

private lemma schwartz_mellinConvergent (g : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (g : ℝ → ℂ) s :=
  mellinConvergent_of_isBigO_rpow (g.continuous.locallyIntegrable.locallyIntegrableOn _)
    (schwartz_isBigO_atTop g (s.re + 1)) (lt_add_one s.re) (schwartz_isBigO_nhdsGT_zero g) hs

/-- The Mellin transform of a 1D Schwartz function is analytic on `{s | 0 < s.re}`. -/
theorem schwartz_analyticOnNhd_mellin (g : 𝓢(ℝ, ℂ)) :
    AnalyticOnNhd ℂ (mellin (g : ℝ → ℂ)) {s : ℂ | 0 < s.re} := fun s hs ↦
  analyticOnNhd_mellin_verticalStrip (g.continuous.locallyIntegrable.locallyIntegrableOn _)
    (schwartz_isBigO_atTop g (s.re + 1)) (schwartz_isBigO_nhdsGT_zero g) s ⟨hs, lt_add_one s.re⟩

private lemma schwartz_iteratedDeriv_mellin (g : 𝓢(ℝ, ℂ)) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv k (mellin (g : ℝ → ℂ)) s = mellin (fun t : ℝ ↦ (Real.log t) ^ k • g t) s :=
  iteratedDeriv_mellin_of_isBigO_rpow (g.continuous.locallyIntegrable.locallyIntegrableOn _)
    (schwartz_isBigO_atTop g (s.re + 1)) (schwartz_isBigO_nhdsGT_zero g) k ⟨hs, lt_add_one s.re⟩

private lemma ae_eq_univ_Iio_union_Ioi : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
  have heq : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) = ({0} : Set ℝ)ᶜ := by
    ext x; simp
  rw [heq, ae_eq_univ, compl_compl]; exact volume_singleton

private lemma integrable_abs_pow_mul_exp_neg_abs (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ |u| ^ k * Real.exp (-c * |u|)) := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u)) * (c * u) ^ ((k + 1 : ℝ) - 1))
      (Ioi 0) := by
    simpa [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ ((k + 1 : ℝ) - 1)) 0 hc).2
      (by simpa using Real.GammaIntegral_convergent (s := (k + 1 : ℝ)) (by positivity))
  have hpos : IntegrableOn (fun u : ℝ ↦ |u| ^ k * Real.exp (-c * |u|)) (Ioi 0) :=
    IntegrableOn.congr_fun (hcomp.div_const (c ^ k)) (fun u (hu : 0 < u) ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_pow, abs_of_pos hu, neg_mul]
      field_simp [pow_ne_zero k hc.ne']) measurableSet_Ioi
  have hneg : IntegrableOn (fun u : ℝ ↦ |u| ^ k * Real.exp (-c * |u|)) (Iio 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ |-u| ^ k * Real.exp (-c * |-u|)) (Iio 0) := by
      rw [← show -(Ioi (0 : ℝ)) = Iio 0 by ext x; simp]; exact IntegrableOn.comp_neg hpos
    exact h1.congr_fun (fun u _ ↦ by simp [abs_neg]) measurableSet_Iio
  exact integrableOn_univ.1 ((hneg.union hpos).congr_set_ae ae_eq_univ_Iio_union_Ioi.symm)

private def logPullbackTerm (g : 𝓢(ℝ, ℂ)) (k : ℕ) (σ u : ℝ) : ℂ :=
  ((u : ℂ) ^ k * (Real.exp (-σ * u) : ℂ)) * g (Real.exp (-u))

private lemma contDiff_logPullbackTerm (g : 𝓢(ℝ, ℂ)) (k : ℕ) (σ : ℝ) :
    ContDiff ℝ ∞ (logPullbackTerm g k σ) :=
  ((Complex.ofRealCLM.contDiff.pow k).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).mul
    ((g.smooth (⊤ : ℕ∞)).comp (Real.contDiff_exp.comp contDiff_neg))

private lemma hasDerivAt_ofReal_pow (k : ℕ) (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (w : ℂ) ^ k) ((k : ℂ) * (v : ℂ) ^ (k - 1)) v := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_pow k v)

private lemma hasDerivAt_logPullbackTerm_tail (g : 𝓢(ℝ, ℂ)) (σ v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (Real.exp (-σ * w) : ℂ) * g (Real.exp (-w)))
      (((-σ : ℝ) : ℂ) * ((Real.exp (-σ * v) : ℂ) * g (Real.exp (-v))) -
        (Real.exp (-(σ + 1) * v) : ℂ) * SchwartzMap.derivCLM ℂ ℂ g (Real.exp (-v))) v := by
  have hd1_r : HasDerivAt (fun w : ℝ ↦ Real.exp (-σ * w)) (Real.exp (-σ * v) * (-σ)) v := by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul (-σ)).exp
  have hd1 : HasDerivAt (fun w : ℝ ↦ (Real.exp (-σ * w) : ℂ))
      ((Real.exp (-σ * v) * (-σ) : ℝ) : ℂ) v :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hd1_r
  have hd2 : HasDerivAt (fun w : ℝ ↦ g (Real.exp (-w)))
      ((-Real.exp (-v) : ℝ) • deriv (g : ℝ → ℂ) (Real.exp (-v))) v :=
    (g.hasDerivAt (Real.exp (-v))).scomp v (by simpa using (hasDerivAt_id' v).neg.exp)
  have hexp : (Real.exp (-σ * v) : ℂ) * (Real.exp (-v) : ℂ) = (Real.exp (-(σ + 1) * v) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hg' : deriv (g : ℝ → ℂ) (Real.exp (-v)) = SchwartzMap.derivCLM ℂ ℂ g (Real.exp (-v)) := rfl
  convert hd1.mul hd2 using 1
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_neg, hg']
  linear_combination (SchwartzMap.derivCLM ℂ ℂ g (Real.exp (-v))) * hexp

private lemma exists_integrable_bound_iteratedDeriv_logPullback (n : ℕ) :
    ∀ (g : 𝓢(ℝ, ℂ)) (k : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ Φ : ℝ → ℝ, Integrable Φ ∧ ∀ σ ∈ Icc a b, ∀ u : ℝ,
        ‖iteratedDeriv n (logPullbackTerm g k σ) u‖ ≤ Φ u := by
  induction n with
  | zero =>
    intro g k a b ha _
    let m : ℕ := ⌈b⌉₊ + 1
    have hmb : b + 1 ≤ (m : ℝ) := by push_cast [m]; linarith [Nat.le_ceil b]
    let c : ℝ := min a 1
    let M : ℝ := max (SchwartzMap.seminorm ℝ 0 0 g) (SchwartzMap.seminorm ℝ m 0 g)
    refine ⟨fun u ↦ M * (|u| ^ k * Real.exp (-c * |u|)),
      (integrable_abs_pow_mul_exp_neg_abs k (lt_min ha zero_lt_one)).const_mul M, fun σ hσ u ↦ ?_⟩
    rw [iteratedDeriv_zero, logPullbackTerm, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbound : Real.exp (-σ * u) * ‖g (Real.exp (-u))‖ ≤ M * Real.exp (-c * |u|) := by
      rcases le_or_gt 0 u with hu | hu
      · have hexp : Real.exp (-σ * u) ≤ Real.exp (-c * |u|) := by
          rw [abs_of_nonneg hu]; exact Real.exp_le_exp.2 (by nlinarith [min_le_left a 1, hσ.1])
        calc Real.exp (-σ * u) * ‖g (Real.exp (-u))‖
            ≤ Real.exp (-c * |u|) * M := mul_le_mul hexp
              ((g.norm_le_seminorm ℝ _).trans (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le
          _ = M * Real.exp (-c * |u|) := mul_comm _ _
      · have hsem0 : (Real.exp (-u)) ^ m * ‖g (Real.exp (-u))‖ ≤ SchwartzMap.seminorm ℝ m 0 g := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le] using
            g.le_seminorm ℝ m 0 (Real.exp (-u))
        have hsem : (Real.exp (-u)) ^ m * ‖g (Real.exp (-u))‖ ≤ M :=
          hsem0.trans (le_max_right _ _)
        have hpow : (Real.exp (-u)) ^ m = Real.exp (-(m : ℝ) * u) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hexp : Real.exp ((m - σ) * u) ≤ Real.exp (-c * |u|) := by
          rw [abs_of_neg hu]; exact Real.exp_le_exp.2 (by nlinarith [min_le_right a 1, hσ.2, hmb])
        calc Real.exp (-σ * u) * ‖g (Real.exp (-u))‖
            = Real.exp ((m - σ) * u) * ((Real.exp (-u)) ^ m * ‖g (Real.exp (-u))‖) := by
              rw [hpow, ← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (-c * |u|) * M := mul_le_mul hexp hsem (by positivity) (Real.exp_pos _).le
          _ = M * Real.exp (-c * |u|) := mul_comm _ _
    calc |u| ^ k * Real.exp (-σ * u) * ‖g (Real.exp (-u))‖
        = |u| ^ k * (Real.exp (-σ * u) * ‖g (Real.exp (-u))‖) := mul_assoc _ _ _
      _ ≤ |u| ^ k * (M * Real.exp (-c * |u|)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = M * (|u| ^ k * Real.exp (-c * |u|)) := by ring
  | succ n ih =>
    intro g k a b ha hab
    let g' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ g
    obtain ⟨Φ₀, hΦ₀_int, hΦ₀⟩ := ih g (k - 1) ha hab
    obtain ⟨Φ₁, hΦ₁_int, hΦ₁⟩ := ih g k ha hab
    obtain ⟨Φ₂, hΦ₂_int, hΦ₂⟩ := ih g' k (by linarith : 0 < a + 1) (by linarith : a + 1 ≤ b + 1)
    refine ⟨fun u ↦ (k : ℝ) * Φ₀ u + b * Φ₁ u + Φ₂ u,
      ((hΦ₀_int.const_mul _).add (hΦ₁_int.const_mul b)).add hΦ₂_int, fun σ hσ u ↦ ?_⟩
    have hderiv : deriv (logPullbackTerm g k σ) = fun v ↦
        ((k : ℂ) * logPullbackTerm g (k - 1) σ v + ((-σ : ℝ) : ℂ) * logPullbackTerm g k σ v) -
          logPullbackTerm g' k (σ + 1) v := by
      ext v
      have hfun : logPullbackTerm g k σ = (fun w : ℝ ↦ (w : ℂ) ^ k) *
          (fun w : ℝ ↦ (Real.exp (-σ * w) : ℂ) * g (Real.exp (-w))) := by
        ext w; simp [logPullbackTerm, mul_assoc]
      rw [hfun, ((hasDerivAt_ofReal_pow k v).mul (hasDerivAt_logPullbackTerm_tail g σ v)).deriv]
      simp only [logPullbackTerm, Pi.mul_apply, g']; ring
    have hcd0 : ContDiff ℝ ∞ (fun v ↦ (k : ℂ) * logPullbackTerm g (k - 1) σ v) :=
      contDiff_const.mul (contDiff_logPullbackTerm g (k - 1) σ)
    have hcd1 : ContDiff ℝ ∞ (fun v ↦ ((-σ : ℝ) : ℂ) * logPullbackTerm g k σ v) :=
      contDiff_const.mul (contDiff_logPullbackTerm g k σ)
    rw [iteratedDeriv_succ', hderiv,
      iteratedDeriv_fun_sub ((hcd0.add hcd1).contDiffAt.of_le (by simp))
        ((contDiff_logPullbackTerm g' k (σ + 1)).contDiffAt.of_le (by simp)),
      iteratedDeriv_fun_add (hcd0.contDiffAt.of_le (by simp)) (hcd1.contDiffAt.of_le (by simp)),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have habs : |σ| ≤ b := by rw [abs_of_nonneg (ha.le.trans hσ.1)]; exact hσ.2
    calc ‖_‖ ≤ ‖(k : ℂ) * iteratedDeriv n (logPullbackTerm g (k - 1) σ) u‖ +
          ‖((-σ : ℝ) : ℂ) * iteratedDeriv n (logPullbackTerm g k σ) u‖ +
          ‖iteratedDeriv n (logPullbackTerm g' k (σ + 1)) u‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = (k : ℝ) * ‖iteratedDeriv n (logPullbackTerm g (k - 1) σ) u‖ +
          |σ| * ‖iteratedDeriv n (logPullbackTerm g k σ) u‖ +
          ‖iteratedDeriv n (logPullbackTerm g' k (σ + 1)) u‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            abs_neg]
      _ ≤ (k : ℝ) * Φ₀ u + b * Φ₁ u + Φ₂ u := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hΦ₀ σ hσ u) (Nat.cast_nonneg _))
          (mul_le_mul habs (hΦ₁ σ hσ u) (norm_nonneg _) (ha.le.trans hab)))
          (hΦ₂ (σ + 1) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ u)

/-- Uniform vertical Schwartz decay on bounded positive strips for the Mellin transform of
`g : 𝓢(ℝ, ℂ)`. -/
theorem exists_strip_schwartz_mellin (g : 𝓢(ℝ, ℂ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (mellin (g : ℝ → ℂ)) (σ + t * I)‖ ≤ C := by
  have hΦ : ∀ n ≤ N, ∃ Φ : ℝ → ℝ, Integrable Φ ∧ ∀ σ ∈ Icc a b, ∀ u : ℝ,
      ‖iteratedDeriv n (logPullbackTerm g k σ) u‖ ≤ Φ u :=
    fun n _ ↦ exists_integrable_bound_iteratedDeriv_logPullback n g k ha hab
  obtain ⟨Φ₀, hΦ₀_int, hΦ₀⟩ := hΦ 0 (Nat.zero_le N)
  obtain ⟨ΦN, hΦN_int, hΦN⟩ := hΦ N le_rfl
  have hΦ₀_nn : 0 ≤ ∫ u, Φ₀ u :=
    integral_nonneg fun u ↦ (norm_nonneg _).trans (hΦ₀ a ⟨le_rfl, hab⟩ u)
  have hΦN_nn : 0 ≤ ∫ u, ΦN u :=
    integral_nonneg fun u ↦ (norm_nonneg _).trans (hΦN a ⟨le_rfl, hab⟩ u)
  refine ⟨2 ^ N * ((∫ u, Φ₀ u) + (∫ u, ΦN u)), by positivity, fun σ hσ t ↦ ?_⟩
  let H : ℝ → ℂ := fun v ↦ (-1 : ℂ) ^ k * logPullbackTerm g k σ v
  have hpull : mellinLogPullback σ (fun x : ℝ ↦ (Real.log x) ^ k • g x) = H := by
    ext v; simp only [mellinLogPullback_apply, H, logPullbackTerm, Real.log_exp, Complex.real_smul,
      Complex.ofReal_pow, Complex.ofReal_neg]
    rw [neg_eq_neg_one_mul (v : ℂ), mul_pow]; ring
  have hderiv : iteratedDeriv k (mellin (g : ℝ → ℂ)) (σ + t * I) = 𝓕 H (t / (2 * π)) := by
    rw [schwartz_iteratedDeriv_mellin g k (by simp [lt_of_lt_of_le ha hσ.1]),
      mellin_eq_fourier_mellinLogPullback]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hpull]
  have hH_cd : ContDiff ℝ N H :=
    (contDiff_const.mul (contDiff_logPullbackTerm g k σ)).of_le (by simp)
  have hH_norm : ∀ n u, ‖iteratedFDeriv ℝ n H u‖ = ‖iteratedDeriv n (logPullbackTerm g k σ) u‖ := by
    intro n u
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      show iteratedDeriv n H u = (-1 : ℂ) ^ k * iteratedDeriv n (logPullbackTerm g k σ) u from
        iteratedDeriv_const_mul_field ((-1 : ℂ) ^ k) (logPullbackTerm g k σ),
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hH_int : ∀ n ≤ N, Integrable (iteratedFDeriv ℝ n H) := fun n hn ↦ by
    obtain ⟨Φn, hΦn_int, hΦn⟩ := hΦ n hn
    exact hΦn_int.mono' ((hH_cd.continuous_iteratedFDeriv (mod_cast hn)).aestronglyMeasurable)
      (.of_forall fun u ↦ (hH_norm n u).le.trans (hΦn σ hσ u))
  have hbound0 : ‖𝓕 H (t / (2 * π))‖ ≤ ∫ u, Φ₀ u :=
    (Real.norm_fourier_le_integral_norm H _).trans <|
      (integral_congr_ae (.of_forall fun u ↦ by
        simpa [norm_iteratedFDeriv_zero] using hH_norm 0 u)).trans_le <|
      integral_mono ((hH_int 0 (Nat.zero_le N)).norm.congr (.of_forall fun u ↦ hH_norm 0 u))
        hΦ₀_int (fun u ↦ hΦ₀ σ hσ u)
  have hboundN : |t| ^ N * ‖𝓕 H (t / (2 * π))‖ ≤ ∫ u, ΦN u := by
    have h1 := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
      (fun n hn ↦ hH_cd.differentiable_iteratedFDeriv (by exact_mod_cast hn)) hH_int
      (t / (2 * π))
    rw [show 2 * π * ‖t / (2 * π)‖ = |t| by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos,
        mul_div_cancel₀ _ Real.two_pi_pos.ne']] at h1
    exact h1.trans <| (integral_congr_ae (.of_forall fun u ↦ hH_norm N u)).trans_le <|
      integral_mono ((hH_int N le_rfl).norm.congr (.of_forall fun u ↦ hH_norm N u))
        hΦN_int (fun u ↦ hΦN σ hσ u)
  have hpow_le : (1 + |t|) ^ N ≤ 2 ^ N * (1 + |t| ^ N) := by
    rcases le_total |t| 1 with ht | ht
    · calc (1 + |t|) ^ N ≤ (1 + 1) ^ N := by gcongr
        _ = 2 ^ N * 1 := by ring
        _ ≤ 2 ^ N * (1 + |t| ^ N) := mul_le_mul_of_nonneg_left
            (by linarith [pow_nonneg (abs_nonneg t) N]) (by positivity)
    · calc (1 + |t|) ^ N ≤ (|t| + |t|) ^ N := by gcongr
        _ = 2 ^ N * |t| ^ N := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ N * (1 + |t| ^ N) := by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) N]
  rw [hderiv]
  calc (1 + |t|) ^ N * ‖𝓕 H (t / (2 * π))‖
      ≤ 2 ^ N * (1 + |t| ^ N) * ‖𝓕 H (t / (2 * π))‖ :=
        mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
    _ = 2 ^ N * (‖𝓕 H (t / (2 * π))‖ + |t| ^ N * ‖𝓕 H (t / (2 * π))‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hbound0 hboundN) (by positivity)

/-- Gluing lemma for a piecewise holomorphic function agreeing with its reflection on
`0 < Re s < 1`. -/
theorem differentiable_piecewise_re_pos {h₁ h₂ : ℂ → ℂ} {c : ℂ}
    (hh₁ : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ h₁ s)
    (hh₂ : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ h₂ s)
    (hfe : ∀ z : ℂ, 0 < z.re → z.re < 1 → h₁ z = c * h₂ (1 - z)) :
    Differentiable ℂ (fun s ↦ if 0 < s.re then h₁ s else c * h₂ (1 - s)) := by
  intro s
  rcases lt_or_ge 0 s.re with hs | hs
  · refine (hh₁ s hs).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    simp [hz]
  · refine ((differentiableAt_const c).mul ((hh₂ (1 - s) (by simp; linarith)).comp s
      ((differentiableAt_const 1).sub differentiableAt_id))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show s.re < 1 by linarith)] with z hz
    by_cases h0 : 0 < z.re
    · simp [h0, hfe z h0 hz]
    · simp [h0]

/-- Abstract Tate Fubini pairing identity for local zeta integrals over archimedean fields. -/
theorem tate_fubini_pairing {K : Type*} [NontriviallyNormedField K] [MeasurableSpace K]
    [BorelSpace K] [SecondCountableTopology K] {μ : Measure K} [SFinite μ] {d : ℕ}
    (hae_ne : ∀ᵐ x : K ∂μ, x ≠ 0)
    (hcov : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : K → E} (x : K), x ≠ 0 →
      ∫ u : K, H (x * u) ∂μ = ((‖x‖ ^ d)⁻¹ : ℝ) • ∫ y : K, H y ∂μ)
    (hcomp_int : ∀ {H : K → ℝ} {x : K}, x ≠ 0 → Integrable H μ →
      Integrable (fun u : K ↦ H (x * u)) μ)
    {F G χ χ' : K → ℂ} {s : ℂ} (hFc : Continuous F) (hGc : Continuous G) (hχ'm : Measurable χ')
    (hnorm_χ : ∀ x : K, x ≠ 0 → ‖χ x‖ = 1) (hnorm_χ' : ∀ x : K, x ≠ 0 → ‖χ' x‖ = 1)
    (hmul_χ : ∀ x u : K, x ≠ 0 → u ≠ 0 → χ x * χ' (x * u) = χ' u)
    (hF_int : Integrable (fun x : K ↦ F x * χ x * ((‖x‖ : ℂ) ^ ((d : ℂ) * s - (d : ℂ)))) μ)
    (hG_int : Integrable (fun y : K ↦ G y * χ' y * ((‖y‖ : ℂ) ^ (-(d : ℂ) * s))) μ) :
    (∫ x : K, F x * χ x * ((‖x‖ : ℂ) ^ ((d : ℂ) * s - (d : ℂ))) ∂μ) *
        (∫ y : K, G y * χ' y * ((‖y‖ : ℂ) ^ (-(d : ℂ) * s)) ∂μ) =
      ∫ u : K, χ' u * ((‖u‖ : ℂ) ^ (-(d : ℂ) * s)) * (∫ x : K, F x * G (x * u) ∂μ) ∂μ := by
  let M : K → K → ℂ := fun x u ↦ F x * G (x * u) * χ' u * ((‖u‖ : ℂ) ^ (-(d : ℂ) * s))
  have hM_meas : AEStronglyMeasurable (Function.uncurry M) (μ.prod μ) :=
    ((((hFc.comp continuous_fst).measurable.mul
      (hGc.comp (continuous_fst.mul continuous_snd)).measurable).mul (hχ'm.comp measurable_snd)).mul
      ((Complex.continuous_ofReal.measurable.comp
        (continuous_norm.measurable.comp measurable_snd)).pow_const _)).aestronglyMeasurable
  have hG_norm : Integrable (fun y : K ↦ ‖G y‖ * ‖y‖ ^ (-(d : ℝ) * s.re)) μ :=
    hG_int.norm.congr (hae_ne.mono fun y hy ↦ by
      dsimp only; rw [norm_mul, norm_mul, hnorm_χ' y hy, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hy)]; simp)
  have hF_norm : Integrable (fun x : K ↦ ‖F x‖ * ‖x‖ ^ ((d : ℝ) * s.re - (d : ℝ))) μ :=
    hF_int.norm.congr (hae_ne.mono fun x hx ↦ by
      dsimp only; rw [norm_mul, norm_mul, hnorm_χ x hx, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hx)]; simp)
  have hMx_meas : ∀ x : K, AEStronglyMeasurable (M x) μ := fun x ↦
    (((measurable_const.mul (hGc.comp (continuous_const.mul continuous_id)).measurable).mul
      hχ'm).mul ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).pow_const
        _)).aestronglyMeasurable
  have hMx_norm_ae : ∀ x : K, x ≠ 0 → (fun u : K ↦ ‖M x u‖) =ᵐ[μ] fun u : K ↦
      (‖F x‖ * ‖x‖ ^ ((d : ℝ) * s.re)) * (‖G (x * u)‖ * ‖x * u‖ ^ (-(d : ℝ) * s.re)) := fun x hx ↦
    hae_ne.mono fun u hu ↦ by
      dsimp only [M]; rw [norm_mul, norm_mul, norm_mul, hnorm_χ' u hu, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 hu), norm_mul,
        Real.mul_rpow (norm_nonneg x) (norm_nonneg u),
        show (-(d : ℂ) * s).re = -(d : ℝ) * s.re by simp]
      have hcancel : ‖x‖ ^ ((d : ℝ) * s.re) * ‖x‖ ^ (-(d : ℝ) * s.re) = 1 := by
        rw [← Real.rpow_add (norm_pos_iff.2 hx),
          show (d : ℝ) * s.re + -(d : ℝ) * s.re = 0 by ring, Real.rpow_zero]
      linear_combination -‖F x‖ * ‖G (x * u)‖ * ‖u‖ ^ (-(d : ℝ) * s.re) * hcancel
  have hM_prod_int : Integrable (Function.uncurry M) (μ.prod μ) := by
    rw [integrable_prod_iff hM_meas]
    refine ⟨hae_ne.mono fun x hx ↦ (integrable_norm_iff (hMx_meas x)).1
      (((hcomp_int hx hG_norm).const_mul _).congr (hMx_norm_ae x hx).symm), ?_⟩
    set Cg : ℝ := ∫ y : K, ‖G y‖ * ‖y‖ ^ (-(d : ℝ) * s.re) ∂μ
    refine (hF_norm.mul_const Cg).congr (hae_ne.mono fun x hx ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [integral_congr_ae (hMx_norm_ae x hx), integral_const_mul,
      hcov (H := fun y : K ↦ ‖G y‖ * ‖y‖ ^ (-(d : ℝ) * s.re)) x hx, smul_eq_mul]
    have hrpow : ‖x‖ ^ ((d : ℝ) * s.re) * (‖x‖ ^ d)⁻¹ = ‖x‖ ^ ((d : ℝ) * s.re - (d : ℝ)) := by
      rw [Real.rpow_sub (norm_pos_iff.2 hx), Real.rpow_natCast, div_eq_mul_inv]
    linear_combination -(‖F x‖ * Cg) * hrpow
  have hinner : ∀ x : K, x ≠ 0 → F x * χ x * ((‖x‖ : ℂ) ^ ((d : ℂ) * s - (d : ℂ))) *
      (∫ y : K, G y * χ' y * ((‖y‖ : ℂ) ^ (-(d : ℂ) * s)) ∂μ) = ∫ u : K, M x u ∂μ := fun x hx ↦ by
    have hsub := congrArg (fun z : ℂ ↦ (‖x‖ ^ d : ℝ) • z)
      (hcov (H := fun y : K ↦ G y * χ' y * ((‖y‖ : ℂ) ^ (-(d : ℂ) * s))) x hx)
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero d (norm_ne_zero_iff.2 hx)), one_smul] at hsub
    rw [← hsub, Complex.real_smul, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (hae_ne.mono fun u hu ↦ ?_); dsimp only [M]
    rw [norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg x) (norm_nonneg u)]
    have hx' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    have hpowx : ((‖x‖ : ℂ) ^ ((d : ℂ) * s - (d : ℂ))) * ((‖x‖ ^ d : ℝ) : ℂ) *
        ((‖x‖ : ℂ) ^ (-(d : ℂ) * s)) = 1 := by
      rw [show ((‖x‖ ^ d : ℝ) : ℂ) = (‖x‖ : ℂ) ^ (d : ℂ) by
          rw [Complex.ofReal_pow, ← Complex.cpow_natCast],
        ← Complex.cpow_add _ _ hx', ← Complex.cpow_add _ _ hx',
        show (d : ℂ) * s - (d : ℂ) + (d : ℂ) + -(d : ℂ) * s = 0 by ring, Complex.cpow_zero]
    have h1 := hmul_χ x u hx hu
    linear_combination (F x * G (x * u) * (‖u‖ : ℂ) ^ (-(d : ℂ) * s)) *
      (χ x * χ' (x * u) * hpowx + h1)
  calc _ = ∫ x : K, F x * χ x * ((‖x‖ : ℂ) ^ ((d : ℂ) * s - (d : ℂ))) *
            (∫ y : K, G y * χ' y * ((‖y‖ : ℂ) ^ (-(d : ℂ) * s)) ∂μ) ∂μ := by rw [integral_mul_const]
    _ = ∫ x : K, ∫ u : K, M x u ∂μ ∂μ := integral_congr_ae (hae_ne.mono hinner)
    _ = ∫ u : K, ∫ x : K, M x u ∂μ ∂μ := integral_integral_swap hM_prod_int
    _ = _ := integral_congr_ae (.of_forall fun u ↦ by
        dsimp only; rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [M]; ring))

/-! ### Part 1: Real Place (`F_v = ℝ`) -/

/-- Local Euler factor at a real place: `L_ℝ(sgn^ε, s) = Γ_ℝ(s + ε.val)`. -/
def realEulerFactor (ε : ZMod 2) (s : ℂ) : ℂ := Complex.Gammaℝ (s + (ε.val : ℂ))

/-- Definitional unfolding of `realEulerFactor`. -/
theorem realEulerFactor_def (ε : ZMod 2) (s : ℂ) :
    realEulerFactor ε s = Complex.Gammaℝ (s + (ε.val : ℂ)) := by rfl

/-- At even parity `ε = 0`, `realEulerFactor 0 s = Γ_ℝ(s)`. -/
@[simp] theorem realEulerFactor_zero (s : ℂ) : realEulerFactor 0 s = Complex.Gammaℝ s := by
  simp [realEulerFactor]

/-- At odd parity `ε = 1`, `realEulerFactor 1 s = Γ_ℝ(s + 1)`. -/
@[simp] theorem realEulerFactor_one (s : ℂ) : realEulerFactor 1 s = Complex.Gammaℝ (s + 1) := by
  simp [realEulerFactor, ZMod.val_one]

/-- The real Euler factor `realEulerFactor ε s` is nonzero for `0 < s.re`. -/
theorem realEulerFactor_ne_zero_of_re_pos (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    realEulerFactor ε s ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by
    simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) ε.val])

/-- The reciprocal of the real Euler factor is entire on `ℂ`. -/
theorem differentiable_realEulerFactor_inv (ε : ZMod 2) :
    Differentiable ℂ (fun s ↦ (realEulerFactor ε s)⁻¹) :=
  Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const _))

/-- Local epsilon factor (root number) at a real place: `ε_ℝ(sgn^ε) = i ^ ε.val`. -/
def realLocalEpsilon (ε : ZMod 2) : ℂ := Complex.I ^ ε.val

/-- Definitional unfolding of `realLocalEpsilon`. -/
theorem realLocalEpsilon_def (ε : ZMod 2) : realLocalEpsilon ε = Complex.I ^ ε.val := by rfl

/-- At even parity `ε = 0`, `realLocalEpsilon 0 = 1`. -/
@[simp] theorem realLocalEpsilon_zero : realLocalEpsilon 0 = 1 := by simp [realLocalEpsilon]

/-- At odd parity `ε = 1`, `realLocalEpsilon 1 = I`. -/
@[simp] theorem realLocalEpsilon_one : realLocalEpsilon 1 = Complex.I := by
  simp [realLocalEpsilon, ZMod.val_one]

/-- Squaring the real local epsilon factor yields `(-1) ^ ε.val`. -/
theorem realLocalEpsilon_mul_self (ε : ZMod 2) :
    realLocalEpsilon ε * realLocalEpsilon ε = (-1 : ℂ) ^ ε.val := by
  rw [realLocalEpsilon, ← mul_pow, Complex.I_mul_I]

/-- Tate's local `ρ`-factor at a real place: `ρ_ℝ(ε, s) = ε_ℝ(ε) * L_ℝ(ε, s) / L_ℝ(ε, 1 - s)`. -/
def realLocalRho (ε : ZMod 2) (s : ℂ) : ℂ :=
  realLocalEpsilon ε * (realEulerFactor ε s / realEulerFactor ε (1 - s))

/-- Definitional unfolding of `realLocalRho`. -/
theorem realLocalRho_def (ε : ZMod 2) (s : ℂ) :
    realLocalRho ε s = realLocalEpsilon ε * (realEulerFactor ε s / realEulerFactor ε (1 - s)) := by
  rfl

/-- Involution identity for `realLocalRho` where both Euler factors are nonzero. -/
theorem realLocalRho_mul_one_sub (ε : ZMod 2) {s : ℂ}
    (hs : realEulerFactor ε s ≠ 0) (hs' : realEulerFactor ε (1 - s) ≠ 0) :
    realLocalRho ε s * realLocalRho ε (1 - s) = (-1 : ℂ) ^ ε.val := by
  rw [realLocalRho_def, realLocalRho_def, sub_sub_cancel]
  field_simp
  rw [sq, realLocalEpsilon_mul_self]

/-- Local zeta integral at a real place `F_v = ℝ` for `f : 𝓢(ℝ, ℂ)` and parity `ε : ZMod 2`. -/
def realZetaIntegral (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (f x + (-1 : ℂ) ^ ε.val * f (-x))

/-- Definitional unfolding of `realZetaIntegral`. -/
theorem realZetaIntegral_def (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    realZetaIntegral f ε s =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * (f x + (-1 : ℂ) ^ ε.val * f (-x)) := by rfl

private def realSymmetrize (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) : 𝓢(ℝ, ℂ) :=
  f + ((-1 : ℂ) ^ ε.val) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f)

private lemma realZetaIntegral_eq_mellin (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    realZetaIntegral f ε s = mellin (realSymmetrize f ε : ℝ → ℂ) s := by
  simp [realZetaIntegral, mellin, realSymmetrize, smul_eq_mul]

/-- Scaling linearity of `realZetaIntegral` in the Schwartz test function. -/
theorem realZetaIntegral_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    realZetaIntegral (c • f) ε s = c * realZetaIntegral f ε s := by
  rw [realZetaIntegral_def, realZetaIntegral_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [smul_apply, smul_eq_mul]; ring

/-- Additivity of `realZetaIntegral` in the Schwartz test function for `0 < s.re`. -/
theorem realZetaIntegral_add (f g : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    realZetaIntegral (f + g) ε s = realZetaIntegral f ε s + realZetaIntegral g ε s := by
  rw [realZetaIntegral_eq_mellin, realZetaIntegral_eq_mellin, realZetaIntegral_eq_mellin,
    show (realSymmetrize (f + g) ε : ℝ → ℂ) =
      fun x ↦ realSymmetrize f ε x + realSymmetrize g ε x by ext x; simp [realSymmetrize]; ring]
  exact (hasMellin_add (schwartz_mellinConvergent (realSymmetrize f ε) hs)
    (schwartz_mellinConvergent (realSymmetrize g ε) hs)).2

/-- Double Fourier transform reflects `realZetaIntegral` by `(-1) ^ ε.val`. -/
theorem realZetaIntegral_fourier_fourier (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    realZetaIntegral (𝓕 (𝓕 f)) ε s = (-1 : ℂ) ^ ε.val * realZetaIntegral f ε s := by
  have hff : ∀ x : ℝ, (𝓕 (𝓕 f)) x = f (-x) := fun x ↦ by
    have hinv : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℝ, ℂ)) f
    have h1 := DFunLike.congr_fun hinv (-x)
    rwa [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg] at h1
  have hsq : ((-1 : ℂ) ^ ε.val) * ((-1 : ℂ) ^ ε.val) = 1 := by rw [← mul_pow]; norm_num
  rw [realZetaIntegral_def, realZetaIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [hff x, hff (-x), neg_neg]; linear_combination -(x : ℂ) ^ (s - 1) * f (-x) * hsq

private lemma integrableOn_realZetaNeg (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ ε.val * f (-x))) (Ioi 0) :=
  IntegrableOn.congr_fun ((schwartz_mellinConvergent (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)) f) hs).const_mul ((-1 : ℂ) ^ ε.val))
    (fun x _ ↦ by
      simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
      change (-1 : ℂ) ^ ε.val * ((x : ℂ) ^ (s - 1) * f (-x)) = _
      ring) measurableSet_Ioi

/-- For `f : 𝓢(ℝ, ℂ)` and `0 < s.re`, the real local zeta integrand is integrable on `ℝ`. -/
theorem integrable_realZetaIntegrand (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ ↦
      f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1)) := by
  have hpos : IntegrableOn
      (fun x : ℝ ↦ f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1)) (Ioi 0) :=
    (schwartz_mellinConvergent f hs).congr_fun (fun x (hx : 0 < x) ↦ by
      simp [sign_pos hx, abs_of_pos hx, smul_eq_mul, mul_comm]) measurableSet_Ioi
  have hneg : IntegrableOn
      (fun x : ℝ ↦ f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1)) (Iio 0) := by
    have hcomp : IntegrableOn
        (fun x : ℝ ↦ ((-x : ℝ) : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ ε.val * f (- -x))) (Iio 0) := by
      rw [← show -(Ioi (0 : ℝ)) = Iio 0 by ext x; simp]
      exact IntegrableOn.comp_neg (integrableOn_realZetaNeg f ε hs)
    exact hcomp.congr_fun (fun x (hx : x < 0) ↦ by
      simp only [sign_neg hx, SignType.coe_neg, SignType.coe_one, abs_of_neg hx, neg_neg]; ring)
      measurableSet_Iio
  exact integrableOn_univ.1 ((hneg.union hpos).congr_set_ae ae_eq_univ_Iio_union_Ioi.symm)

/-- For `0 < s.re`, the half-line real local zeta integral equals the full integral over `ℝ`
against `sgn(x) ^ ε * |x| ^ (s - 1)`. -/
theorem realZetaIntegral_eq_full_integral (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    realZetaIntegral f ε s =
      ∫ x : ℝ, f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1) := by
  have hint := integrable_realZetaIntegrand f ε hs
  rw [← setIntegral_univ, ← setIntegral_congr_set ae_eq_univ_Iio_union_Ioi,
    setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hpos_eq :
      (∫ x in Ioi (0 : ℝ), f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1)) =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * f x :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      simp [sign_pos hx, abs_of_pos hx, mul_comm]
  have hneg_eq :
      (∫ x in Iio (0 : ℝ), f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1)) =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ ε.val * f (-x)) := by
    have hsub := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun x : ℝ ↦ f x * (SignType.sign x : ℂ) ^ ε.val * ((|x| : ℝ) : ℂ) ^ (s - 1))
    rw [neg_zero] at hsub
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← hsub]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      simp only [sign_neg (neg_lt_zero.2 hx), SignType.coe_neg, SignType.coe_one, abs_neg,
        abs_of_pos hx]; ring
  have hf_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * f x) (Ioi 0) := by
    simpa [MellinConvergent, smul_eq_mul] using schwartz_mellinConvergent f hs
  rw [hpos_eq, hneg_eq, add_comm, ← integral_add hf_int (integrableOn_realZetaNeg f ε hs),
    realZetaIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- The real local zeta integral `realZetaIntegral f ε` is complex analytic on `{s | 0 < s.re}`. -/
theorem analyticOnNhd_realZetaIntegral_re_pos (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    AnalyticOnNhd ℂ (realZetaIntegral f ε) {s : ℂ | 0 < s.re} := by
  rw [show realZetaIntegral f ε = mellin (realSymmetrize f ε : ℝ → ℂ) from
    funext (realZetaIntegral_eq_mellin f ε)]
  exact schwartz_analyticOnNhd_mellin (realSymmetrize f ε)

/-- **Uniform vertical Schwartz decay on strips** for the real local zeta integral. -/
theorem exists_strip_schwartz_realZetaIntegral (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (realZetaIntegral f ε) (σ + t * I)‖ ≤ C := by
  rw [show realZetaIntegral f ε = mellin (realSymmetrize f ε : ℝ → ℂ) from
    funext (realZetaIntegral_eq_mellin f ε)]
  exact exists_strip_schwartz_mellin (realSymmetrize f ε) ha hab k N

/-! #### Real Gaussian Test Functions and Evaluations -/

/-- The standard even real Gaussian `x ↦ exp (-π x ^ 2)` in `𝓢(ℝ, ℂ)`. -/
def realGaussianEven : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

/-- Pointwise evaluation of `realGaussianEven`. -/
@[simp] theorem realGaussianEven_apply (x : ℝ) :
    realGaussianEven x = Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  simp only [realGaussianEven, SchwartzMap.gaussian_apply, Real.norm_eq_abs]
  rw [show ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]]

/-- The standard odd real Gaussian `x ↦ x * exp (-π x ^ 2)` in `𝓢(ℝ, ℂ)`. -/
def realGaussianOdd : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) realGaussianEven

/-- Pointwise evaluation of `realGaussianOdd`. -/
@[simp] theorem realGaussianOdd_apply (x : ℝ) :
    realGaussianOdd x = (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  have htg : (fun t : ℝ ↦ (t : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  simp [realGaussianOdd, SchwartzMap.smulLeftCLM_apply_apply htg]

/-- `realGaussianEven` is fixed by the Fourier transform `𝓕`. -/
theorem fourier_realGaussianEven : 𝓕 realGaussianEven = realGaussianEven := by
  ext y
  rw [SchwartzMap.fourier_coe, show (realGaussianEven : ℝ → ℂ) =
    fun x : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * x ^ 2) from by ext x; simp,
    fourier_gaussian_pi (b := (1 : ℂ)) (by simp)]
  simp

/-- `realGaussianOdd` is an eigenfunction of `𝓕` with eigenvalue `-I`. -/
theorem fourier_realGaussianOdd : 𝓕 realGaussianOdd = (-Complex.I) • realGaussianOdd := by
  have hderiv : ∂_{(1 : ℝ)} realGaussianEven = (-2 * (Real.pi : ℂ)) • realGaussianOdd := by
    ext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
      show (realGaussianEven : ℝ → ℂ) = fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)
        from funext realGaussianEven_apply,
      ((by simpa using hasDerivAt_ofReal_pow 2 x :
        HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x).const_mul
          (-(Real.pi : ℂ))).cexp.deriv]
    simp only [smul_apply, smul_eq_mul, realGaussianOdd_apply]; ring
  have hF := congrArg (𝓕 : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) hderiv
  rw [FourierTransform.fourier_smul] at hF
  ext y
  have hy := DFunLike.congr_fun hF y
  rw [SchwartzMap.fourier_lineDerivOp_apply, fourier_realGaussianEven] at hy
  simp only [smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial] at hy ⊢
  apply mul_left_cancel₀ (show (-2 * (Real.pi : ℂ)) ≠ 0 by simp [Real.pi_ne_zero])
  rw [← hy]; simp only [realGaussianOdd_apply, realGaussianEven_apply]; push_cast; ring

/-- Exact Mellin transform of `t ↦ exp(-c * t^2)` for `c > 0` and `0 < s.re`. -/
theorem mellin_exp_neg_const_sq {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ ↦ Complex.exp (-(c : ℂ) * (x : ℂ) ^ 2)) s =
      (1 / 2 : ℂ) * (c : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  have heq : mellin (fun x : ℝ ↦ Complex.exp (-(c : ℂ) * (x : ℂ) ^ 2)) s =
      mellin (fun x : ℝ ↦ (fun u : ℝ ↦ ((Real.exp (-(c * u)) : ℝ) : ℂ)) (x ^ (2 : ℝ))) s :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [Real.rpow_two, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_pow, neg_mul]
  rw [heq, mellin_comp_rpow (fun u : ℝ ↦ ((Real.exp (-(c * u)) : ℝ) : ℂ)) s 2,
    mellin_comp_mul_left (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ)) _ hc]
  have hgam : mellin (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ)) (s / (2 : ℝ)) =
      Complex.Gamma (s / 2) := by
    rw [Complex.ofReal_ofNat, Complex.Gamma_eq_integral (by simp [hs]),
      Complex.GammaIntegral, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hgam, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, neg_div]
  ring

/-- Evaluation of `realZetaIntegral` on `realGaussianEven` gives `Γ_ℝ(s)` for `0 < s.re`. -/
theorem realZetaIntegral_gaussian_even {s : ℂ} (hs : 0 < s.re) :
    realZetaIntegral realGaussianEven 0 s = Complex.Gammaℝ s := by
  have heq : realZetaIntegral realGaussianEven 0 s =
      2 * mellin (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) s := by
    rw [realZetaIntegral_def, mellin, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [realGaussianEven_apply, ZMod.val_zero, pow_zero, one_mul, Complex.ofReal_neg,
        neg_sq, smul_eq_mul]; ring
  rw [heq, mellin_exp_neg_const_sq Real.pi_pos hs, Complex.Gammaℝ_def]; ring

/-- Evaluation of `realZetaIntegral` on `realGaussianOdd` gives `Γ_ℝ(s + 1)` for `0 < s.re`. -/
theorem realZetaIntegral_gaussian_odd {s : ℂ} (hs : 0 < s.re) :
    realZetaIntegral realGaussianOdd 1 s = Complex.Gammaℝ (s + 1) := by
  have heq :
      realZetaIntegral realGaussianOdd 1 s = realZetaIntegral realGaussianEven 0 (s + 1) := by
    rw [realZetaIntegral_def, realZetaIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ ((s + 1) - 1) := by
      have h1 := (Complex.cpow_add (s - 1) 1 (Complex.ofReal_ne_zero.2 hx.ne')).symm
      rw [Complex.cpow_one, sub_add_cancel] at h1; rw [h1, add_sub_cancel_right]
    simp only [realGaussianOdd_apply, realGaussianEven_apply, ZMod.val_one, ZMod.val_zero,
      pow_one, pow_zero, one_mul, Complex.ofReal_neg, neg_sq]
    linear_combination 2 * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * hpow
  rw [heq, realZetaIntegral_gaussian_even (by simp; linarith)]

/-! #### Tate's Real Local Functional Equation and Entire Continuation -/

private lemma integral_mul_fourier_comp_mul (f g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ∫ x : ℝ, f x * 𝓕 g (x * u) = ∫ y : ℝ, g y * 𝓕 f (y * u) := by
  have hint : Integrable (Function.uncurry fun x y : ℝ ↦
      Real.fourierChar (-(u * x * y)) • (f x * g y)) (volume.prod volume) :=
    (f.integrable.norm.mul_prod g.integrable.norm).mono'
      ((Real.continuous_fourierChar.comp (by fun_prop)).smul
        ((f.continuous.comp continuous_fst).mul
          (g.continuous.comp continuous_snd))).aestronglyMeasurable
      (.of_forall fun p ↦ by rw [Function.uncurry_apply_pair, Circle.norm_smul, norm_mul])
  have hsym : ∀ (a b : 𝓢(ℝ, ℂ)) (x : ℝ), a x * 𝓕 b (x * u) =
      ∫ y : ℝ, Real.fourierChar (-(u * x * y)) • (a x * b y) := fun a b x ↦ by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [show -inner ℝ y (x * u) = -(u * x * y) by rw [RCLike.inner_apply, conj_trivial]; ring,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hsym f g, hsym g f]
  exact (integral_integral_swap hint).trans (integral_congr_ae (.of_forall fun y ↦
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [show u * x * y = u * y * x by ring, mul_comm (f x)])))

private lemma measurable_realSignPow (ε : ZMod 2) :
    Measurable (fun x : ℝ ↦ (SignType.sign x : ℂ) ^ ε.val) := by
  have heq : (fun x : ℝ ↦ (SignType.sign x : ℂ)) =
      fun x : ℝ ↦ if 0 < x then (1 : ℂ) else if x < 0 then (-1 : ℂ) else 0 := by
    ext x; rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h, not_lt.2 h.le, sign_neg h]
    · simp
    · simp [h, sign_pos h]
  exact (heq ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)).pow_const ε.val

private lemma realZetaIntegral_mul_fourier_eq_pairing (f g : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    realZetaIntegral f ε s * realZetaIntegral (𝓕 g) ε (1 - s) =
      ∫ u : ℝ, (SignType.sign u : ℂ) ^ ε.val * ((|u| : ℝ) : ℂ) ^ (-s) *
        (∫ x : ℝ, f x * 𝓕 g (x * u)) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  rw [realZetaIntegral_eq_full_integral f ε hs₀, realZetaIntegral_eq_full_integral (𝓕 g) ε hs']
  have h1 := tate_fubini_pairing (K := ℝ) (μ := volume) (d := 1)
    (χ := fun x : ℝ ↦ (SignType.sign x : ℂ) ^ ε.val)
    (χ' := fun x : ℝ ↦ (SignType.sign x : ℂ) ^ ε.val)
    (compl_mem_ae_iff.2 (by simp : volume ({0} : Set ℝ) = 0))
    (fun x _ ↦ by
      simpa only [pow_one, Real.norm_eq_abs, abs_inv] using Measure.integral_comp_mul_left _ x)
    (fun hx hH ↦ hH.comp_mul_left' hx) f.continuous (𝓕 g).continuous (measurable_realSignPow ε)
    (fun x hx ↦ by
      rcases lt_or_gt_of_ne hx with h | h
      · simp [sign_neg h]
      · simp [sign_pos h])
    (fun x hx ↦ by
      rcases lt_or_gt_of_ne hx with h | h
      · simp [sign_neg h]
      · simp [sign_pos h])
    (fun x u hx _ ↦ by
      have hm : (SignType.sign (x * u) : ℂ) ^ ε.val =
          (SignType.sign x : ℂ) ^ ε.val * (SignType.sign u : ℂ) ^ ε.val := by
        rw [← mul_pow]; congr 1
        simpa [SignType.castHom_apply, signHom_apply] using
          map_mul ((SignType.castHom (α := ℂ)).comp signHom) x u
      have hsq : (SignType.sign x : ℂ) ^ ε.val * (SignType.sign x : ℂ) ^ ε.val = 1 := by
        rcases lt_or_gt_of_ne hx with h | h
        · simp [sign_neg h, ← mul_pow]
        · simp [sign_pos h]
      rw [hm, ← mul_assoc, hsq, one_mul])
    (by simpa only [Nat.cast_one, one_mul, Real.norm_eq_abs] using
      integrable_realZetaIntegrand f ε hs₀)
    (by simpa only [Nat.cast_one, neg_mul, one_mul, Real.norm_eq_abs, sub_sub_cancel_left] using
      integrable_realZetaIntegrand (𝓕 g) ε hs')
  simpa only [Nat.cast_one, one_mul, neg_mul, Real.norm_eq_abs, sub_sub_cancel_left] using h1

/-- **Tate's Fubini pairing symmetry for the real place**: on `0 < s.re < 1`,
`Z_ℝ(f, ε, s) * Z_ℝ(𝓕 g, ε, 1 - s) = Z_ℝ(g, ε, s) * Z_ℝ(𝓕 f, ε, 1 - s)`. -/
theorem realZetaIntegral_mul_fourier_eq (f g : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    realZetaIntegral f ε s * realZetaIntegral (𝓕 g) ε (1 - s) =
      realZetaIntegral g ε s * realZetaIntegral (𝓕 f) ε (1 - s) := by
  rw [realZetaIntegral_mul_fourier_eq_pairing f g ε hs₀ hs₁,
    realZetaIntegral_mul_fourier_eq_pairing g f ε hs₀ hs₁]
  exact integral_congr_ae (.of_forall fun u ↦ by
    dsimp only; rw [integral_mul_fourier_comp_mul f g u])

/-- **Real local functional equation**: for `f : 𝓢(ℝ, ℂ)`, `ε : ZMod 2`, and `0 < s.re < 1`,
`Z_ℝ(f, ε, s) / L_ℝ(ε, s) = ε_ℝ(ε) * (Z_ℝ(𝓕 f, ε, 1 - s) / L_ℝ(ε, 1 - s))`. -/
theorem realZetaIntegral_div_euler_eq_functional_eq (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    realZetaIntegral f ε s / realEulerFactor ε s =
      realLocalEpsilon ε * (realZetaIntegral (𝓕 f) ε (1 - s) / realEulerFactor ε (1 - s)) := by
  have hs' : 0 < (1 - s).re := by simp; linarith
  have hLs := realEulerFactor_ne_zero_of_re_pos ε hs₀
  have hLs' := realEulerFactor_ne_zero_of_re_pos ε hs'
  have hcases : ε = 0 ∨ ε = 1 := by fin_cases ε <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hcases with rfl | rfl
  · have hpair := realZetaIntegral_mul_fourier_eq f realGaussianEven 0 hs₀ hs₁
    rw [fourier_realGaussianEven, realZetaIntegral_gaussian_even hs₀,
      realZetaIntegral_gaussian_even hs'] at hpair
    simp only [realEulerFactor_zero, realLocalEpsilon_zero, one_mul] at hLs hLs' ⊢
    rw [div_eq_div_iff hLs hLs', hpair, mul_comm]
  · have hpair := realZetaIntegral_mul_fourier_eq f realGaussianOdd 1 hs₀ hs₁
    rw [fourier_realGaussianOdd, realZetaIntegral_smul, realZetaIntegral_gaussian_odd hs₀,
      realZetaIntegral_gaussian_odd hs'] at hpair
    simp only [realEulerFactor_one, realLocalEpsilon_one] at hLs hLs' ⊢
    rw [← mul_div_assoc, div_eq_div_iff hLs hLs']
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    linear_combination Complex.I * hpair - realZetaIntegral f 1 s * Complex.Gammaℝ (1 - s + 1) * hI

/-- Tate's `ρ`-factor form of the real local functional equation on `0 < s.re < 1`. -/
theorem realZetaIntegral_eq_rho_mul_fourier (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    realZetaIntegral f ε s = realLocalRho ε s * realZetaIntegral (𝓕 f) ε (1 - s) := by
  have hfe := realZetaIntegral_div_euler_eq_functional_eq f ε hs₀ hs₁
  rw [div_eq_iff (realEulerFactor_ne_zero_of_re_pos ε hs₀)] at hfe
  rw [hfe, realLocalRho_def]; ring

/-- Entire normalized real local zeta quotient `Z_ℝ(f, ε, s) / L_ℝ(ε, s)`, extended to all of `ℂ`
via the functional equation. -/
def realZetaDivEuler (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) : ℂ :=
  if 0 < s.re then realZetaIntegral f ε s / realEulerFactor ε s
  else realLocalEpsilon ε * (realZetaIntegral (𝓕 f) ε (1 - s) / realEulerFactor ε (1 - s))

/-- On `{s | 0 < s.re}`, `realZetaDivEuler f ε s` equals `Z_ℝ(f, ε, s) / L_ℝ(ε, s)`. -/
theorem realZetaDivEuler_eq_div_of_re_pos (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ} (hs : 0 < s.re) :
    realZetaDivEuler f ε s = realZetaIntegral f ε s / realEulerFactor ε s := by
  simp [realZetaDivEuler, hs]

/-- On `{s | s.re < 1}`, `realZetaDivEuler f ε s` equals the reflected functional-equation
branch. -/
theorem realZetaDivEuler_eq_reflected_of_re_lt_one (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {s : ℂ}
    (hs : s.re < 1) :
    realZetaDivEuler f ε s =
      realLocalEpsilon ε * (realZetaIntegral (𝓕 f) ε (1 - s) / realEulerFactor ε (1 - s)) := by
  by_cases h0 : 0 < s.re
  · rw [realZetaDivEuler_eq_div_of_re_pos f ε h0]
    exact realZetaIntegral_div_euler_eq_functional_eq f ε h0 hs
  · simp [realZetaDivEuler, h0]

/-- **Entire continuation of `Z_ℝ(f, ε, s) / L_ℝ(ε, s)`**: `realZetaDivEuler f ε` is entire. -/
theorem differentiable_realZetaDivEuler (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    Differentiable ℂ (realZetaDivEuler f ε) := by
  unfold realZetaDivEuler
  exact differentiable_piecewise_re_pos
    (fun s hs ↦ by
      simpa only [div_eq_mul_inv] using
        (analyticOnNhd_realZetaIntegral_re_pos f ε s hs).differentiableAt.mul
          (differentiable_realEulerFactor_inv ε s))
    (fun s hs ↦ by
      simpa only [div_eq_mul_inv] using
        (analyticOnNhd_realZetaIntegral_re_pos (𝓕 f) ε s hs).differentiableAt.mul
          (differentiable_realEulerFactor_inv ε s))
    fun z hz₀ hz₁ ↦ realZetaIntegral_div_euler_eq_functional_eq f ε hz₀ hz₁

/-- `realZetaDivEuler f ε` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_realZetaDivEuler (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    AnalyticOnNhd ℂ (realZetaDivEuler f ε) Set.univ :=
  (differentiable_realZetaDivEuler f ε).differentiableOn.analyticOnNhd isOpen_univ

/-- **Global functional equation on all of `ℂ`** for the entire normalized real zeta quotient. -/
theorem realZetaDivEuler_functional_eq (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) (s : ℂ) :
    realZetaDivEuler f ε s = realLocalEpsilon ε * realZetaDivEuler (𝓕 f) ε (1 - s) := by
  by_cases hs1 : s.re < 1
  · rw [realZetaDivEuler_eq_reflected_of_re_lt_one f ε hs1,
      realZetaDivEuler_eq_div_of_re_pos (𝓕 f) ε (by simp; linarith)]
  · push Not at hs1
    rw [realZetaDivEuler_eq_div_of_re_pos f ε (lt_of_lt_of_le zero_lt_one hs1),
      realZetaDivEuler_eq_reflected_of_re_lt_one (𝓕 f) ε (by simp; linarith), sub_sub_cancel,
      realZetaIntegral_fourier_fourier]
    have hmul : realLocalEpsilon ε * (realLocalEpsilon ε * (-1 : ℂ) ^ ε.val) = 1 := by
      rw [← mul_assoc, realLocalEpsilon_mul_self, ← mul_pow]; norm_num
    linear_combination -(realZetaIntegral f ε s / realEulerFactor ε s) * hmul


end IdelicZeta
