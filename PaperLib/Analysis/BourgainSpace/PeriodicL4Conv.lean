/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicMixedStrichartz
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Periodic Airy $X^{0, 1/3}$ Bilinear Spacetime Convolution Estimate

Fourier-side bilinear $L^2(\mathbb{Z}_L \times \mathbb{R})$ convolution estimate underlying
Bourgain's periodic $L^4_{x,t}$ Airy Strichartz inequality on the scaled torus
$\mathbb{T}_L = \mathbb{R}/(2\pi L\mathbb{Z})$ ($L \ge 1$), with constants depending only on
$\alpha \ne 0$ and uniform in $L \ge 1$.

The proof decomposes both factors into dyadic modulation shells
$2^m \le \langle \tau - \alpha (k/L)^3 \rangle < 2^{m+1}$ and splits the output spatial
frequency into:
* low output frequencies $|k/L| \le 2^{j/3}$, handled via the mixed-norm $L^4_t L^2_x \lesssim
  X^{0, 1/4}$ Strichartz estimate (`exists_L4_L2_airy_strichartz`);
* high output frequencies $|k/L| > 2^{j/3}$, handled via Cauchy–Schwarz and quadratic
  root-counting on $\mathbb{Z}_L$.

## Main declarations

* `MeasureTheory.periodicXsbENormENN`, `MeasureTheory.periodicXsbENorm_eq_periodicXsbENormENN`,
  `MeasureTheory.periodicXsbENormENN_neg`.
* `MeasureTheory.spacetimeConvENN`, `MeasureTheory.spacetimeConv`,
  `MeasureTheory.spacetimeConvENN_comm`, `MeasureTheory.enorm_spacetimeConv_le`,
  `MeasureTheory.measurable_spacetimeConvENN`.
* `MeasureTheory.lintegral_enorm_sq_invFourierTime`, `MeasureTheory.invFourierTime_convolution`.
* `MeasureTheory.exists_eLpNorm_spacetimeConvENN_le_X013`,
  `MeasureTheory.exists_eLpNorm_spacetimeConv_le_X013`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal NNReal FourierTransform

/-! ### Periodic $X^{0, 1/3}$ bilinear spacetime convolution estimates -/

section BourgainL4Conv

open scoped Convolution

/-- `ℝ≥0∞`-valued $X^{s, b}_{\alpha, L}$ seminorm on nonnegative functions
$f : \mathbb{Z} \to \mathbb{R} \to [0, \infty]$. -/
def periodicXsbENormENN (α L s b : ℝ) (f : ℤ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
    ∑' k : ℤ, ∫⁻ τ : ℝ,
      (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * f k τ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem periodicXsbENormENN_def (α L s b : ℝ) (f : ℤ → ℝ → ℝ≥0∞) :
    periodicXsbENormENN α L s b f =
      (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, ∫⁻ τ : ℝ,
          (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * f k τ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  by rfl

theorem periodicXsbENorm_eq_periodicXsbENormENN (α L s b : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s b u = periodicXsbENormENN α L s b (fun k τ ↦ ‖u k τ‖ₑ) := by
  rw [periodicXsbENorm_def, periodicXsbENormENN_def]

/-- Reflection symmetry of `periodicXsbENormENN` under $(k, \tau) \mapsto (-k, -\tau)$. -/
theorem periodicXsbENormENN_neg (α L s b : ℝ) (f : ℤ → ℝ → ℝ≥0∞) :
    periodicXsbENormENN α L s b (fun k τ ↦ f (-k) (-τ)) = periodicXsbENormENN α L s b f := by
  simp only [periodicXsbENormENN_def]
  congr 2
  refine (tsum_congr fun k ↦ ?_).trans ((Equiv.neg ℤ).tsum_eq fun k ↦ ∫⁻ τ : ℝ,
    (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * f k τ) ^ (2 : ℝ))
  simp only [Equiv.neg_apply]
  have hneg := lintegral_neg_eq_self (μ := volume) (fun τ : ℝ ↦
    (ENNReal.ofReal (periodicXsbWeight α L s b (-k) τ) * f (-k) τ) ^ (2 : ℝ))
  rw [← hneg]
  exact lintegral_congr fun τ ↦ by rw [periodicXsbWeight_neg]

/-- Nonnegative spacetime frequency convolution on $\mathbb{Z}_L \times \mathbb{R}$:
$(f *_{L, \mathrm{st}} g)(k, \tau) = \int_{\mathbb{Z}_L} \int_{\mathbb{R}} f(k_1, \tau_1)\,
g(k - k_1, \tau - \tau_1)\,d\tau_1\,d\mu_L(k_1)$. -/
def spacetimeConvENN (L : ℝ) (f g : ℤ → ℝ → ℝ≥0∞) (k : ℤ) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ k₁ : ℤ, (∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)) ∂scaledCountMeasure L

theorem spacetimeConvENN_def (L : ℝ) (f g : ℤ → ℝ → ℝ≥0∞) :
    spacetimeConvENN L f g = fun k τ ↦
      ∫⁻ k₁ : ℤ, (∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)) ∂scaledCountMeasure L := by rfl

@[simp, grind =] theorem spacetimeConvENN_apply (L : ℝ) (f g : ℤ → ℝ → ℝ≥0∞) (k : ℤ) (τ : ℝ) :
    spacetimeConvENN L f g k τ =
      ∫⁻ k₁ : ℤ, (∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)) ∂scaledCountMeasure L := by rfl

/-- Complex spacetime frequency convolution on $\mathbb{Z}_L \times \mathbb{R}$:
$(u *_{L, \mathrm{st}} v)(k, \tau) = (2\pi L)^{-1}\sum_{k_1 \in \mathbb{Z}} \int_{\mathbb{R}}
u(k_1, \tau_1)\,v(k - k_1, \tau - \tau_1)\,d\tau_1$. -/
def spacetimeConv (L : ℝ) (u v : ℤ → ℝ → ℂ) (k : ℤ) (τ : ℝ) : ℂ :=
  ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
    ∑' k₁ : ℤ, ∫ τ₁ : ℝ, u k₁ τ₁ * v (k - k₁) (τ - τ₁)

theorem spacetimeConv_def (L : ℝ) (u v : ℤ → ℝ → ℂ) :
    spacetimeConv L u v = fun k τ ↦ ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k₁ : ℤ, ∫ τ₁ : ℝ, u k₁ τ₁ * v (k - k₁) (τ - τ₁) := by rfl

@[simp, grind =] theorem spacetimeConv_apply (L : ℝ) (u v : ℤ → ℝ → ℂ) (k : ℤ) (τ : ℝ) :
    spacetimeConv L u v k τ = ((2 * Real.pi * posScale L)⁻¹ : ℝ) *
      ∑' k₁ : ℤ, ∫ τ₁ : ℝ, u k₁ τ₁ * v (k - k₁) (τ - τ₁) := by rfl

/-- Commutativity of nonnegative spacetime frequency convolution. -/
theorem spacetimeConvENN_comm (L : ℝ) (f g : ℤ → ℝ → ℝ≥0∞) (k : ℤ) (τ : ℝ) :
    spacetimeConvENN L f g k τ = spacetimeConvENN L g f k τ := by
  simp only [spacetimeConvENN_apply, lintegral_scaledCountMeasure]
  congr 1
  let e : ℤ ≃ ℤ := ⟨fun k₁ ↦ k - k₁, fun k₂ ↦ k - k₂, fun _ ↦ by ring, fun _ ↦ by ring⟩
  refine (tsum_congr fun k₁ ↦ ?_).trans
    (e.tsum_eq fun k₂ ↦ ∫⁻ τ₁ : ℝ, g k₂ τ₁ * f (k - k₂) (τ - τ₁))
  simp only [e, Equiv.coe_fn_mk, sub_sub_cancel]
  have hsub := lintegral_sub_left_eq_self (μ := volume)
    (fun τ₂ : ℝ ↦ g (k - k₁) τ₂ * f k₁ (τ - τ₂)) τ
  rw [← hsub]
  exact lintegral_congr fun τ₁ ↦ by rw [sub_sub_cancel, mul_comm]

private theorem eNorm_tsum_le_tsum_eNorm {α : Type*} (a : α → ℂ) :
    ‖∑' i, a i‖ₑ ≤ ∑' i, ‖a i‖ₑ := by
  by_cases hsum : Summable a
  · rcases eq_or_ne (∑' i, ‖a i‖ₑ) ⊤ with htop | hfin
    · rw [htop]; exact le_top
    · have hsn : Summable (fun i ↦ ‖a i‖) :=
        (ENNReal.summable_toReal hfin).congr fun i ↦ by
          rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
      rw [← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsn |>.trans
        (tsum_congr fun i ↦ ofReal_norm _)]
      exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsn)
  · rw [tsum_eq_zero_of_not_summable hsum, eNorm_zero]; exact zero_le

/-- Pointwise modulus domination of `spacetimeConv` by `spacetimeConvENN`. -/
theorem enorm_spacetimeConv_le (L : ℝ) (u v : ℤ → ℝ → ℂ) (k : ℤ) (τ : ℝ) :
    ‖spacetimeConv L u v k τ‖ₑ ≤
      spacetimeConvENN L (fun k τ ↦ ‖u k τ‖ₑ) (fun k τ ↦ ‖v k τ‖ₑ) k τ := by
  rw [spacetimeConv_apply, spacetimeConvENN_apply, lintegral_scaledCountMeasure, eNorm_mul,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity [posScale_pos L])]
  refine mul_le_mul_right ((eNorm_tsum_le_tsum_eNorm _).trans (tsum_le_tsum fun k₁ ↦ ?_)) _
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
    (lintegral_congr fun τ₁ ↦ eNorm_mul (u k₁ τ₁) (v (k - k₁) (τ - τ₁)))

private theorem measurable_tsum_countable {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x : ℝ ↦ ∑' i : ι, f i x) := by
  let _ : MeasurableSpace ι := ⊤
  have hm : Measurable (fun p : ℝ × ι ↦ f p.2 p.1) :=
    measurable_from_prod_countable_left hf
  simpa only [lintegral_count] using hm.lintegral_prod_right' (ν := Measure.count)

/-- Measurability in frequency-time of `spacetimeConvENN L f g k`. -/
theorem measurable_spacetimeConvENN (L : ℝ) {f g : ℤ → ℝ → ℝ≥0∞}
    (hf : ∀ k : ℤ, Measurable (f k)) (hg : ∀ k : ℤ, Measurable (g k)) (k : ℤ) :
    Measurable (spacetimeConvENN L f g k) := by
  simp only [spacetimeConvENN_def, lintegral_scaledCountMeasure]
  refine measurable_const.mul (measurable_tsum_countable fun k₁ ↦ ?_)
  have hm : Measurable (fun p : ℝ × ℝ ↦ f k₁ p.2 * g (k - k₁) (p.1 - p.2)) :=
    ((hf k₁).comp measurable_snd).mul ((hg (k - k₁)).comp (measurable_fst.sub measurable_snd))
  exact hm.lintegral_prod_right'

private def l2NormENN (L : ℝ) (f : ℤ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ k : ℤ, (∫⁻ τ : ℝ, f k τ ^ (2 : ℝ)) ∂scaledCountMeasure L) ^ (1 / 2 : ℝ)

private theorem l2NormENN_sq (L : ℝ) (f : ℤ → ℝ → ℝ≥0∞) :
    l2NormENN L f ^ (2 : ℝ) =
      ∫⁻ k : ℤ, (∫⁻ τ : ℝ, f k τ ^ (2 : ℝ)) ∂scaledCountMeasure L := by
  rw [l2NormENN, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

private theorem lintegral_enorm_sq_comp_mul_left {c : ℝ} (hc : 0 < c) {v : ℝ → ℂ}
    (hv : AEStronglyMeasurable v volume) :
    ∫⁻ ξ : ℝ, ‖v (c * ξ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal c⁻¹ * ∫⁻ τ : ℝ, ‖v τ‖ₑ ^ (2 : ℝ) := by
  have hmap : Measure.map (fun ξ : ℝ ↦ c * ξ) volume = ENNReal.ofReal c⁻¹ • volume := by
    rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.2 hc)]
  have hm := lintegral_map' (μ := volume)
    (by rw [hmap]; exact (hv.eNorm.pow_const (2 : ℝ)).smul_measure _)
    (measurable_const_mul c).aemeasurable
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hm
  exact hm.symm

/-- Plancherel identity in `ℝ≥0∞` for the angular inverse Fourier transform `invFourierTime`. -/
theorem lintegral_enorm_sq_invFourierTime {v : ℝ → ℂ} (hv : Integrable v)
    (hv2 : MemLp v 2 volume) :
    ∫⁻ t : ℝ, ‖invFourierTime v t‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ τ : ℝ, ‖v τ‖ₑ ^ (2 : ℝ) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let u : ℝ → ℂ := fun ξ ↦ v (2 * Real.pi * ξ)
  have hu_int : Integrable u := hv.comp_mul_left' h2pi.ne'
  have hu_L2 : MemLp u 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_int.1,
      ENNReal.toReal_ofNat, lintegral_enorm_sq_comp_mul_left h2pi hv.1]
    have hv_fin : ∫⁻ τ : ℝ, ‖v τ‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
      have hlt := hv2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hv.1,
        ENNReal.toReal_ofNat] at hlt
      intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
    exact (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_fin)).lt_top
  have hplan : eLpNorm (invFourierTime v) 2 volume = eLpNorm u 2 volume := by
    have heq : invFourierTime v = 𝓕⁻ u := funext fun t ↦ invFourierTime_eq_fourierInv v t
    rw [heq, Real.fourierInv_eq_fourier_comp_neg,
      hu_int.comp_neg.eLpNorm_fourier_two_eq
        (hu_L2.comp_measurePreserving (Measure.measurePreserving_neg volume))]
    exact eLpNorm_comp_measurePreserving hu_int.1 (Measure.measurePreserving_neg volume)
  have hsq := congrArg (· ^ (2 : ℝ)) hplan
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (continuous_invFourierTime hv).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_int.1,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  exact hsq.trans (lintegral_enorm_sq_comp_mul_left h2pi hv.1)

/-- Convolution theorem for the angular inverse Fourier transform `invFourierTime`. -/
theorem invFourierTime_convolution {u v : ℝ → ℂ} (hu : Integrable u) (hv : Integrable v)
    (t : ℝ) :
    invFourierTime (u ⋆[ContinuousLinearMap.mul ℂ ℂ] v) t =
      (2 * Real.pi : ℂ) * invFourierTime u t * invFourierTime v t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let u' : ℝ → ℂ := fun ξ ↦ u (2 * Real.pi * ξ)
  let v' : ℝ → ℂ := fun ξ ↦ v (2 * Real.pi * ξ)
  have hu' : Integrable u' := hu.comp_mul_left' h2pi.ne'
  have hv' : Integrable v' := hv.comp_mul_left' h2pi.ne'
  have hconv_scale (ξ : ℝ) :
      (u ⋆[ContinuousLinearMap.mul ℂ ℂ] v) (2 * Real.pi * ξ) =
        (2 * Real.pi : ℂ) * (u' ⋆[ContinuousLinearMap.mul ℂ ℂ] v') ξ := by
    simp only [convolution_def, ContinuousLinearMap.mul_apply', u', v']
    have hchg := Measure.integral_comp_mul_left
      (fun τ₁ : ℝ ↦ u τ₁ * v (2 * Real.pi * ξ - τ₁)) (2 * Real.pi)
    rw [abs_of_pos (inv_pos.2 h2pi), Complex.real_smul] at hchg
    have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hchg
    rw [← mul_assoc, show (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 by
      push_cast; field_simp, one_mul] at hmul
    rw [← hmul]; congr 1
    exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; rw [← mul_sub])
  rw [invFourierTime_eq_fourierInv, invFourierTime_eq_fourierInv u,
    invFourierTime_eq_fourierInv v, show (fun ξ ↦ (u ⋆[ContinuousLinearMap.mul ℂ ℂ] v)
      (2 * Real.pi * ξ)) = fun ξ ↦ (2 * Real.pi : ℂ) * (u' ⋆[ContinuousLinearMap.mul ℂ ℂ] v') ξ
      from funext hconv_scale]
  have hpull : 𝓕⁻ (fun ξ ↦ (2 * Real.pi : ℂ) * (u' ⋆[ContinuousLinearMap.mul ℂ ℂ] v') ξ) t =
      (2 * Real.pi : ℂ) * 𝓕⁻ (u' ⋆[ContinuousLinearMap.mul ℂ ℂ] v') t := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hpull, Real.fourierInv_mul_convolution_eq hu' hv' t]; ring

private def modShell (α L : ℝ) (m : ℕ) (k : ℤ) (τ : ℝ) : Prop :=
  (2 : ℝ) ^ m ≤ japBracket (airyMod α L k τ) ∧ japBracket (airyMod α L k τ) < (2 : ℝ) ^ (m + 1)

private theorem measurableSet_modShell (α L : ℝ) (m : ℕ) (k : ℤ) :
    MeasurableSet {τ : ℝ | modShell α L m k τ} :=
  (measurableSet_le measurable_const
    (continuous_japBracket.comp (continuous_airyMod α L k)).measurable).inter
    (measurableSet_lt (continuous_japBracket.comp (continuous_airyMod α L k)).measurable
      measurable_const)

private theorem existsUnique_modShell (α L : ℝ) (k : ℤ) (τ : ℝ) :
    ∃! m : ℕ, modShell α L m k τ := by
  set y : ℝ := japBracket (airyMod α L k τ)
  have hy1 : 1 ≤ y := one_le_japBracket _
  have hex : ∃ n : ℕ, y < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n))⟩
  classical
  set n := Nat.find hex
  have hn_lt : y < (2 : ℝ) ^ n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    rw [Nat.eq_zero_of_le_zero h0, pow_zero] at hn_lt; linarith
  refine ⟨n - 1, ⟨not_lt.1 (Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one)),
    by rw [show n - 1 + 1 = n by omega]; exact hn_lt⟩, fun m ⟨hm1, hm2⟩ ↦ ?_⟩
  have h1 : m ≤ n - 1 := by
    by_contra hgt; push Not at hgt
    have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h2 : n - 1 ≤ m := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (show m + 1 < n by omega) hm2
  omega

private theorem scaledCountMeasure_abs_le {L R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    scaledCountMeasure L {k : ℤ | |scaledFreq L k| ≤ R} ≤ ENNReal.ofReal R := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  set N : ℕ := Nat.floor (L * R)
  have hsub : {k : ℤ | |scaledFreq L k| ≤ R} ⊆ (Finset.Icc (-(N : ℤ)) N : Set ℤ) := fun k hk ↦ by
    simp only [mem_ofPred_eq, scaledFreq_apply, posScale_of_pos hL0, abs_div, abs_of_pos hL0,
      div_le_iff₀ hL0] at hk
    have habs : (k.natAbs : ℝ) ≤ L * R := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; linarith
    have hle : |(k : ℝ)| ≤ (N : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast Nat.le_floor habs
    have h1 : -(N : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (N : ℝ) := abs_le.1 hle
    simp only [Finset.coe_Icc, mem_Icc]
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hcard : ((Finset.Icc (-(N : ℤ)) N).card : ℝ) ≤ 3 * (L * R) := by
    have hc : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    rw [hc]; push_cast
    have hN : (N : ℝ) ≤ L * R := Nat.floor_le (by positivity)
    nlinarith [mul_le_mul hL hR zero_le_one (zero_le_one.trans hL)]
  calc scaledCountMeasure L {k : ℤ | |scaledFreq L k| ≤ R}
      ≤ scaledCountMeasure L (Finset.Icc (-(N : ℤ)) N : Set ℤ) := measure_mono hsub
    _ = ENNReal.ofReal (2 * Real.pi * L)⁻¹ * ((Finset.Icc (-(N : ℤ)) N).card : ℝ≥0∞) := by
        rw [scaledCountMeasure_def, posScale_of_pos hL0, smul_apply, smul_eq_mul,
          Measure.count_apply_finset]
    _ ≤ ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2pi : (3 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith

private theorem shell_to_complex {α L : ℝ} {m : ℕ} {f : ℤ → ℝ → ℝ≥0∞}
    (hf_meas : ∀ k : ℤ, Measurable (f k))
    (hf_supp : ∀ k τ, ¬ modShell α L m k τ → f k τ = 0)
    (hf_fin : l2NormENN L f ≠ ⊤) :
    let u : ℤ → ℝ → ℂ := fun k τ ↦ ((f k τ).toReal : ℂ)
    (∀ k : ℤ, Measurable (u k)) ∧ (∀ k : ℤ, (fun τ ↦ ‖u k τ‖ₑ) =ᵐ[volume] f k) ∧
      (∀ k : ℤ, Integrable (u k) volume) ∧ (∀ k : ℤ, MemLp (u k) 2 volume) ∧
      (∀ k : ℤ, ∫⁻ τ : ℝ, f k τ ^ (2 : ℝ) ≠ ⊤) ∧
      periodicXsbENorm α L 0 (1 / 4) u ^ (2 : ℝ) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ)) * l2NormENN L f ^ (2 : ℝ) := by
  intro u
  have h2pi_ne : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity [posScale_pos L])).ne'
  have hsq_ne_top : l2NormENN L f ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf_fin
  have hk_ne_top (k : ℤ) : ∫⁻ τ : ℝ, f k τ ^ (2 : ℝ) ≠ ⊤ := by
    intro htop
    have hle : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∫⁻ τ : ℝ, f k τ ^ (2 : ℝ) ≤
        l2NormENN L f ^ (2 : ℝ) := by
      rw [l2NormENN_sq, lintegral_scaledCountMeasure]
      exact mul_le_mul_right (le_tsum (fun j ↦ ∫⁻ τ : ℝ, f j τ ^ (2 : ℝ)) k) _
    rw [htop, ENNReal.mul_top h2pi_ne] at hle
    exact hsq_ne_top (top_unique hle)
  have hu_meas (k : ℤ) : Measurable (u k) :=
    Complex.continuous_ofReal.measurable.comp (ENNReal.measurable_toReal.comp (hf_meas k))
  have hf_ae_fin (k : ℤ) : ∀ᵐ τ : ℝ ∂volume, f k τ ≠ ⊤ := by
    have h := ae_lt_top ((hf_meas k).pow_const (2 : ℝ)) (hk_ne_top k)
    filter_upwards [h] with τ hτ htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hτ; exact lt_irrefl _ hτ
  have hu_ae (k : ℤ) : (fun τ ↦ ‖u k τ‖ₑ) =ᵐ[volume] f k := by
    filter_upwards [hf_ae_fin k] with τ hτ
    change ‖((f k τ).toReal : ℂ)‖ₑ = f k τ
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hτ]
  have hu_L2 (k : ℤ) : MemLp (u k) 2 volume := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hu_meas k).aestronglyMeasurable, ENNReal.toReal_ofNat]
    have heq : ∫⁻ τ : ℝ, ‖u k τ‖ₑ ^ (2 : ℝ) = ∫⁻ τ : ℝ, f k τ ^ (2 : ℝ) :=
      lintegral_congr_ae ((hu_ae k).mono fun τ hτ ↦ by dsimp only at hτ ⊢; rw [hτ])
    rw [heq]
    exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hk_ne_top k)).lt_top
  have hu_int (k : ℤ) : Integrable (u k) volume := by
    refine ⟨(hu_meas k).aestronglyMeasurable, ?_⟩
    set ω : ℝ := α * scaledFreq L k ^ 3
    set S : Set ℝ := Icc (ω - (2 : ℝ) ^ (m + 1)) (ω + (2 : ℝ) ^ (m + 1))
    have hle : ∫⁻ τ : ℝ, ‖u k τ‖ₑ ≤ ∫⁻ τ : ℝ, S.indicator (fun _ ↦ 1) τ * f k τ := by
      rw [lintegral_congr_ae (hu_ae k)]
      refine lintegral_mono fun τ ↦ ?_
      by_cases hm : modShell α L m k τ
      · have hmem : τ ∈ S := by
          have habs : |τ - ω| ≤ (2 : ℝ) ^ (m + 1) := by
            rw [← airyMod_apply α L k τ]; exact (abs_le_japBracket _).trans hm.2.le
          exact ⟨by linarith [(abs_le.1 habs).1], by linarith [(abs_le.1 habs).2]⟩
        simp [S, hmem]
      · simp [hf_supp k τ hm]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := S.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator measurableSet_Icc).aemeasurable (hf_meas k).aemeasurable
    have hind : ∫⁻ τ : ℝ, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) τ) ^ (2 : ℝ) =
        ENNReal.ofReal (2 * (2 : ℝ) ^ (m + 1)) := by
      have heq : (fun τ : ℝ ↦ (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) τ) ^ (2 : ℝ)) =
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun τ ↦ by
        by_cases hτ : τ ∈ S <;> simp [hτ]
      rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
      congr 1; ring
    have hfin1 : (∫⁻ τ : ℝ, (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) τ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≠ ⊤ := by
      rw [hind]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hfin2 : (∫⁻ τ : ℝ, f k τ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (hk_ne_top k)
    exact (hle.trans hcs).trans_lt (ENNReal.mul_lt_top hfin1.lt_top hfin2.lt_top)
  refine ⟨hu_meas, hu_ae, hu_int, hu_L2, hk_ne_top, ?_⟩
  rw [periodicXsbENorm_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, l2NormENN_sq, lintegral_scaledCountMeasure, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((hu_ae k).mono fun τ hτ ↦ ?_)
  dsimp only at hτ ⊢; rw [hτ]
  by_cases hm : modShell α L m k τ
  · rw [periodicXsbWeight_apply, scaledFreqWeight_zero_right, one_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_rpow_of_nonneg (japBracket_rpow_nonneg _ _) (by norm_num),
      ← Real.rpow_mul (japBracket_nonneg _), show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (japBracket_nonneg _) hm.2.le (by norm_num))
  · simp [hf_supp k τ hm]

private theorem dyadic_caseA {C₄ : ℝ} (hC₄ : 0 < C₄)
    (hstr4 : ∀ (α' L' : ℝ) (u' : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u' k)) → (∀ k : ℤ, Integrable (u' k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u' k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L') ^
        (2 : ℝ)) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal C₄ * periodicXsbENorm α' L' 0 (1 / 4) u')
    {α L : ℝ} (hL : 1 ≤ L) {m j : ℕ} {f g : ℤ → ℝ → ℝ≥0∞}
    (hf_meas : ∀ k : ℤ, Measurable (f k)) (hg_meas : ∀ k : ℤ, Measurable (g k))
    (hf_supp : ∀ k τ, ¬ modShell α L m k τ → f k τ = 0)
    (hg_supp : ∀ k τ, ¬ modShell α L j k τ → g k τ = 0)
    (hf_fin : l2NormENN L f ≠ ⊤) (hg_fin : l2NormENN L g ≠ ⊤) :
    ∫⁻ k in {k : ℤ | |scaledFreq L k| ≤ ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ)},
      (∫⁻ τ : ℝ, spacetimeConvENN L f g k τ ^ (2 : ℝ)) ∂scaledCountMeasure L ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 3 * C₄ ^ 4 * 2) *
        ((2 : ℝ) ^ m) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (5 / 6 : ℝ)) *
        l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  set M : ℝ := (2 : ℝ) ^ m
  set K : ℝ := (2 : ℝ) ^ j
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  set R : ℝ := K ^ (1 / 3 : ℝ)
  have hR1 : 1 ≤ R := Real.one_le_rpow hK1 (by norm_num)
  obtain ⟨hu_meas, hu_ae, hu_int, hu_L2, hf_k_fin, hu_xsb⟩ :=
    shell_to_complex hf_meas hf_supp hf_fin
  obtain ⟨hv_meas, hv_ae, hv_int, hv_L2, hg_k_fin, hv_xsb⟩ :=
    shell_to_complex hg_meas hg_supp hg_fin
  let u : ℤ → ℝ → ℂ := fun k τ ↦ ((f k τ).toReal : ℂ)
  let v : ℤ → ℝ → ℂ := fun k τ ↦ ((g k τ).toReal : ℂ)
  set A : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ k₁ : ℤ, ‖invFourierTime (u k₁) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L
  set B : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ k₂ : ℤ, ‖invFourierTime (v k₂) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L
  have hA_meas : Measurable A := by
    simp only [A, lintegral_scaledCountMeasure]
    exact measurable_const.mul (measurable_tsum_countable fun k₁ ↦
      ((continuous_invFourierTime (hu_int k₁)).measurable.eNorm).pow_const (2 : ℝ))
  have hB_meas : Measurable B := by
    simp only [B, lintegral_scaledCountMeasure]
    exact measurable_const.mul (measurable_tsum_countable fun k₂ ↦
      ((continuous_invFourierTime (hv_int k₂)).measurable.eNorm).pow_const (2 : ℝ))
  have hk_bound (k : ℤ) :
      ∫⁻ τ : ℝ, spacetimeConvENN L f g k τ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ 3) * ∫⁻ t : ℝ, A t * B t := by
    let w : ℤ → ℝ → ℂ := fun k₁ ↦ u k₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] v (k - k₁)
    have hw_int (k₁ : ℤ) : Integrable (w k₁) volume :=
      (hu_int k₁).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (hv_int (k - k₁))
    have hw_enorm (k₁ : ℤ) (τ : ℝ) :
        w k₁ τ = (((∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)).toReal : ℝ) : ℂ) ∧
          ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁) ≠ ⊤ := by
      have hfin_c : ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁) ≠ ⊤ := by
        have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          (f := f k₁) (g := fun τ₁ ↦ g (k - k₁) (τ - τ₁))
          (hf_meas k₁).aemeasurable
          ((hg_meas (k - k₁)).comp (measurable_const.sub measurable_id)).aemeasurable
        have hsub : ∫⁻ τ₁ : ℝ, g (k - k₁) (τ - τ₁) ^ (2 : ℝ) =
            ∫⁻ τ₂ : ℝ, g (k - k₁) τ₂ ^ (2 : ℝ) :=
          lintegral_sub_left_eq_self (fun τ₂ ↦ g (k - k₁) τ₂ ^ (2 : ℝ)) τ
        rw [hsub] at hcs
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hf_k_fin k₁))
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hg_k_fin (k - k₁)))) hcs
      have h1 : ∀ᵐ τ₁ : ℝ ∂volume, f k₁ τ₁ ≠ ⊤ :=
        (hu_ae k₁).mono fun τ₁ hτ₁ ↦ by dsimp only at hτ₁; rw [← hτ₁]; exact eNorm_ne_top
      have h2' : ∀ᵐ τ₂ : ℝ ∂volume, g (k - k₁) τ₂ ≠ ⊤ :=
        (hv_ae (k - k₁)).mono fun τ₂ hτ₂ ↦ by dsimp only at hτ₂; rw [← hτ₂]; exact eNorm_ne_top
      have h2 : ∀ᵐ τ₁ : ℝ ∂volume, g (k - k₁) (τ - τ₁) ≠ ⊤ :=
        (Measure.measurePreserving_sub_left volume τ).quasiMeasurePreserving.ae h2'
      have hr_int : Integrable (fun τ₁ : ℝ ↦ (f k₁ τ₁).toReal * (g (k - k₁) (τ - τ₁)).toReal)
          volume := by
        refine ⟨((ENNReal.measurable_toReal.comp (hf_meas k₁)).mul
          (ENNReal.measurable_toReal.comp ((hg_meas (k - k₁)).comp
            (measurable_const.sub measurable_id)))).aestronglyMeasurable, ?_⟩
        have hle : ∫⁻ τ₁ : ℝ, ‖(f k₁ τ₁).toReal * (g (k - k₁) (τ - τ₁)).toReal‖ₑ ≤
            ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁) := by
          refine lintegral_mono fun τ₁ ↦ ?_
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
            ENNReal.toReal_nonneg), ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          exact mul_le_mul ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le zero_le zero_le
        exact hle.trans_lt hfin_c.lt_top
      have hre_eq : ∫ τ₁ : ℝ, (f k₁ τ₁).toReal * (g (k - k₁) (τ - τ₁)).toReal =
          (∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hr_int.1]
        congr 1; refine lintegral_congr_ae (h1.and h2 |>.mono fun τ₁ ⟨hτ1, hτ2⟩ ↦ ?_)
        dsimp only; rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hτ1 hτ2)]
      refine ⟨?_, hfin_c⟩
      change ∫ τ₁ : ℝ, ((f k₁ τ₁).toReal : ℂ) * ((g (k - k₁) (τ - τ₁)).toReal : ℂ) = _
      simp_rw [← Complex.ofReal_mul]
      rw [← hre_eq]
      exact Complex.ofRealCLM.integral_comp_comm hr_int
    have hw_L2 (k₁ : ℤ) : MemLp (w k₁) 2 volume := by
      have hB : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ τ : ℝ, ‖w k₁ τ‖ ≤ C₀ := by
        refine ⟨((∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ τ₂ : ℝ, g (k - k₁) τ₂ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg,
          fun τ ↦ ?_⟩
        rw [(hw_enorm k₁ τ).1, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hf_k_fin k₁))
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hg_k_fin (k - k₁)))) ?_
        have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
          (f := f k₁) (g := fun τ₁ ↦ g (k - k₁) (τ - τ₁))
          (hf_meas k₁).aemeasurable
          ((hg_meas (k - k₁)).comp (measurable_const.sub measurable_id)).aemeasurable
        rwa [lintegral_sub_left_eq_self (fun τ₂ ↦ g (k - k₁) τ₂ ^ (2 : ℝ)) τ] at hcs
      obtain ⟨C₀, _, hbound⟩ := hB
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hw_int k₁).1, ENNReal.toReal_ofNat]
      have hle : ∫⁻ τ : ℝ, ‖w k₁ τ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C₀ * ∫⁻ τ : ℝ, ‖w k₁ τ‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun τ ↦ ?_
        rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num,
          ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one, ENNReal.rpow_one]
        exact mul_le_mul_left (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound τ)) _
      exact (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hw_int k₁).2.ne)
          hle)).lt_top
    let S : ℕ → ℝ → ℂ := fun N τ ↦
      ((2 * Real.pi * L)⁻¹ : ℝ) * ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, w k₁ τ
    have hS_int (N : ℕ) : Integrable (S N) volume :=
      (integrable_finsetSum _ fun k₁ _ ↦ hw_int k₁).const_mul _
    have hS_L2 (N : ℕ) : MemLp (S N) 2 volume :=
      (memLp_finsetSum _ fun k₁ _ ↦ hw_L2 k₁).const_mul _
    have hS_enorm (N : ℕ) (τ : ℝ) :
        ‖S N τ‖ₑ = ENNReal.ofReal (2 * Real.pi * L)⁻¹ *
          ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁) := by
      have hsum_real : ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, w k₁ τ =
          ((∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
            (∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)).toReal : ℝ) : ℂ) := by
        push_cast; exact Finset.sum_congr rfl fun k₁ _ ↦ (hw_enorm k₁ τ).1
      simp only [S, hsum_real, ← Complex.ofReal_mul]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
          (fun _ _ ↦ ENNReal.toReal_nonneg)]
      congr 1; exact Finset.sum_congr rfl fun k₁ _ ↦ ENNReal.ofReal_toReal (hw_enorm k₁ τ).2
    have hS_bound (N : ℕ) :
        ∫⁻ τ : ℝ, ‖S N τ‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ 3) * ∫⁻ t : ℝ, A t * B t := by
      have hplan := lintegral_enorm_sq_invFourierTime (hS_int N) (hS_L2 N)
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hsq_eq : ∫⁻ τ : ℝ, ‖S N τ‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ‖invFourierTime (S N) t‖ₑ ^ (2 : ℝ) := by
        rw [hplan, ← mul_assoc, ← ENNReal.ofReal_mul h2pi_pos.le,
          mul_inv_cancel₀ h2pi_pos.ne', ENNReal.ofReal_one, one_mul]
      rw [hsq_eq]
      have hpt (t : ℝ) : ‖invFourierTime (S N) t‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ 2) * (A t * B t) := by
        have hlin : invFourierTime (S N) t = ((2 * Real.pi * L)⁻¹ : ℝ) *
            ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
              (2 * Real.pi : ℂ) * invFourierTime (u k₁) t * invFourierTime (v (k - k₁)) t := by
          rw [invFourierTime_apply]
          dsimp only [S]
          have hpull : (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑τ) *
              (((2 * Real.pi * L)⁻¹ : ℝ) * ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, w k₁ τ)) =
              fun τ ↦ (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) *
                ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ := by
            ext τ; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have hint_term (k₁ : ℤ) :
              Integrable (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ) volume :=
            (hw_int k₁).norm.mono'
              ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (Complex.I * ↑t * ↑τ))
                |>.aestronglyMeasurable.mul (hw_int k₁).1)
              (.of_forall fun τ ↦ by
                rw [norm_mul, show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I
                  by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
          rw [hpull, integral_const_mul,
            integral_finsetSum (f := fun k₁ τ ↦ Complex.exp (Complex.I * ↑t * ↑τ) * w k₁ τ)
              _ fun k₁ _ ↦ hint_term k₁]
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [← invFourierTime_apply]
          exact invFourierTime_convolution (hu_int k₁) (hv_int (k - k₁)) t
        have hle1 : ‖invFourierTime (S N) t‖ₑ ≤ ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ k₁ : ℤ, ‖invFourierTime (u k₁) t‖ₑ * ‖invFourierTime (v (k - k₁)) t‖ₑ
              ∂scaledCountMeasure L := by
          rw [hlin, eNorm_mul, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), lintegral_scaledCountMeasure, posScale_of_pos hL0,
            mul_left_comm]
          refine mul_le_mul_right ?_ _
          calc ‖∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
                (2 * Real.pi : ℂ) * invFourierTime (u k₁) t * invFourierTime (v (k - k₁)) t‖ₑ
              ≤ ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
                  ‖(2 * Real.pi : ℂ) * invFourierTime (u k₁) t * invFourierTime (v (k - k₁)) t‖ₑ :=
                eNorm_sum_le _ _
            _ = ENNReal.ofReal (2 * Real.pi) * ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N,
                  ‖invFourierTime (u k₁) t‖ₑ * ‖invFourierTime (v (k - k₁)) t‖ₑ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
                rw [eNorm_mul, eNorm_mul, ← ofReal_norm (2 * Real.pi : ℂ),
                  show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
                    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
                      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le], mul_assoc]
            _ ≤ ENNReal.ofReal (2 * Real.pi) * ∑' k₁ : ℤ,
                  ‖invFourierTime (u k₁) t‖ₑ * ‖invFourierTime (v (k - k₁)) t‖ₑ :=
                mul_le_mul_right (sum_le_tsum _) _
        have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (scaledCountMeasure L)
          Real.HolderConjugate.two_two
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          (f := fun k₁ : ℤ ↦ ‖invFourierTime (u k₁) t‖ₑ)
          (g := fun k₁ : ℤ ↦ ‖invFourierTime (v (k - k₁)) t‖ₑ)
        have hBshift : ∫⁻ k₁ : ℤ, ‖invFourierTime (v (k - k₁)) t‖ₑ ^ (2 : ℝ)
            ∂scaledCountMeasure L = B t := by
          simp only [B, lintegral_scaledCountMeasure]; congr 1
          let e : ℤ ≃ ℤ := ⟨fun k₁ ↦ k - k₁, fun k₂ ↦ k - k₂, fun _ ↦ by ring, fun _ ↦ by ring⟩
          exact e.tsum_eq fun k₂ ↦ ‖invFourierTime (v k₂) t‖ₑ ^ (2 : ℝ)
        rw [hBshift] at hcs
        have hsq := ENNReal.rpow_le_rpow (hle1.trans (mul_le_mul_right hcs _))
          (by norm_num : (0 : ℝ) ≤ 2)
        refine hsq.trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg h2pi_pos.le (by norm_num), Real.rpow_two]
      calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ t : ℝ, ‖invFourierTime (S N) t‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal (2 * Real.pi) *
              ∫⁻ t : ℝ, ENNReal.ofReal ((2 * Real.pi) ^ 2) * (A t * B t) :=
            mul_le_mul_right (lintegral_mono hpt) _
        _ = ENNReal.ofReal ((2 * Real.pi) ^ 3) * ∫⁻ t : ℝ, A t * B t := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul h2pi_pos.le]; congr 2; ring
    have hsup (τ : ℝ) : spacetimeConvENN L f g k τ ^ (2 : ℝ) = ⨆ N : ℕ, ‖S N τ‖ₑ ^ (2 : ℝ) := by
      rw [← ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; simp_rw [hS_enorm, ← ENNReal.mul_iSup]
      rw [spacetimeConvENN_apply, lintegral_scaledCountMeasure, posScale_of_pos hL0]
      congr 1; rw [tsum_eq_iSup_sum]
      refine le_antisymm (iSup_le fun F ↦ ?_)
        (iSup_le fun N ↦ le_iSup (fun s : Finset ℤ ↦
          ∑ k₁ ∈ s, ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)) (Finset.Icc (-(N : ℤ)) N))
      set N : ℕ := F.sup Int.natAbs
      refine le_iSup_of_le N (Finset.sum_le_sum_of_subset fun k₁ hk₁ ↦ ?_)
      have := Finset.le_sup (f := Int.natAbs) hk₁; rw [Finset.mem_Icc]; omega
    have hmono : Monotone (fun N : ℕ ↦ fun τ : ℝ ↦ ‖S N τ‖ₑ ^ (2 : ℝ)) := fun N₁ N₂ hN τ ↦ by
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [hS_enorm, hS_enorm]
      refine mul_le_mul_right (Finset.sum_le_sum_of_subset fun k₁ hk₁ ↦ ?_) _
      rw [Finset.mem_Icc] at hk₁ ⊢; omega
    have hmeasS (N : ℕ) : Measurable (fun τ : ℝ ↦ ‖S N τ‖ₑ ^ (2 : ℝ)) := by
      have : (fun τ : ℝ ↦ ‖S N τ‖ₑ ^ (2 : ℝ)) = fun τ ↦ (ENNReal.ofReal (2 * Real.pi * L)⁻¹ *
          ∑ k₁ ∈ Finset.Icc (-(N : ℤ)) N, ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁)) ^ (2 : ℝ) :=
        funext fun τ ↦ by rw [hS_enorm]
      rw [this]
      refine (measurable_const.mul (Finset.measurable_sum _ fun k₁ _ ↦ ?_)).pow_const (2 : ℝ)
      exact (((hf_meas k₁).comp measurable_snd).mul
        ((hg_meas (k - k₁)).comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
    rw [lintegral_congr hsup, lintegral_iSup hmeasS hmono]
    exact iSup_le hS_bound
  have hAB : ∫⁻ t : ℝ, A t * B t ≤ ENNReal.ofReal (C₄ ^ 4 * 2 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) *
      l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ) := by
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hA_meas.aemeasurable hB_meas.aemeasurable
    have hA4 : (∫⁻ t : ℝ, A t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C₄ ^ 2 * ((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ)) * l2NormENN L f ^ (2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow (hstr4 α L u hu_meas hu_int) (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hC₄.le (by norm_num), Real.rpow_two] at h1
      calc _ ≤ ENNReal.ofReal (C₄ ^ 2) * periodicXsbENorm α L 0 (1 / 4) u ^ (2 : ℝ) := h1
        _ ≤ ENNReal.ofReal (C₄ ^ 2) *
              (ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ)) * l2NormENN L f ^ (2 : ℝ)) :=
            mul_le_mul_right hu_xsb _
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C₄)]
    have hB4 : (∫⁻ t : ℝ, B t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C₄ ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) * l2NormENN L g ^ (2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow (hstr4 α L v hv_meas hv_int) (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hC₄.le (by norm_num), Real.rpow_two] at h1
      calc _ ≤ ENNReal.ofReal (C₄ ^ 2) * periodicXsbENorm α L 0 (1 / 4) v ^ (2 : ℝ) := h1
        _ ≤ ENNReal.ofReal (C₄ ^ 2) *
              (ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) * l2NormENN L g ^ (2 : ℝ)) :=
            mul_le_mul_right hv_xsb _
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C₄)]
    refine hcs.trans ((mul_le_mul hA4 hB4 zero_le zero_le).trans_eq ?_)
    have h2pow : ((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) =
        2 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by
      rw [pow_succ, pow_succ, Real.mul_rpow (by positivity) (by norm_num),
        Real.mul_rpow (by positivity) (by norm_num)]
      have h22 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.rpow_add two_pos]; norm_num
      calc M ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (K ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ))
          = ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) :=
            by ring
        _ = 2 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) := by rw [h22]
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine congrArg (· * l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ))
      (congrArg ENNReal.ofReal ?_)
    rw [show C₄ ^ 2 * ((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) *
        (C₄ ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) =
        C₄ ^ 4 * (((2 : ℝ) ^ (m + 1)) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) by ring,
      h2pow]; ring
  calc ∫⁻ k in {k : ℤ | |scaledFreq L k| ≤ R},
        (∫⁻ τ : ℝ, spacetimeConvENN L f g k τ ^ (2 : ℝ)) ∂scaledCountMeasure L
      ≤ ∫⁻ _ in {k : ℤ | |scaledFreq L k| ≤ R},
          (ENNReal.ofReal ((2 * Real.pi) ^ 3) * ∫⁻ t : ℝ, A t * B t) ∂scaledCountMeasure L :=
        lintegral_mono fun k ↦ hk_bound k
    _ = ENNReal.ofReal ((2 * Real.pi) ^ 3) * (∫⁻ t : ℝ, A t * B t) *
          scaledCountMeasure L {k : ℤ | |scaledFreq L k| ≤ R} := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ 3) *
          (ENNReal.ofReal (C₄ ^ 4 * 2 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) *
            l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ)) * ENNReal.ofReal R :=
        mul_le_mul (mul_le_mul_right hAB _) (scaledCountMeasure_abs_le hL hR1) zero_le zero_le
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 3 * C₄ ^ 4 * 2) * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) *
          l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ) := by
        have hK56 : K ^ (1 / 2 : ℝ) * R = K ^ (5 / 6 : ℝ) := by
          dsimp only [R]; rw [← Real.rpow_add (zero_lt_one.trans_le hK1)]; norm_num
        rw [mul_right_comm, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine congrArg (· * l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ))
          (congrArg ENNReal.ofReal ?_)
        rw [show (2 * Real.pi) ^ 3 * R * (C₄ ^ 4 * 2 * M ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ)) =
            ((2 * Real.pi) ^ 3 * C₄ ^ 4 * 2) * M ^ (1 / 2 : ℝ) * (K ^ (1 / 2 : ℝ) * R) by ring,
          hK56]

private theorem scaledCountMeasure_Icc_le {L p q : ℝ} (hL : 1 ≤ L) (hpq : p ≤ q) :
    scaledCountMeasure L {k : ℤ | p ≤ scaledFreq L k ∧ scaledFreq L k ≤ q} ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (q - p + 1)) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  set a : ℤ := Int.ceil (L * p)
  set b : ℤ := Int.floor (L * q)
  have hsub : {k : ℤ | p ≤ scaledFreq L k ∧ scaledFreq L k ≤ q} ⊆ (Finset.Icc a b : Set ℤ) := by
    intro k ⟨hk1, hk2⟩
    simp only [scaledFreq_apply, posScale_of_pos hL0, le_div_iff₀ hL0, div_le_iff₀ hL0] at hk1 hk2
    rw [Finset.coe_Icc, mem_Icc]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have hcard : ((Finset.Icc a b).card : ℝ) ≤ L * (q - p) + 1 := by
    rw [Int.card_Icc]
    rcases le_or_gt a (b + 1) with hab | hab
    · have h1 : (((b + 1 - a).toNat : ℤ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      rw [← Int.cast_natCast, h1]
      linarith [Int.floor_le (L * q), Int.le_ceil (L * p)]
    · have h0 : (b + 1 - a).toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [h0, Nat.cast_zero]; nlinarith
  calc scaledCountMeasure L {k : ℤ | p ≤ scaledFreq L k ∧ scaledFreq L k ≤ q}
      ≤ scaledCountMeasure L (Finset.Icc a b : Set ℤ) := measure_mono hsub
    _ = ENNReal.ofReal (2 * Real.pi * L)⁻¹ * ((Finset.Icc a b).card : ℝ≥0∞) := by
        rw [scaledCountMeasure_def, posScale_of_pos hL0, smul_apply, smul_eq_mul,
          Measure.count_apply_finset]
    _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (q - p + 1)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have h1 : (2 * Real.pi * L)⁻¹ * ((Finset.Icc a b).card : ℝ) ≤
            (2 * Real.pi)⁻¹ * (q - p + L⁻¹) := by
          have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ (2 * Real.pi * L)⁻¹)
          refine this.trans_eq ?_; field_simp [hL0.ne']
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem scaledCountMeasure_sq_sub_le {L a c D : ℝ} (hL : 1 ≤ L) (hD : 0 < D) :
    scaledCountMeasure L {k : ℤ | |(scaledFreq L k - a) ^ 2 - c| ≤ D} ≤
      ENNReal.ofReal (Real.pi⁻¹ * (Real.sqrt (2 * D) + 1)) := by
  set r₁ : ℝ := Real.sqrt (max 0 (c - D))
  set r₂ : ℝ := Real.sqrt (max 0 (c + D))
  have hr1_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr12 : r₁ ≤ r₂ := Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith))
  have hdiff : r₂ - r₁ ≤ Real.sqrt (2 * D) := by
    have hsq : (r₂ - r₁) ^ 2 ≤ 2 * D := by
      have hmax : max 0 (c + D) - max 0 (c - D) ≤ 2 * D := by
        simp only [max_def]; split_ifs <;> linarith
      have hr2sq : r₂ ^ 2 = max 0 (c + D) := Real.sq_sqrt (le_max_left 0 _)
      have hr1sq : r₁ ^ 2 = max 0 (c - D) := Real.sq_sqrt (le_max_left 0 _)
      nlinarith
    exact (Real.le_sqrt (sub_nonneg.2 hr12) (by positivity)).2 hsq
  set S₁ : Set ℤ := {k : ℤ | a + r₁ ≤ scaledFreq L k ∧ scaledFreq L k ≤ a + r₂}
  set S₂ : Set ℤ := {k : ℤ | a - r₂ ≤ scaledFreq L k ∧ scaledFreq L k ≤ a - r₁}
  have hsub : {k : ℤ | |(scaledFreq L k - a) ^ 2 - c| ≤ D} ⊆ S₁ ∪ S₂ := fun k hk ↦ by
    simp only [mem_ofPred_eq, abs_le] at hk
    set u : ℝ := scaledFreq L k - a
    have hu1 : max 0 (c - D) ≤ u ^ 2 := max_le (sq_nonneg u) (by linarith)
    have hu2 : u ^ 2 ≤ max 0 (c + D) := (by linarith : u ^ 2 ≤ c + D).trans (le_max_right 0 _)
    have habs1 : r₁ ≤ |u| := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu1
    have habs2 : |u| ≤ r₂ := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu2
    rcases le_or_gt 0 u with hu0 | hu0
    · left; rw [abs_of_nonneg hu0] at habs1 habs2
      exact ⟨by linarith, by linarith⟩
    · right; rw [abs_of_neg hu0] at habs1 habs2
      exact ⟨by linarith, by linarith⟩
  calc scaledCountMeasure L {k : ℤ | |(scaledFreq L k - a) ^ 2 - c| ≤ D}
      ≤ scaledCountMeasure L (S₁ ∪ S₂) := measure_mono hsub
    _ ≤ scaledCountMeasure L S₁ + scaledCountMeasure L S₂ := measure_union_le S₁ S₂
    _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((a + r₂) - (a + r₁) + 1)) +
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * ((a - r₁) - (a - r₂) + 1)) :=
        add_le_add (scaledCountMeasure_Icc_le hL (by linarith))
          (scaledCountMeasure_Icc_le hL (by linarith))
    _ ≤ ENNReal.ofReal (Real.pi⁻¹ * (Real.sqrt (2 * D) + 1)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith))
          (mul_nonneg (by positivity) (by linarith))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (2 * Real.pi)⁻¹ * ((a + r₂) - (a + r₁) + 1) +
            (2 * Real.pi)⁻¹ * ((a - r₁) - (a - r₂) + 1) = Real.pi⁻¹ * (r₂ - r₁ + 1) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem dyadic_caseB {α L : ℝ} (hα : α ≠ 0) (hL : 1 ≤ L) {m j : ℕ} (hjm : j ≤ m)
    {f g : ℤ → ℝ → ℝ≥0∞}
    (hf_meas : ∀ k : ℤ, Measurable (f k)) (hg_meas : ∀ k : ℤ, Measurable (g k))
    (hf_supp : ∀ k τ, ¬ modShell α L m k τ → f k τ = 0)
    (hg_supp : ∀ k τ, ¬ modShell α L j k τ → g k τ = 0) :
    let M : ℝ := (2 : ℝ) ^ m
    let K : ℝ := (2 : ℝ) ^ j
    let C_B : ℝ := 4 * Real.pi⁻¹ * (Real.sqrt (8 / (3 * |α|)) + 1)
    ∫⁻ k in {k : ℤ | K ^ (1 / 3 : ℝ) < |scaledFreq L k|},
      (∫⁻ τ : ℝ, spacetimeConvENN L f g k τ ^ (2 : ℝ)) ∂scaledCountMeasure L ≤
      ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) *
        l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ) := by
  dsimp only
  set M : ℝ := (2 : ℝ) ^ m
  set K : ℝ := (2 : ℝ) ^ j
  set R : ℝ := K ^ (1 / 3 : ℝ)
  set C_B : ℝ := 4 * Real.pi⁻¹ * (Real.sqrt (8 / (3 * |α|)) + 1)
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hKM : K ≤ M := pow_le_pow_right₀ (by norm_num) hjm
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans_le hK1) _
  have hα_pos : 0 < |α| := abs_pos.2 hα
  have hmeas_E (k : ℤ) (hk : R < |scaledFreq L k|) (τ : ℝ) :
      ∫⁻ k₁ : ℤ, (volume {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)})
          ∂scaledCountMeasure L ≤
        ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) := by
    set n : ℝ := scaledFreq L k
    have hn_pos : 0 < |n| := hR_pos.trans hk
    have hn_ne : n ≠ 0 := abs_pos.1 hn_pos
    set c : ℝ := (τ - α * n ^ 3 / 4) / (3 * α * n)
    set D : ℝ := 4 * M / (3 * |α| * R)
    have hD_pos : 0 < D := by positivity
    set S_k : Set ℤ := {k₁ : ℤ | |(scaledFreq L k₁ - n / 2) ^ 2 - c| ≤ D}
    have hfiber (k₁ : ℤ) :
        volume {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)} ≤
          S_k.indicator (fun _ ↦ ENNReal.ofReal (4 * K)) k₁ := by
      by_cases hne : ({τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)}).Nonempty
      · obtain ⟨τ₀, hτ₀m, hτ₀j⟩ := hne
        have hk₁_mem : k₁ ∈ S_k := by
          set n₁ : ℝ := scaledFreq L k₁
          have h1 : |τ₀ - α * n₁ ^ 3| < 2 * M := by
            rw [← airyMod_apply α L k₁ τ₀]
            exact (abs_le_japBracket _).trans_lt (by simpa [pow_succ, mul_comm] using hτ₀m.2)
          have h2 : |τ - τ₀ - α * (n - n₁) ^ 3| < 2 * K := by
            have h := (abs_le_japBracket (airyMod α L (k - k₁) (τ - τ₀))).trans_lt
              (by simpa [pow_succ, mul_comm] using hτ₀j.2)
            rwa [airyMod_apply, scaledFreq_sub] at h
          have hsum : |τ - α * n₁ ^ 3 - α * (n - n₁) ^ 3| < 4 * M := by
            have htri := abs_add_le (τ₀ - α * n₁ ^ 3) (τ - τ₀ - α * (n - n₁) ^ 3)
            rw [show τ₀ - α * n₁ ^ 3 + (τ - τ₀ - α * (n - n₁) ^ 3) =
              τ - α * n₁ ^ 3 - α * (n - n₁) ^ 3 by ring] at htri
            linarith
          have hid : (n₁ - n / 2) ^ 2 - c =
              -(τ - α * n₁ ^ 3 - α * (n - n₁) ^ 3) / (3 * α * n) := by
            dsimp only [c]; field_simp [hα, hn_ne]; ring
          rw [mem_ofPred_eq, hid, abs_div, abs_neg, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          calc |τ - α * n₁ ^ 3 - α * (n - n₁) ^ 3| / (3 * |α| * |n|)
              ≤ (4 * M) / (3 * |α| * |n|) :=
                div_le_div_of_nonneg_right hsum.le (by positivity)
            _ ≤ (4 * M) / (3 * |α| * R) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hk.le (by positivity))
        rw [indicator_of_mem hk₁_mem]
        set center : ℝ := τ - α * scaledFreq L (k - k₁) ^ 3
        have hsub : {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)} ⊆
            Icc (center - 2 * K) (center + 2 * K) := fun τ₁ ⟨_, hj⟩ ↦ by
          have h := (abs_le_japBracket (airyMod α L (k - k₁) (τ - τ₁))).trans hj.2.le
          rw [airyMod_apply, show (2 : ℝ) ^ (j + 1) = 2 * K by rw [pow_succ]; ring] at h
          exact ⟨by linarith [(abs_le.1 h).2], by linarith [(abs_le.1 h).1]⟩
        calc volume {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)}
            ≤ volume (Icc (center - 2 * K) (center + 2 * K)) := measure_mono hsub
          _ = ENNReal.ofReal (4 * K) := by rw [Real.volume_Icc]; congr 1; ring
      · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
    have hsqrt_bound : Real.sqrt (2 * D) + 1 ≤
        (Real.sqrt (8 / (3 * |α|)) + 1) * M ^ (1 / 2 : ℝ) * K ^ (-(1 / 6 : ℝ)) := by
      have h1 : Real.sqrt (2 * D) =
          Real.sqrt (8 / (3 * |α|)) * (M ^ (1 / 2 : ℝ) * K ^ (-(1 / 6 : ℝ))) := by
        have h2D : 2 * D = (8 / (3 * |α|)) * (M * R⁻¹) := by dsimp only [D]; ring
        rw [h2D, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (M * R⁻¹),
          Real.mul_rpow (zero_le_one.trans hM1) (inv_nonneg.2 hR_pos.le), Real.inv_rpow hR_pos.le]
        congr 2; dsimp only [R]
        rw [← Real.rpow_mul (zero_le_one.trans hK1), ← Real.rpow_neg (zero_le_one.trans hK1)]
        congr 1; norm_num
      have hge1 : 1 ≤ M ^ (1 / 2 : ℝ) * K ^ (-(1 / 6 : ℝ)) := by
        have h12 : K ^ (1 / 2 : ℝ) ≤ M ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (zero_le_one.trans hK1) hKM (by norm_num)
        have hK13 : 1 ≤ K ^ (1 / 2 : ℝ) * K ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hK1)]
          exact Real.one_le_rpow hK1 (by norm_num)
        exact hK13.trans (mul_le_mul_of_nonneg_right h12 (by positivity))
      rw [h1]; nlinarith
    calc ∫⁻ k₁ : ℤ, volume {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)}
            ∂scaledCountMeasure L
        ≤ ∫⁻ k₁ : ℤ, S_k.indicator (fun _ ↦ ENNReal.ofReal (4 * K)) k₁ ∂scaledCountMeasure L :=
          lintegral_mono hfiber
      _ = ENNReal.ofReal (4 * K) * scaledCountMeasure L S_k := by
          rw [lintegral_indicator (MeasurableSet.of_discrete), setLIntegral_const]
      _ ≤ ENNReal.ofReal (4 * K) * ENNReal.ofReal (Real.pi⁻¹ * (Real.sqrt (2 * D) + 1)) :=
          mul_le_mul_right (scaledCountMeasure_sq_sub_le hL hD_pos) _
      _ ≤ ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hK56 : K * K ^ (-(1 / 6 : ℝ)) = K ^ (5 / 6 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one K]
            rw [← Real.rpow_add (zero_lt_one.trans_le hK1)]; norm_num
          calc 4 * K * (Real.pi⁻¹ * (Real.sqrt (2 * D) + 1))
              ≤ 4 * K * (Real.pi⁻¹ * ((Real.sqrt (8 / (3 * |α|)) + 1) *
                  M ^ (1 / 2 : ℝ) * K ^ (-(1 / 6 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_bound (by positivity))
                  (by positivity)
            _ = C_B * M ^ (1 / 2 : ℝ) * (K * K ^ (-(1 / 6 : ℝ))) := by dsimp only [C_B]; ring
            _ = C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ) := by rw [hK56]
  have hpt (k : ℤ) (hk : R < |scaledFreq L k|) (τ : ℝ) :
      spacetimeConvENN L f g k τ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) *
          ∫⁻ k₁ : ℤ, (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ))
            ∂scaledCountMeasure L := by
    let E : Set (ℤ × ℝ) := {p | modShell α L m p.1 p.2 ∧ modShell α L j (k - p.1) (τ - p.2)}
    have hE_meas : MeasurableSet E := by
      have hm1 : MeasurableSet {p : ℤ × ℝ | modShell α L m p.1 p.2} := by
        have h : {p : ℤ × ℝ | modShell α L m p.1 p.2} =
            ⋃ k₁ : ℤ, ({k₁} : Set ℤ) ×ˢ {τ₁ : ℝ | modShell α L m k₁ τ₁} := by
          ext ⟨k₁, τ₁⟩; simp
        rw [h]
        exact MeasurableSet.iUnion fun k₁ ↦
          MeasurableSet.prod (MeasurableSet.of_discrete) (measurableSet_modShell α L m k₁)
      have hm2 : MeasurableSet {p : ℤ × ℝ | modShell α L j (k - p.1) (τ - p.2)} := by
        have h : {p : ℤ × ℝ | modShell α L j (k - p.1) (τ - p.2)} =
            ⋃ k₁ : ℤ, ({k₁} : Set ℤ) ×ˢ {τ₁ : ℝ | modShell α L j (k - k₁) (τ - τ₁)} := by
          ext ⟨k₁, τ₁⟩; simp
        rw [h]
        exact MeasurableSet.iUnion fun k₁ ↦ MeasurableSet.prod (MeasurableSet.of_discrete)
          ((measurable_const.sub measurable_id) (measurableSet_modShell α L j (k - k₁)))
      exact hm1.inter hm2
    have hfg_meas : Measurable (fun p : ℤ × ℝ ↦ f p.1 p.2 * g (k - p.1) (τ - p.2)) :=
      measurable_from_prod_countable_right fun k₁ ↦
        (hf_meas k₁).mul ((hg_meas (k - k₁)).comp (measurable_const.sub measurable_id))
    have hprod_meas : Measurable (fun p : ℤ × ℝ ↦
        E.indicator (fun _ ↦ 1) p * (f p.1 p.2 * g (k - p.1) (τ - p.2))) :=
      (measurable_const.indicator hE_meas).mul hfg_meas
    have hconv_eq : spacetimeConvENN L f g k τ =
        ∫⁻ p : ℤ × ℝ, E.indicator (fun _ ↦ 1) p *
          (f p.1 p.2 * g (k - p.1) (τ - p.2)) ∂spacetimeFreqMeasure L := by
      rw [spacetimeFreqMeasure_def, lintegral_prod _ hprod_meas.aemeasurable,
        spacetimeConvENN_apply]
      refine lintegral_congr fun k₁ ↦ lintegral_congr fun τ₁ ↦ ?_
      by_cases hp : (k₁, τ₁) ∈ E
      · simp [hp]
      · simp only [indicator_of_notMem hp, zero_mul]
        rcases not_and_or.1 hp with h1 | h2
        · rw [hf_supp k₁ τ₁ h1, zero_mul]
        · rw [hg_supp (k - k₁) (τ - τ₁) h2, mul_zero]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (spacetimeFreqMeasure L)
      Real.HolderConjugate.two_two (f := E.indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator hE_meas).aemeasurable hfg_meas.aemeasurable
    have hsq := ENNReal.rpow_le_rpow (hconv_eq.le.trans hcs) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    have hE_vol : ∫⁻ p : ℤ × ℝ, (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ^ (2 : ℝ)
        ∂spacetimeFreqMeasure L =
        ∫⁻ k₁ : ℤ, volume {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)}
          ∂scaledCountMeasure L := by
      have hind2 : (fun p : ℤ × ℝ ↦ (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ^ (2 : ℝ)) =
          E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun p ↦ by by_cases hp : p ∈ E <;> simp [hp]
      rw [hind2, spacetimeFreqMeasure_def,
        lintegral_prod _ (measurable_const.indicator hE_meas).aemeasurable]
      refine lintegral_congr fun k₁ ↦ ?_
      have hsec : (fun τ₁ : ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (k₁, τ₁)) =
          {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) := funext fun τ₁ ↦ by
        by_cases h : modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁) <;> simp [E, h]
      have hms : MeasurableSet {τ₁ : ℝ | modShell α L m k₁ τ₁ ∧ modShell α L j (k - k₁) (τ - τ₁)} :=
        (measurableSet_modShell α L m k₁).inter
          ((measurable_const.sub measurable_id) (measurableSet_modShell α L j (k - k₁)))
      rw [hsec, lintegral_indicator hms, setLIntegral_one]
    have hfg2 : ∫⁻ p : ℤ × ℝ, (f p.1 p.2 * g (k - p.1) (τ - p.2)) ^ (2 : ℝ)
        ∂spacetimeFreqMeasure L =
        ∫⁻ k₁ : ℤ, (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ))
          ∂scaledCountMeasure L := by
      rw [spacetimeFreqMeasure_def, lintegral_prod _ (hfg_meas.pow_const (2 : ℝ)).aemeasurable]
      exact lintegral_congr fun k₁ ↦ lintegral_congr fun τ₁ ↦
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hE_vol, hfg2] at hsq
    exact hsq.trans (mul_le_mul_left (hmeas_E k hk τ) _)
  have htonelli : ∫⁻ k : ℤ, (∫⁻ τ : ℝ, ∫⁻ k₁ : ℤ,
        (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ))
        ∂scaledCountMeasure L) ∂scaledCountMeasure L =
      l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ) := by
    simp only [lintegral_scaledCountMeasure, l2NormENN_sq]
    have hswap (k : ℤ) : ∫⁻ τ : ℝ, ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k₁ : ℤ, ∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ) =
        ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∑' k₁ : ℤ,
          (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ)) * (∫⁻ τ₂ : ℝ, g (k - k₁) τ₂ ^ (2 : ℝ)) := by
      have hm_pair (k₁ : ℤ) : Measurable (fun p : ℝ × ℝ ↦
          f k₁ p.2 ^ (2 : ℝ) * g (k - k₁) (p.1 - p.2) ^ (2 : ℝ)) :=
        (((hf_meas k₁).pow_const (2 : ℝ)).comp measurable_snd).mul
          (((hg_meas (k - k₁)).pow_const (2 : ℝ)).comp (measurable_fst.sub measurable_snd))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_tsum fun k₁ ↦ (hm_pair k₁).lintegral_prod_right'.aemeasurable]
      congr 1; refine tsum_congr fun k₁ ↦ ?_
      rw [lintegral_lintegral_swap (hm_pair k₁).aemeasurable]
      have hinner (τ₁ : ℝ) : ∫⁻ τ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ) =
          f k₁ τ₁ ^ (2 : ℝ) * ∫⁻ τ₂ : ℝ, g (k - k₁) τ₂ ^ (2 : ℝ) := by
        have hgm : Measurable (fun τ : ℝ ↦ g (k - k₁) (τ - τ₁) ^ (2 : ℝ)) :=
          ((hg_meas (k - k₁)).comp (measurable_id.sub_const τ₁)).pow_const (2 : ℝ)
        rw [lintegral_const_mul (f k₁ τ₁ ^ (2 : ℝ)) hgm,
          lintegral_sub_right_eq_self (fun τ₂ ↦ g (k - k₁) τ₂ ^ (2 : ℝ)) τ₁]
      simp_rw [hinner]
      exact lintegral_mul_const _ ((hf_meas k₁).pow_const (2 : ℝ))
    simp_rw [hswap, ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have hk_shift (k₁ : ℤ) : (∑' k : ℤ, (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ)) *
        (∫⁻ τ₂ : ℝ, g (k - k₁) τ₂ ^ (2 : ℝ))) =
        (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ)) * ∑' k₂ : ℤ, ∫⁻ τ₂ : ℝ, g k₂ τ₂ ^ (2 : ℝ) := by
      rw [ENNReal.tsum_mul_left]; congr 1
      let e : ℤ ≃ ℤ := Equiv.subRight k₁
      exact e.tsum_eq fun k₂ ↦ ∫⁻ τ₂ : ℝ, g k₂ τ₂ ^ (2 : ℝ)
    simp_rw [hk_shift, ENNReal.tsum_mul_right]; ring
  calc ∫⁻ k in {k : ℤ | R < |scaledFreq L k|},
        (∫⁻ τ : ℝ, spacetimeConvENN L f g k τ ^ (2 : ℝ)) ∂scaledCountMeasure L
      ≤ ∫⁻ k in {k : ℤ | R < |scaledFreq L k|},
          (ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) *
            ∫⁻ τ : ℝ, ∫⁻ k₁ : ℤ,
              (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ))
              ∂scaledCountMeasure L) ∂scaledCountMeasure L := by
        refine setLIntegral_mono' (MeasurableSet.of_discrete) fun k hk ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun τ ↦ hpt k hk τ
    _ ≤ ∫⁻ k : ℤ, (ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) *
          ∫⁻ τ : ℝ, ∫⁻ k₁ : ℤ,
            (∫⁻ τ₁ : ℝ, f k₁ τ₁ ^ (2 : ℝ) * g (k - k₁) (τ - τ₁) ^ (2 : ℝ))
            ∂scaledCountMeasure L) ∂scaledCountMeasure L := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (C_B * M ^ (1 / 2 : ℝ) * K ^ (5 / 6 : ℝ)) *
          l2NormENN L f ^ (2 : ℝ) * l2NormENN L g ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htonelli, ← mul_assoc]

private theorem l2NormENN_eq_zero_spacetimeConv {L : ℝ} {f g : ℤ → ℝ → ℝ≥0∞}
    (hf : ∀ k : ℤ, Measurable (f k)) (h0 : l2NormENN L f = 0) :
    l2NormENN L (spacetimeConvENN L f g) = 0 := by
  have hsq0 : ∫⁻ k : ℤ, (∫⁻ τ : ℝ, f k τ ^ (2 : ℝ)) ∂scaledCountMeasure L = 0 := by
    rw [← l2NormENN_sq, h0, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [lintegral_scaledCountMeasure, mul_eq_zero] at hsq0
  have htsum0 : ∑' k : ℤ, ∫⁻ τ : ℝ, f k τ ^ (2 : ℝ) = 0 :=
    hsq0.resolve_left (ENNReal.ofReal_pos.2 (by positivity [posScale_pos L])).ne'
  have hfa (k : ℤ) : f k =ᵐ[volume] 0 := by
    have hk0 : ∫⁻ τ : ℝ, f k τ ^ (2 : ℝ) = 0 := tsum_eq_zero_iff.1 htsum0 k
    filter_upwards [(lintegral_eq_zero_iff ((hf k).pow_const (2 : ℝ))).1 hk0] with τ hτ
    simpa only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff, two_pos, and_true,
      not_lt.2 (by norm_num : (0 : ℝ) ≤ 2), and_false, or_false] using hτ
  have hconv0 (k : ℤ) (τ : ℝ) : spacetimeConvENN L f g k τ = 0 := by
    rw [spacetimeConvENN_apply, lintegral_scaledCountMeasure]
    have hterm (k₁ : ℤ) : ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁) = 0 :=
      (lintegral_congr_ae ((hfa k₁).mono fun τ₁ hτ₁ ↦ by rw [hτ₁, Pi.zero_apply, zero_mul])).trans
        lintegral_zero
    simp [hterm]
  simp only [l2NormENN, hconv0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

private theorem dyadic_block_bound {C₄ : ℝ} (hC₄ : 0 < C₄)
    (hstr4 : ∀ (α' L' : ℝ) (u' : ℤ → ℝ → ℂ),
      (∀ k : ℤ, Measurable (u' k)) → (∀ k : ℤ, Integrable (u' k) volume) →
      (∫⁻ t : ℝ, (∫⁻ k : ℤ, ‖invFourierTime (u' k) t‖ₑ ^ (2 : ℝ) ∂scaledCountMeasure L') ^
        (2 : ℝ)) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal C₄ * periodicXsbENorm α' L' 0 (1 / 4) u')
    {α L : ℝ} (hα : α ≠ 0) (hL : 1 ≤ L) {m j : ℕ} {f g : ℤ → ℝ → ℝ≥0∞}
    (hf_meas : ∀ k : ℤ, Measurable (f k)) (hg_meas : ∀ k : ℤ, Measurable (g k))
    (hf_supp : ∀ k τ, ¬ modShell α L m k τ → f k τ = 0)
    (hg_supp : ∀ k τ, ¬ modShell α L j k τ → g k τ = 0) :
    let C_blk : ℝ := ((2 * Real.pi) ^ 3 * C₄ ^ 4 * 2 +
      4 * Real.pi⁻¹ * (Real.sqrt (8 / (3 * |α|)) + 1)) ^ (1 / 2 : ℝ)
    l2NormENN L (spacetimeConvENN L f g) ≤
      ENNReal.ofReal (C_blk * (2 : ℝ) ^ (-(|(m : ℝ) - j| / 12)) *
        ((2 : ℝ) ^ m) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ)) *
        l2NormENN L f * l2NormENN L g := by
  dsimp only
  set C_A : ℝ := (2 * Real.pi) ^ 3 * C₄ ^ 4 * 2
  set C_B : ℝ := 4 * Real.pi⁻¹ * (Real.sqrt (8 / (3 * |α|)) + 1)
  set C_blk : ℝ := (C_A + C_B) ^ (1 / 2 : ℝ)
  have hCA_pos : 0 < C_A := by positivity
  have hCB_pos : 0 < C_B := by positivity [Real.sqrt_nonneg (8 / (3 * |α|))]
  have hCblk_pos : 0 < C_blk := Real.rpow_pos_of_pos (add_pos hCA_pos hCB_pos) _
  have hordered {m' j' : ℕ} (hjm : j' ≤ m') {f' g' : ℤ → ℝ → ℝ≥0∞}
      (hf' : ∀ k : ℤ, Measurable (f' k)) (hg' : ∀ k : ℤ, Measurable (g' k))
      (hfs : ∀ k τ, ¬ modShell α L m' k τ → f' k τ = 0)
      (hgs : ∀ k τ, ¬ modShell α L j' k τ → g' k τ = 0) :
      l2NormENN L (spacetimeConvENN L f' g') ≤
        ENNReal.ofReal (C_blk * (2 : ℝ) ^ (-(|(m' : ℝ) - j'| / 12)) *
          ((2 : ℝ) ^ m') ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j') ^ (1 / 3 : ℝ)) *
          l2NormENN L f' * l2NormENN L g' := by
    by_cases hf0 : l2NormENN L f' = 0
    · rw [l2NormENN_eq_zero_spacetimeConv hf' hf0]; exact zero_le
    by_cases hg0 : l2NormENN L g' = 0
    · have hcomm : spacetimeConvENN L f' g' = spacetimeConvENN L g' f' :=
        funext fun k ↦ funext fun τ ↦ spacetimeConvENN_comm L f' g' k τ
      rw [hcomm, l2NormENN_eq_zero_spacetimeConv hg' hg0]; exact zero_le
    have hcoeff_pos : 0 < C_blk * (2 : ℝ) ^ (-(|(m' : ℝ) - j'| / 12)) *
        ((2 : ℝ) ^ m') ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ j') ^ (1 / 3 : ℝ) := by positivity
    by_cases hft : l2NormENN L f' = ⊤
    · rw [hft, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcoeff_pos).ne', ENNReal.top_mul hg0]
      exact le_top
    by_cases hgt : l2NormENN L g' = ⊤
    · rw [hgt, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hcoeff_pos).ne' hf0)]
      exact le_top
    set R : ℝ := ((2 : ℝ) ^ j') ^ (1 / 3 : ℝ)
    set S : Set ℤ := {k : ℤ | |scaledFreq L k| ≤ R}
    have hcompl : Sᶜ = {k : ℤ | R < |scaledFreq L k|} := by ext k; simp [S]
    have hsplit : l2NormENN L (spacetimeConvENN L f' g') ^ (2 : ℝ) ≤
        ENNReal.ofReal ((C_A + C_B) * ((2 : ℝ) ^ m') ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ j') ^ (5 / 6 : ℝ)) * l2NormENN L f' ^ (2 : ℝ) * l2NormENN L g' ^ (2 : ℝ) := by
      rw [l2NormENN_sq, ← lintegral_add_compl _ (MeasurableSet.of_discrete (s := S)), hcompl]
      refine (add_le_add (dyadic_caseA hC₄ hstr4 hL hf' hg' hfs hgs hft hgt)
        (dyadic_caseB hα hL hjm hf' hg' hfs hgs)).trans_eq ?_
      rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine congrArg (· * l2NormENN L f' ^ (2 : ℝ) * l2NormENN L g' ^ (2 : ℝ))
        (congrArg ENNReal.ofReal ?_); ring
    have hhalf := ENNReal.rpow_le_rpow hsplit (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by positivity)] at hhalf
    refine hhalf.trans_eq (congrArg (· * l2NormENN L f' * l2NormENN L g')
      (congrArg ENNReal.ofReal ?_))
    have hm'j' : |(m' : ℝ) - j'| = (m' : ℝ) - j' :=
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hjm))
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
      show (5 / 6 : ℝ) * (1 / 2 : ℝ) = 5 / 12 by norm_num, hm'j']
    simp only [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le,
      show R = (2 : ℝ) ^ ((j' : ℝ) * (1 / 3)) by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]]
    rw [mul_assoc C_blk, mul_assoc C_blk, mul_assoc C_blk]
    refine congrArg (C_blk * ·) ?_
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  rcases le_total j m with hjm | hmj
  · exact hordered hjm hf_meas hg_meas hf_supp hg_supp
  · have hcomm : spacetimeConvENN L f g = spacetimeConvENN L g f :=
      funext fun k ↦ funext fun τ ↦ spacetimeConvENN_comm L f g k τ
    rw [hcomm]
    refine (hordered hmj hg_meas hf_meas hg_supp hf_supp).trans_eq ?_
    rw [mul_right_comm _ (l2NormENN L g) (l2NormENN L f), abs_sub_comm]
    refine congrArg (· * l2NormENN L f * l2NormENN L g) (congrArg ENNReal.ofReal ?_); ring

private theorem tsum_rpow_abs_sub_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal (r ^ |(m : ℝ) - j|) ≤ ENNReal.ofReal (2 * (1 - r)⁻¹) := by
  have hgeom (F : Finset ℕ) : ∑ d ∈ F, ENNReal.ofReal (r ^ d) ≤ ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ pow_nonneg hr0.le d]
    exact ENNReal.ofReal_le_ofReal
      (((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum F fun d _ ↦
        pow_nonneg hr0.le d).trans_eq (tsum_geometric_of_lt_one hr0.le hr1))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ m),
    show (2 : ℝ) * (1 - r)⁻¹ = (1 - r)⁻¹ + (1 - r)⁻¹ by ring,
    ENNReal.ofReal_add (by positivity [sub_pos.2 hr1]) (by positivity [sub_pos.2 hr1])]
  refine add_le_add ?_ ?_
  · have heq : ∑ j ∈ s with j ≤ m, ENNReal.ofReal (r ^ |(m : ℝ) - j|) =
        ∑ d ∈ (s.filter (· ≤ m)).image (fun j ↦ m - j), ENNReal.ofReal (r ^ d) := by
      rw [Finset.sum_image fun a ha b hb h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := (Finset.mem_filter.1 hj).2
      rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hjm)), ← Nat.cast_sub hjm, Real.rpow_natCast]
    rw [heq]; exact hgeom _
  · have heq : ∑ j ∈ s with ¬j ≤ m, ENNReal.ofReal (r ^ |(m : ℝ) - j|) =
        ∑ d ∈ (s.filter (¬· ≤ m)).image (fun j ↦ j - m), ENNReal.ofReal (r ^ d) := by
      rw [Finset.sum_image fun a ha b hb h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmj : m ≤ j := le_of_not_ge (Finset.mem_filter.1 hj).2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hmj)),
        ← Nat.cast_sub hmj, Real.rpow_natCast]
    rw [heq]; exact hgeom _

/-- Bourgain's periodic bilinear $L^2_{\xi,\tau}$ convolution estimate uniform in the period
$L \ge 1$: for any nonzero dispersion coefficient $\alpha \neq 0$, there exists $C > 0$ depending
only on $\alpha$ such that
$\|f *_{k,\tau} g\|_{L^2_{k,\tau}} \le C \|f\|_{X^{0,1/3}_\alpha} \|g\|_{X^{0,1/3}_\alpha}$. -/
theorem exists_eLpNorm_spacetimeConvENN_le_X013 {α : ℝ} (hα : α ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {f g : ℤ → ℝ → ℝ≥0∞},
      (∀ k : ℤ, Measurable (f k)) → (∀ k : ℤ, Measurable (g k)) →
      (∫⁻ k : ℤ, (∫⁻ τ : ℝ, spacetimeConvENN L f g k τ ^ (2 : ℝ)) ∂scaledCountMeasure L) ^
          (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * periodicXsbENormENN α L 0 (1 / 3) f *
          periodicXsbENormENN α L 0 (1 / 3) g := by
  obtain ⟨C₄, hC₄, hstr4⟩ := exists_L4_L2_airy_strichartz
  set C_blk : ℝ := ((2 * Real.pi) ^ 3 * C₄ ^ 4 * 2 +
    4 * Real.pi⁻¹ * (Real.sqrt (8 / (3 * |α|)) + 1)) ^ (1 / 2 : ℝ)
  set r : ℝ := (2 : ℝ) ^ (-(1 / 12 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set S_r : ℝ := 2 * (1 - r)⁻¹
  have hSr_pos : 0 < S_r := by positivity [sub_pos.2 hr1]
  have hCblk_pos : 0 < C_blk := Real.rpow_pos_of_pos
    (add_pos (by positivity) (by positivity [Real.sqrt_nonneg (8 / (3 * |α|))])) _
  refine ⟨C_blk * S_r, mul_pos hCblk_pos hSr_pos, fun {L} hL {f g} hf hg ↦ ?_⟩
  let fm : ℕ → ℤ → ℝ → ℝ≥0∞ := fun m k ↦ {τ | modShell α L m k τ}.indicator (f k)
  let gj : ℕ → ℤ → ℝ → ℝ≥0∞ := fun j k ↦ {τ | modShell α L j k τ}.indicator (g k)
  have hfm_meas (m : ℕ) (k : ℤ) : Measurable (fm m k) :=
    (hf k).indicator (measurableSet_modShell α L m k)
  have hgj_meas (j : ℕ) (k : ℤ) : Measurable (gj j k) :=
    (hg k).indicator (measurableSet_modShell α L j k)
  have hfm_supp (m : ℕ) (k : ℤ) (τ : ℝ) (h : ¬ modShell α L m k τ) : fm m k τ = 0 :=
    indicator_of_notMem h _
  have hgj_supp (j : ℕ) (k : ℤ) (τ : ℝ) (h : ¬ modShell α L j k τ) : gj j k τ = 0 :=
    indicator_of_notMem h _
  have hf_sum (k : ℤ) (τ : ℝ) : f k τ = ∑' m : ℕ, fm m k τ := by
    obtain ⟨m₀, hm₀, huniq⟩ := existsUnique_modShell α L k τ
    rw [tsum_eq_single m₀ fun m hm ↦ indicator_of_notMem (fun h ↦ hm (huniq m h)) _,
      indicator_of_mem hm₀]
  have hg_sum (k : ℤ) (τ : ℝ) : g k τ = ∑' j : ℕ, gj j k τ := by
    obtain ⟨j₀, hj₀, huniq⟩ := existsUnique_modShell α L k τ
    rw [tsum_eq_single j₀ fun j hj ↦ indicator_of_notMem (fun h ↦ hj (huniq j h)) _,
      indicator_of_mem hj₀]
  have hconv_sum (k : ℤ) (τ : ℝ) :
      spacetimeConvENN L f g k τ = ∑' p : ℕ × ℕ, spacetimeConvENN L (fm p.1) (gj p.2) k τ := by
    rw [spacetimeConvENN_apply, lintegral_scaledCountMeasure]
    have hinner (k₁ : ℤ) : ∫⁻ τ₁ : ℝ, f k₁ τ₁ * g (k - k₁) (τ - τ₁) =
        ∑' p : ℕ × ℕ, ∫⁻ τ₁ : ℝ, fm p.1 k₁ τ₁ * gj p.2 (k - k₁) (τ - τ₁) := by
      have hpt (τ₁ : ℝ) : f k₁ τ₁ * g (k - k₁) (τ - τ₁) =
          ∑' p : ℕ × ℕ, fm p.1 k₁ τ₁ * gj p.2 (k - k₁) (τ - τ₁) := by
        calc f k₁ τ₁ * g (k - k₁) (τ - τ₁)
            = (∑' m : ℕ, fm m k₁ τ₁) * ∑' j : ℕ, gj j (k - k₁) (τ - τ₁) := by
                rw [hf_sum k₁ τ₁, hg_sum (k - k₁) (τ - τ₁)]
          _ = ∑' m : ℕ, fm m k₁ τ₁ * ∑' j : ℕ, gj j (k - k₁) (τ - τ₁) :=
              ENNReal.tsum_mul_right.symm
          _ = ∑' m : ℕ, ∑' j : ℕ, fm m k₁ τ₁ * gj j (k - k₁) (τ - τ₁) :=
              tsum_congr fun m ↦ ENNReal.tsum_mul_left.symm
          _ = ∑' p : ℕ × ℕ, fm p.1 k₁ τ₁ * gj p.2 (k - k₁) (τ - τ₁) :=
              (tsum_prod' (f := fun p : ℕ × ℕ ↦ fm p.1 k₁ τ₁ * gj p.2 (k - k₁) (τ - τ₁))).symm
      rw [lintegral_congr hpt]
      exact lintegral_tsum (f := fun p : ℕ × ℕ ↦ fun τ₁ : ℝ ↦
        fm p.1 k₁ τ₁ * gj p.2 (k - k₁) (τ - τ₁)) fun p ↦
        ((hfm_meas p.1 k₁).mul ((hgj_meas p.2 (k - k₁)).comp
          (measurable_const.sub measurable_id))).aemeasurable
    simp_rw [hinner]
    rw [tsum_comm, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun p ↦ by rw [spacetimeConvENN_apply, lintegral_scaledCountMeasure]
  have hmink : l2NormENN L (spacetimeConvENN L f g) ≤
      ∑' p : ℕ × ℕ, l2NormENN L (spacetimeConvENN L (fm p.1) (gj p.2)) := by
    let _ : MeasurableSpace (ℕ × ℕ) := ⊤
    have hmeas_F : Measurable (Function.uncurry fun (q : ℤ × ℝ) (p : ℕ × ℕ) ↦
        spacetimeConvENN L (fm p.1) (gj p.2) q.1 q.2) := by
      refine measurable_from_prod_countable_left fun p ↦
        measurable_from_prod_countable_right fun k ↦
          measurable_spacetimeConvENN L (hfm_meas p.1) (hgj_meas p.2) k
    have hm := TauCeti.lintegral_Lp_lintegral_le (μ := spacetimeFreqMeasure L) (ν := Measure.count)
      (f := fun (q : ℤ × ℝ) (p : ℕ × ℕ) ↦ spacetimeConvENN L (fm p.1) (gj p.2) q.1 q.2)
      hmeas_F.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
    have hlhs : (∫⁻ x : ℤ × ℝ, (∫⁻ p : ℕ × ℕ, spacetimeConvENN L (fm p.1) (gj p.2) x.1 x.2
        ∂Measure.count) ^ (2 : ℝ) ∂spacetimeFreqMeasure L) ^ (1 / 2 : ℝ) =
        l2NormENN L (spacetimeConvENN L f g) := by
      rw [l2NormENN, spacetimeFreqMeasure_def, lintegral_prod _ (by
        have hms (k : ℤ) : Measurable (fun y : ℝ ↦
            (∫⁻ p : ℕ × ℕ, spacetimeConvENN L (fm p.1) (gj p.2) k y ∂Measure.count) ^ (2 : ℝ)) := by
          simp_rw [lintegral_count]
          exact (measurable_tsum_countable fun p : ℕ × ℕ ↦
            measurable_spacetimeConvENN L (hfm_meas p.1) (hgj_meas p.2) k).pow_const (2 : ℝ)
        exact (measurable_from_prod_countable_right hms).aemeasurable)]
      congr 1; refine lintegral_congr fun k ↦ lintegral_congr fun τ ↦ ?_
      rw [lintegral_count, ← hconv_sum]
    have hrhs : ∫⁻ p : ℕ × ℕ, (∫⁻ x : ℤ × ℝ, spacetimeConvENN L (fm p.1) (gj p.2) x.1 x.2 ^
        (2 : ℝ) ∂spacetimeFreqMeasure L) ^ (1 / 2 : ℝ) ∂Measure.count =
        ∑' p : ℕ × ℕ, l2NormENN L (spacetimeConvENN L (fm p.1) (gj p.2)) := by
      rw [lintegral_count]; refine tsum_congr fun p ↦ ?_
      rw [l2NormENN, spacetimeFreqMeasure_def, lintegral_prod _ (by
        exact (measurable_from_prod_countable_right fun k ↦
          (measurable_spacetimeConvENN L (hfm_meas p.1) (hgj_meas p.2) k).pow_const
            (2 : ℝ)).aemeasurable)]
    rw [hlhs, hrhs] at hm; exact hm
  set a : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (((2 : ℝ) ^ m) ^ (1 / 3 : ℝ)) * l2NormENN L (fm m)
  set b : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (1 / 3 : ℝ)) * l2NormENN L (gj j)
  set w : ℕ → ℕ → ℝ≥0∞ := fun m j ↦ ENNReal.ofReal (r ^ (|(m : ℝ) - j| / 2))
  have hterm (p : ℕ × ℕ) : l2NormENN L (spacetimeConvENN L (fm p.1) (gj p.2)) ≤
      ENNReal.ofReal C_blk * ((w p.1 p.2 * a p.1) * (w p.1 p.2 * b p.2)) := by
    refine (dyadic_block_bound hC₄ hstr4 hα hL (hfm_meas p.1) (hgj_meas p.2)
      (hfm_supp p.1) (hgj_supp p.2)).trans_eq ?_
    have hrpow : (2 : ℝ) ^ (-(|(p.1 : ℝ) - p.2| / 12)) =
        r ^ (|(p.1 : ℝ) - p.2| / 2) * r ^ (|(p.1 : ℝ) - p.2| / 2) := by
      rw [← Real.rpow_add hr0, add_halves]; dsimp only [r]
      rw [← Real.rpow_mul two_pos.le]; congr 1; ring
    simp only [a, b, w]
    rw [hrpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  have hschur : ∑' p : ℕ × ℕ, (w p.1 p.2 * a p.1) * (w p.1 p.2 * b p.2) ≤
      ENNReal.ofReal S_r * (∑' m : ℕ, a m ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑' j : ℕ, b j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    let _ : MeasurableSpace (ℕ × ℕ) := ⊤
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure (ℕ × ℕ))
      Real.HolderConjugate.two_two
      (f := fun p : ℕ × ℕ ↦ w p.1 p.2 * a p.1) (g := fun p : ℕ × ℕ ↦ w p.1 p.2 * b p.2)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    simp only [lintegral_count] at hcs
    have hw_sq (m j : ℕ) : w m j ^ (2 : ℝ) = ENNReal.ofReal (r ^ |(m : ℝ) - j|) := by
      dsimp only [w]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_mul hr0.le, div_mul_cancel₀ _ two_ne_zero]
    have hsum1 : ∑' p : ℕ × ℕ, (w p.1 p.2 * a p.1) ^ (2 : ℝ) ≤
        ENNReal.ofReal S_r * ∑' m : ℕ, a m ^ (2 : ℝ) := by
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun m ↦ ?_
      have hterm_sq (j : ℕ) : (w m j * a m) ^ (2 : ℝ) =
          ENNReal.ofReal (r ^ |(m : ℝ) - j|) * a m ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hw_sq]
      simp_rw [hterm_sq, ENNReal.tsum_mul_right]
      exact mul_le_mul_left (tsum_rpow_abs_sub_le hr0 hr1 m) _
    have hsum2 : ∑' p : ℕ × ℕ, (w p.1 p.2 * b p.2) ^ (2 : ℝ) ≤
        ENNReal.ofReal S_r * ∑' j : ℕ, b j ^ (2 : ℝ) := by
      rw [tsum_prod', tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      have hterm_sq (m : ℕ) : (w m j * b j) ^ (2 : ℝ) =
          ENNReal.ofReal (r ^ |(j : ℝ) - m|) * b j ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hw_sq, abs_sub_comm]
      simp_rw [hterm_sq, ENNReal.tsum_mul_right]
      exact mul_le_mul_left (tsum_rpow_abs_sub_le hr0 hr1 j) _
    refine hcs.trans ((mul_le_mul (ENNReal.rpow_le_rpow hsum1 (by positivity))
      (ENNReal.rpow_le_rpow hsum2 (by positivity)) zero_le zero_le).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_mul_mul_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one, mul_assoc]
  have hxsb_bound (h : ℤ → ℝ → ℝ≥0∞) (hh : ∀ k, Measurable (h k)) :
      (∑' m : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ m) ^ (1 / 3 : ℝ)) *
        l2NormENN L (fun k ↦ {τ | modShell α L m k τ}.indicator (h k))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      periodicXsbENormENN α L 0 (1 / 3) h := by
    rw [periodicXsbENormENN_def]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hterm_eq (m : ℕ) : (ENNReal.ofReal (((2 : ℝ) ^ m) ^ (1 / 3 : ℝ)) *
        l2NormENN L (fun k ↦ {τ | modShell α L m k τ}.indicator (h k))) ^ (2 : ℝ) =
        ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, ∫⁻ τ : ℝ,
          ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 / 3 : ℝ)) *
            {τ | modShell α L m k τ}.indicator (h k) τ ^ (2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), l2NormENN_sq, lintegral_scaledCountMeasure,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num,
        mul_left_comm, ← ENNReal.tsum_mul_left]
      congr 1; refine tsum_congr fun k ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    simp_rw [hterm_eq]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    rw [tsum_comm]
    refine tsum_le_tsum fun k ↦ ?_
    have hsum_int : ∑' m : ℕ, ∫⁻ τ : ℝ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 / 3 : ℝ)) *
        {τ | modShell α L m k τ}.indicator (h k) τ ^ (2 : ℝ) =
        ∫⁻ τ : ℝ, ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 / 3 : ℝ)) *
          {τ | modShell α L m k τ}.indicator (h k) τ ^ (2 : ℝ) :=
      (lintegral_tsum (f := fun m τ ↦ ENNReal.ofReal (((2 : ℝ) ^ m) ^ (2 / 3 : ℝ)) *
        {τ | modShell α L m k τ}.indicator (h k) τ ^ (2 : ℝ)) fun m ↦
        (measurable_const.mul (((hh k).indicator
          (measurableSet_modShell α L m k)).pow_const (2 : ℝ))).aemeasurable).symm
    rw [hsum_int]
    refine lintegral_mono fun τ ↦ ?_
    obtain ⟨m₀, hm₀, huniq⟩ := existsUnique_modShell α L k τ
    rw [tsum_eq_single m₀ fun m hm ↦ by
      rw [indicator_of_notMem (fun h ↦ hm (huniq m h)),
        ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]]
    rw [indicator_of_mem hm₀, periodicXsbWeight_apply, scaledFreqWeight_zero_right, one_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.ofReal_rpow_of_nonneg (japBracket_rpow_nonneg _ _) (by norm_num),
      ← Real.rpow_mul (japBracket_nonneg _), show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hm₀.1 (by norm_num))
  calc l2NormENN L (spacetimeConvENN L f g)
      ≤ ∑' p : ℕ × ℕ, l2NormENN L (spacetimeConvENN L (fm p.1) (gj p.2)) := hmink
    _ ≤ ∑' p : ℕ × ℕ, ENNReal.ofReal C_blk * ((w p.1 p.2 * a p.1) * (w p.1 p.2 * b p.2)) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal C_blk * ∑' p : ℕ × ℕ, (w p.1 p.2 * a p.1) * (w p.1 p.2 * b p.2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C_blk * (ENNReal.ofReal S_r * (∑' m : ℕ, a m ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∑' j : ℕ, b j ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := mul_le_mul_right hschur _
    _ = ENNReal.ofReal (C_blk * S_r) * (∑' m : ℕ, a m ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∑' j : ℕ, b j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCblk_pos.le]
    _ ≤ ENNReal.ofReal (C_blk * S_r) * periodicXsbENormENN α L 0 (1 / 3) f *
          periodicXsbENormENN α L 0 (1 / 3) g :=
        mul_le_mul (mul_le_mul_right (hxsb_bound f hf) _) (hxsb_bound g hg) zero_le zero_le

/-- Complex-valued version of Bourgain's periodic $X^{0,1/3}$ bilinear convolution estimate. -/
theorem exists_eLpNorm_spacetimeConv_le_X013 {α : ℝ} (hα : α ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {u v : ℤ → ℝ → ℂ},
      (∀ k : ℤ, Measurable (u k)) → (∀ k : ℤ, Measurable (v k)) →
      (∫⁻ k : ℤ, (∫⁻ τ : ℝ, ‖spacetimeConv L u v k τ‖ₑ ^ (2 : ℝ)) ∂scaledCountMeasure L) ^
          (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * periodicXsbENorm α L 0 (1 / 3) u *
          periodicXsbENorm α L 0 (1 / 3) v := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_spacetimeConvENN_le_X013 hα
  refine ⟨C, hC, fun {L} hL {u v} hu hv ↦ ?_⟩
  rw [periodicXsbENorm_eq_periodicXsbENormENN, periodicXsbENorm_eq_periodicXsbENormENN]
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun k ↦ lintegral_mono fun τ ↦
    ENNReal.rpow_le_rpow (enorm_spacetimeConv_le L u v k τ) (by norm_num)) (by positivity)).trans ?_
  exact hbound hL (fun k ↦ (hu k).eNorm) (fun k ↦ (hv k).eNorm)


end BourgainL4Conv

end MeasureTheory
