module

public import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Basic
public import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Wilton

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Hardy–Littlewood–Lekkerkerker Linear Critical-Zero Lower Bounds

General analytic Hardy–Littlewood–Lekkerkerker method for proving linear $\Omega(T)$ lower bounds on
odd-order zeros on a critical line $\mathrm{Re}(s) = \kappa / 2$ uniformly for all $\kappa > 0$:

1. **Plancherel mean-square bounds**: angular Plancherel on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
   (`plancherel_norm_sq_fourier`), $O(\varepsilon^{-\kappa} H)$ short-interval integral bound
   (`exists_shortIntervalIntegral_sq_le`), and $O(T)$ dyadic bounds from Lekkerkerker estimates
   (`exists_completed_mean_square_le`, `exists_logShifted_mean_square_le`,
   `exists_logShiftedDiff_mean_square_le`).
2. **Sign preservation and Gamma completion**: cancellation-free integration without odd-order
   zeros (`abs_intervalIntegral_mul_eq_of_mul_no_odd_zero`) and Stirling multiplier bounds
   (`gammaMultiplier_spec`).
3. **Master linear zero lower bounds**: quantitative $N_0(T) \ge d T$ and `EReal` `Filter.liminf`
   corollaries (`hardy_littlewood_odd_zero_lower_bound`,
   `hardy_littlewood_odd_zero_ereal_liminf_gt`, `hardy_littlewood_gamma_odd_zero_lower_bound`,
   `hardy_littlewood_gamma_odd_zero_ereal_liminf_gt`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane ENNReal FourierTransform

namespace PaperLib.CriticalLineZeros

/-! ### 1. Upper half-plane ray, short-interval integrals, and angular Plancherel -/

private lemma neg_exp_sub_mul_I_im (ε ξ : ℝ) :
    (-Complex.exp ((ξ : ℂ) - (ε : ℂ) * I)).im = Real.exp ξ * Real.sin ε := by
  rw [sub_eq_add_neg, Complex.exp_add,
    show -((ε : ℂ) * I) = ((-ε : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- Upper half-plane point $z = -\exp(\xi - i\varepsilon) \in \mathbb{H}$ for
$\varepsilon \in (0, \pi)$ and $\xi \in \mathbb{R}$, with imaginary part $e^\xi \sin\varepsilon$. -/
noncomputable def uhpRay (ε ξ : ℝ) (hε : ε ∈ Set.Ioo 0 Real.pi) : ℍ :=
  ⟨-Complex.exp ((ξ : ℂ) - (ε : ℂ) * I), by
    rw [neg_exp_sub_mul_I_im]; exact mul_pos (Real.exp_pos ξ) (Real.sin_pos_of_mem_Ioo hε)⟩

/-- Definitional unfolding of `uhpRay`. -/
theorem uhpRay_def (ε ξ : ℝ) (hε : ε ∈ Set.Ioo 0 Real.pi) :
    uhpRay ε ξ hε = ⟨-Complex.exp ((ξ : ℂ) - (ε : ℂ) * I), by
      rw [neg_exp_sub_mul_I_im]; exact mul_pos (Real.exp_pos ξ) (Real.sin_pos_of_mem_Ioo hε)⟩ := by
  rfl

/-- Complex coercion of `uhpRay ε ξ hε`. -/
@[simp, grind =] theorem coe_uhpRay (ε ξ : ℝ) (hε : ε ∈ Set.Ioo 0 Real.pi) :
    ((uhpRay ε ξ hε : ℍ) : ℂ) = -Complex.exp ((ξ : ℂ) - (ε : ℂ) * I) := by rfl

/-- Imaginary part of `uhpRay ε ξ hε`, equal to $e^\xi \sin\varepsilon$. -/
@[simp, grind =] theorem im_uhpRay (ε ξ : ℝ) (hε : ε ∈ Set.Ioo 0 Real.pi) :
    (uhpRay ε ξ hε).im = Real.exp ξ * Real.sin ε := neg_exp_sub_mul_I_im ε ξ

/-- Concrete evaluation of `uhpRay` at $\varepsilon = \pi / 2$, $\xi = 0$, giving imaginary $1$. -/
theorem im_uhpRay_pi_div_two_zero :
    (uhpRay (Real.pi / 2) 0 (Set.mem_Ioo.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩)).im = 1 :=
  by simp

/-- Weighted short-interval integral
$I_{H,\varepsilon}(t) = \int_t^{t+H} Z(u) e^{(\pi/2 - \varepsilon) u}\,\mathrm{d}u$. -/
noncomputable def shortIntervalIntegral (Z : ℝ → ℝ) (H ε t : ℝ) : ℝ :=
  ∫ u in t..(t + H), Z u * Real.exp ((Real.pi / 2 - ε) * u)

/-- Definitional unfolding of `shortIntervalIntegral`. -/
theorem shortIntervalIntegral_def (Z : ℝ → ℝ) (H ε t : ℝ) :
    shortIntervalIntegral Z H ε t =
      ∫ u in t..(t + H), Z u * Real.exp ((Real.pi / 2 - ε) * u) := by rfl

/-- At zero interval length $H = 0$, `shortIntervalIntegral` vanishes identically. -/
@[simp, grind =] theorem shortIntervalIntegral_zero_length (Z : ℝ → ℝ) (ε t : ℝ) :
    shortIntervalIntegral Z 0 ε t = 0 := by simp [shortIntervalIntegral_def]

/-- Weighted absolute short-interval integral
$J_{H,\varepsilon}(t) = \int_t^{t+H} |Z(u)| e^{(\pi/2 - \varepsilon) u}\,\mathrm{d}u$. -/
noncomputable def shortIntervalAbsIntegral (Z : ℝ → ℝ) (H ε t : ℝ) : ℝ :=
  ∫ u in t..(t + H), |Z u| * Real.exp ((Real.pi / 2 - ε) * u)

/-- Definitional unfolding of `shortIntervalAbsIntegral`. -/
theorem shortIntervalAbsIntegral_def (Z : ℝ → ℝ) (H ε t : ℝ) :
    shortIntervalAbsIntegral Z H ε t =
      ∫ u in t..(t + H), |Z u| * Real.exp ((Real.pi / 2 - ε) * u) := by rfl

/-- At zero interval length $H = 0$, `shortIntervalAbsIntegral` vanishes identically. -/
@[simp, grind =] theorem shortIntervalAbsIntegral_zero_length (Z : ℝ → ℝ) (ε t : ℝ) :
    shortIntervalAbsIntegral Z 0 ε t = 0 := by simp [shortIntervalAbsIntegral_def]

/-- **Angular-frequency Plancherel theorem on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$**: for
$f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, both $\lVert f \rVert^2$ and
$\xi \mapsto \lVert \int_{\mathbb{R}} f(t) e^{-i\xi t}\,\mathrm{d}t \rVert^2$ are integrable, with
$\int_{\mathbb{R}} \lVert f(t) \rVert^2\,\mathrm{d}t = \frac{1}{2\pi} \int_{\mathbb{R}}
\lVert \int_{\mathbb{R}} f(t) e^{-i\xi t}\,\mathrm{d}t \rVert^2\,\mathrm{d}\xi$. -/
theorem plancherel_norm_sq_fourier {f : ℝ → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) ∧
      Integrable (fun ξ : ℝ ↦ ‖∫ t : ℝ, f t * Complex.exp (-I * ξ * t)‖ ^ 2) ∧
      (∫ t : ℝ, ‖f t‖ ^ 2) =
        (1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖∫ t : ℝ, f t * Complex.exp (-I * ξ * t)‖ ^ 2 := by
  have hF₂ : MemLp (𝓕 f) 2 := hf₁.memLp_fourier_two hf₂
  have hf_sq := (memLp_two_iff_integrable_sq_norm hf₂.aestronglyMeasurable).mp hf₂
  have hF_sq := (memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂
  let u : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  have h_inner := Lp.inner_fourier_eq u u
  rw [L2.inner_def, L2.inner_def] at h_inner
  have h_lhs : (∫ w : ℝ, inner ℂ ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) w)
      ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) w)) = ((∫ w : ℝ, ‖𝓕 f w‖ ^ 2 : ℝ) : ℂ) :=
    (integral_congr_ae ((hf₁.coeFn_fourier_toLp hf₂).mono fun w hw ↦ by
      rw [hw, inner_self_eq_norm_sq_to_K]; norm_cast)).trans
      (Complex.ofRealCLM.integral_comp_comm hF_sq)
  have h_rhs : (∫ t : ℝ, inner ℂ (u t) (u t)) = ((∫ t : ℝ, ‖f t‖ ^ 2 : ℝ) : ℂ) :=
    (integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by
      rw [ht, inner_self_eq_norm_sq_to_K]; norm_cast)).trans
      (Complex.ofRealCLM.integral_comp_comm hf_sq)
  have h_planch : (∫ w : ℝ, ‖𝓕 f w‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 :=
    Complex.ofReal_injective (h_lhs.symm.trans (h_inner.trans h_rhs))
  have h_eval : ∀ ξ : ℝ, 𝓕 f ((2 * Real.pi)⁻¹ * ξ) =
      ∫ t : ℝ, f t * Complex.exp (-I * ξ * t) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; field_simp [hpi]
  have h_comp_int : Integrable (fun ξ : ℝ ↦ ‖∫ t : ℝ, f t * Complex.exp (-I * ξ * t)‖ ^ 2) := by
    simpa only [h_eval] using hF_sq.comp_mul_left' (by positivity : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0)
  have h_comp_eq := Measure.integral_comp_mul_left (fun w : ℝ ↦ ‖𝓕 f w‖ ^ 2) (2 * Real.pi)⁻¹
  simp only [inv_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul, h_eval]
    at h_comp_eq
  refine ⟨hf_sq, h_comp_int, ?_⟩
  rw [← h_planch, h_comp_eq]; field_simp [Real.pi_ne_zero]

private lemma integrable_exp_neg_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.exp (-α * |t|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hα 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi)

private lemma memLp_of_continuous_exp_decay {f : ℝ → ℂ} (hf_cont : Continuous f)
    {M α : ℝ} (hα : 0 < α) (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M * Real.exp (-α * |t|)) :
    Integrable f ∧ MemLp f 2 := by
  have hf₁ : Integrable f := ((integrable_exp_neg_abs hα).const_mul M).mono'
    hf_cont.aestronglyMeasurable (Eventually.of_forall hf_bd)
  have hf_sq : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) := by
    refine ((integrable_exp_neg_abs (by positivity : 0 < 2 * α)).const_mul (M ^ 2)).mono'
      (hf_cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf_bd t) 2).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
  exact ⟨hf₁, (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr hf_sq⟩

private lemma exists_exp_decay_of_rapid_decay (B : ℝ) {C ε : ℝ} (hC : 0 < C)
    (hε : ε ∈ Set.Ioo 0 Real.pi) :
    ∃ M > 0, ∃ α > 0, ∀ t : ℝ,
      C * (1 + |t|) ^ B * Real.exp (-(Real.pi / 2) * |t|) *
        Real.exp ((Real.pi / 2 - ε) * t) ≤ M * Real.exp (-α * |t|) := by
  let δ : ℝ := min ε (Real.pi - ε)
  have hδ : 0 < δ := lt_min hε.1 (sub_pos.mpr hε.2)
  let α : ℝ := δ / 2
  have hα : 0 < α := half_pos hδ
  let m : ℕ := ⌈B⌉₊
  let K_p : ℝ := (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * α⁻¹ ^ m)
  refine ⟨C * K_p, by positivity, α, hα, fun t ↦ ?_⟩
  have hexp1 : -(Real.pi / 2) * |t| + (Real.pi / 2 - ε) * t ≤ -δ * |t| := by
    rcases le_total 0 t with ht | ht <;> [rw [abs_of_nonneg ht]; rw [abs_of_nonpos ht]] <;>
      nlinarith [min_le_left ε (Real.pi - ε), min_le_right ε (Real.pi - ε)]
  have h1 : (1 + |t|) ^ B ≤ (1 + |t|) ^ m := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil B)
  have h2 : (1 + |t|) ^ m ≤ (2 : ℝ) ^ m * (1 + |t| ^ m) := by
    have hmax : 1 + |t| ≤ 2 * max 1 |t| := by
      rcases le_total |t| 1 with h | h <;> [rw [max_eq_left h]; rw [max_eq_right h]] <;> linarith
    refine (pow_le_pow_left₀ (by positivity) hmax m).trans ?_
    rw [mul_pow]; gcongr
    rcases le_total |t| 1 with h | h <;> [rw [max_eq_left h, one_pow]; rw [max_eq_right h]] <;>
      linarith [pow_nonneg (abs_nonneg t) m]
  have hpow := Real.pow_div_factorial_le_exp (α * |t|) (by positivity) m
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_pow] at hpow
  have ht_bd : |t| ^ m ≤ (m.factorial : ℝ) * α⁻¹ ^ m * Real.exp (α * |t|) := by
    have _hαm : 0 < α ^ m := pow_pos hα m
    calc |t| ^ m = (α ^ m)⁻¹ * (α ^ m * |t| ^ m) := by field_simp
      _ ≤ (α ^ m)⁻¹ * (Real.exp (α * |t|) * (m.factorial : ℝ)) := by gcongr
      _ = (m.factorial : ℝ) * α⁻¹ ^ m * Real.exp (α * |t|) := by rw [inv_pow]; ring
  have hpoly : (1 + |t|) ^ B ≤ K_p * Real.exp (α * |t|) :=
    h1.trans (h2.trans ((mul_le_mul_of_nonneg_left
      (by linarith [Real.one_le_exp (by positivity : 0 ≤ α * |t|)] :
        1 + |t| ^ m ≤ (1 + (m.factorial : ℝ) * α⁻¹ ^ m) * Real.exp (α * |t|))
      (by positivity)).trans_eq (by dsimp [K_p]; ring)))
  calc C * (1 + |t|) ^ B * Real.exp (-(Real.pi / 2) * |t|) * Real.exp ((Real.pi / 2 - ε) * t)
      = C * (1 + |t|) ^ B * Real.exp (-(Real.pi / 2) * |t| + (Real.pi / 2 - ε) * t) := by
          rw [mul_assoc, ← Real.exp_add]
    _ ≤ C * (K_p * Real.exp (α * |t|)) * Real.exp (-δ * |t|) := by gcongr
    _ = C * K_p * Real.exp (-α * |t|) := by
          rw [show C * (K_p * Real.exp (α * |t|)) * Real.exp (-δ * |t|) =
            C * K_p * (Real.exp (α * |t|) * Real.exp (-δ * |t|)) by ring, ← Real.exp_add]
          congr 2; dsimp [α]; ring

private lemma fourier_shortInterval_eq {f : ℝ → ℂ} (hf_cont : Continuous f)
    {M α H : ℝ} (hM : 0 < M) (hα : 0 < α) (hH : 0 < H)
    (hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M * Real.exp (-α * |t|)) :
    Continuous (fun t : ℝ ↦ ∫ u in t..(t + H), f u) ∧
      (∀ t : ℝ, ‖∫ u in t..(t + H), f u‖ ≤ (H * M * Real.exp (α * H)) * Real.exp (-α * |t|)) ∧
      ∀ ξ : ℝ, (∫ t : ℝ, (∫ u in t..(t + H), f u) * Complex.exp (-I * ξ * t)) =
        (∫ s in (0 : ℝ)..H, Complex.exp (I * ξ * s)) *
          ∫ u : ℝ, f u * Complex.exp (-I * ξ * u) := by
  have hprim : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, f u) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
  have hF_cont : Continuous (fun t : ℝ ↦ ∫ u in t..(t + H), f u) := by
    have h_sub : (fun t : ℝ ↦ ∫ u in t..(t + H), f u) =
        fun t ↦ (∫ u in (0 : ℝ)..(t + H), f u) - ∫ u in (0 : ℝ)..t, f u := funext fun t ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 t) (hf_cont.intervalIntegrable t (t + H)))
    exact h_sub ▸ (hprim.comp (continuous_id.add continuous_const)).sub hprim
  have h_shift_bd : ∀ (t s : ℝ), s ∈ Set.Icc 0 H →
      ‖f (s + t)‖ ≤ (M * Real.exp (α * H)) * Real.exp (-α * |t|) := fun t s hs ↦ by
    have habs : |t| - H ≤ |s + t| := by
      have h1 := abs_add_le (-s) (s + t)
      rw [neg_add_cancel_left, abs_neg] at h1; linarith [abs_of_nonneg hs.1, hs.2]
    calc ‖f (s + t)‖ ≤ M * Real.exp (-α * (|t| - H)) :=
          (hf_bd (s + t)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            hM.le)
      _ = (M * Real.exp (α * H)) * Real.exp (-α * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF_bd : ∀ t : ℝ, ‖∫ u in t..(t + H), f u‖ ≤
      (H * M * Real.exp (α * H)) * Real.exp (-α * |t|) := fun t ↦ by
    have hcomp := intervalIntegral.integral_comp_add_right f t (a := 0) (b := H)
    simp only [zero_add, add_comm H t] at hcomp; rw [← hcomp]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      h_shift_bd t s (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hH.le ▸ hs))).trans_eq
      (by rw [sub_zero, abs_of_pos hH]; ring)
  refine ⟨hF_cont, hF_bd, fun ξ ↦ ?_⟩
  let μH : Measure ℝ := volume.restrict (Set.Ioc 0 H)
  let G : ℝ × ℝ → ℂ := fun p ↦ f (p.2 + p.1) * Complex.exp (-I * ξ * p.1)
  have hG_int : Integrable G (volume.prod μH) := by
    refine (((integrable_exp_neg_abs hα).const_mul (M * Real.exp (α * H))).mul_prod
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).mono'
      (by fun_prop : Continuous G).aestronglyMeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_restrict_mem measurableSet_Ioc)] with ⟨t, s⟩ hs
    dsimp [G]; rw [norm_mul, show -I * (ξ : ℂ) * (t : ℂ) = (-(ξ * t) : ℝ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    exact h_shift_bd t s (Set.Ioc_subset_Icc_self hs)
  have h_lhs : (∫ t : ℝ, (∫ u in t..(t + H), f u) * Complex.exp (-I * ξ * t)) =
      ∫ t : ℝ, ∫ s : ℝ, G (t, s) ∂μH := integral_congr_ae (Eventually.of_forall fun t ↦ by
    have hcomp := intervalIntegral.integral_comp_add_right f t (a := 0) (b := H)
    simp only [zero_add, add_comm H t] at hcomp; dsimp only
    rw [← hcomp, intervalIntegral.integral_of_le hH.le, ← integral_mul_const])
  rw [h_lhs, ← integral_prod G hG_int, integral_prod_symm G hG_int]
  have h_inner : ∀ s : ℝ, (∫ t : ℝ, G (t, s)) =
      Complex.exp (I * ξ * s) * ∫ u : ℝ, f u * Complex.exp (-I * ξ * u) := fun s ↦ by
    have h_alg : ∀ t : ℝ, G (t, s) = Complex.exp (I * ξ * s) *
        (f (t + s) * Complex.exp (-I * ξ * ((t + s : ℝ) : ℂ))) := fun t ↦ by
      dsimp [G]; rw [add_comm s t, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [h_alg, integral_const_mul]; congr 1
    exact integral_add_right_eq_self (fun u : ℝ ↦ f u * Complex.exp (-I * ξ * (u : ℂ))) s
  simp_rw [h_inner]; rw [integral_mul_const, ← intervalIntegral.integral_of_le hH.le]

private lemma integral_norm_sq_short_kernel {H : ℝ} (hH : 0 < H) :
    Integrable (fun ξ : ℝ ↦ ‖∫ s in (0 : ℝ)..H, Complex.exp (I * ξ * s)‖ ^ 2) ∧
      (∫ ξ : ℝ, ‖∫ s in (0 : ℝ)..H, Complex.exp (I * ξ * s)‖ ^ 2) = 2 * Real.pi * H := by
  let S : Set ℝ := Set.Ioc (-H) 0
  let χ : ℝ → ℂ := S.indicator 1
  have hχ₁ : Integrable χ := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have h2 : (fun t : ℝ ↦ ‖χ t‖ ^ 2) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; by_cases ht : t ∈ S <;> simp [χ, ht]
  have hχ₂ : MemLp χ 2 := (memLp_two_iff_integrable_sq_norm hχ₁.aestronglyMeasurable).mpr <|
    h2 ▸ (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  obtain ⟨_, hK_int, hK_eq⟩ := plancherel_norm_sq_fourier hχ₁ hχ₂
  have h_eval : ∀ ξ : ℝ, (∫ s : ℝ, χ s * Complex.exp (-I * ξ * s)) =
      ∫ u in (0 : ℝ)..H, Complex.exp (I * ξ * u) := fun ξ ↦ by
    have h1 : (fun s : ℝ ↦ χ s * Complex.exp (-I * ξ * s)) =
        S.indicator (fun s : ℝ ↦ Complex.exp (-I * ξ * s)) := by
      ext s; by_cases hs : s ∈ S <;> simp [χ, hs]
    have hneg := intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ Complex.exp (-I * ξ * s)) (a := 0) (b := H)
    simp only [neg_zero] at hneg
    rw [h1, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -H ≤ (0 : ℝ)), ← hneg]
    exact intervalIntegral.integral_congr fun u _ ↦ by congr 1; push_cast; ring
  have h_norm_sq : (∫ t : ℝ, ‖χ t‖ ^ 2) = H := by
    rw [h2, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by linarith : -H ≤ (0 : ℝ)), zero_sub, neg_neg]
  simp_rw [h_eval] at hK_int hK_eq
  refine ⟨hK_int, ?_⟩
  rw [h_norm_sq] at hK_eq
  calc (∫ ξ : ℝ, ‖∫ u in (0 : ℝ)..H, Complex.exp (I * ξ * u)‖ ^ 2)
      = 2 * Real.pi * ((1 / (2 * Real.pi)) *
          ∫ ξ : ℝ, ‖∫ u in (0 : ℝ)..H, Complex.exp (I * ξ * u)‖ ^ 2) := by
          field_simp [Real.pi_ne_zero]
    _ = 2 * Real.pi * H := by rw [← hK_eq]

private lemma inv_sin_rpow_le {ε c : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (hc : 0 ≤ c) :
    1 / (Real.sin ε) ^ c ≤ (Real.pi / 2) ^ c * ε ^ (-c) := by
  have hε_pos : 0 < ε := hε.1
  calc 1 / (Real.sin ε) ^ c ≤ 1 / ((2 / Real.pi) * ε) ^ c :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (Real.rpow_le_rpow (by positivity) (Real.mul_le_sin hε_pos.le hε.2.le) hc)
    _ = (Real.pi / 2) ^ c * ε ^ (-c) := by
        rw [Real.mul_rpow (by positivity) hε_pos.le, one_div, mul_inv,
          ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_neg hε_pos.le]

/-- **$L^2(\mathbb{R})$ mean-square bound for $I_{H,\varepsilon}(t)$**: from rapid decay of $Z$ and
an $O((\mathrm{Im}\,w)^{-\kappa/2})$ upper half-plane bound ($\kappa > 0$),
$\int_{\mathbb{R}} I_{H,\varepsilon}(t)^2\,\mathrm{d}t \le K_1 \varepsilon^{-\kappa} H$. -/
theorem exists_shortIntervalIntegral_sq_le {Z : ℝ → ℝ} (hZ_cont : Continuous Z)
    (hZ_decay : ∃ C_Z > 0, ∃ B_Z : ℝ,
      ∀ t : ℝ, |Z t| ≤ C_Z * (1 + |t|) ^ B_Z * Real.exp (-(Real.pi / 2) * |t|))
    {κ C_F A_g : ℝ} {g : ℍ → ℂ} (hκ : 0 < κ) (hCF : 0 < C_F) (hAg : 0 < A_g)
    (hg_bound : ∀ w : ℍ, ‖g w‖ ≤ A_g / w.im ^ (κ / 2))
    (hZ_fourier : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ),
      ‖∫ t : ℝ, (Z t : ℂ) * Real.exp ((Real.pi / 2 - ε) * t) * Complex.exp (-I * ξ * t)‖ ≤
        C_F * Real.exp ((κ / 2) * ξ) *
          ‖g (uhpRay ε ξ ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩)‖) :
    ∃ K₁ > 0, ∀ {H ε : ℝ}, 0 < H → ε ∈ Set.Ioo 0 (Real.pi / 2) →
      Integrable (fun t : ℝ ↦ (shortIntervalIntegral Z H ε t) ^ 2) ∧
        (∫ t : ℝ, (shortIntervalIntegral Z H ε t) ^ 2) ≤ K₁ * ε ^ (-κ) * H := by
  obtain ⟨C_Z, hCZ, B_Z, hZ_bd⟩ := hZ_decay
  let K₁ : ℝ := (C_F * A_g) ^ 2 * (Real.pi / 2) ^ κ
  refine ⟨K₁, by positivity, fun {H ε} hH hε ↦ ?_⟩
  have hε_pi : ε ∈ Set.Ioo 0 Real.pi := ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩
  obtain ⟨M, hM, α, hα, hexp_bd⟩ := exists_exp_decay_of_rapid_decay B_Z hCZ hε_pi
  let f : ℝ → ℂ := fun t ↦ (Z t : ℂ) * Real.exp ((Real.pi / 2 - ε) * t)
  have hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M * Real.exp (-α * |t|) := fun t ↦ by
    dsimp [f]; rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (hZ_bd t) (Real.exp_pos _).le).trans (hexp_bd t)
  obtain ⟨hF_cont, hF_bd, hF_four⟩ := fourier_shortInterval_eq (by fun_prop) hM hα hH hf_bd
  have hF_eq : ∀ t : ℝ, (∫ u in t..(t + H), f u) = (shortIntervalIntegral Z H ε t : ℂ) := fun t ↦ by
    rw [shortIntervalIntegral_def, ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp [f]
  obtain ⟨hI₁, hI₂⟩ := memLp_of_continuous_exp_decay hF_cont hα hF_bd
  obtain ⟨hI_sq, hhat_int, hplanch⟩ := plancherel_norm_sq_fourier hI₁ hI₂
  obtain ⟨hK_int, hK_val⟩ := integral_norm_sq_short_kernel hH
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_mem_Ioo hε_pi
  have hpt : ∀ ξ : ℝ, ‖∫ t : ℝ, (∫ u in t..(t + H), f u) * Complex.exp (-I * ξ * t)‖ ^ 2 ≤
      (K₁ * ε ^ (-κ)) * ‖∫ s in (0 : ℝ)..H, Complex.exp (I * ξ * s)‖ ^ 2 := fun ξ ↦ by
    rw [hF_four ξ, norm_mul, mul_pow]
    have hg_xi : C_F * Real.exp ((κ / 2) * ξ) * ‖g (uhpRay ε ξ hε_pi)‖ ≤
        C_F * A_g / (Real.sin ε) ^ (κ / 2) := by
      calc C_F * Real.exp ((κ / 2) * ξ) * ‖g (uhpRay ε ξ hε_pi)‖
          ≤ C_F * Real.exp ((κ / 2) * ξ) * (A_g / (Real.exp ξ * Real.sin ε) ^ (κ / 2)) := by
              rw [← im_uhpRay ε ξ hε_pi]; gcongr; exact hg_bound _
        _ = C_F * A_g / (Real.sin ε) ^ (κ / 2) := by
              rw [Real.mul_rpow (Real.exp_pos ξ).le hsin_pos.le, ← Real.exp_mul, mul_comm ξ (κ / 2)]
              have hexp_ne : Real.exp (κ / 2 * ξ) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hexp_ne]
    have hsin_pow : (C_F * A_g / (Real.sin ε) ^ (κ / 2)) ^ 2 ≤ K₁ * ε ^ (-κ) := by
      have hsq : ((Real.sin ε) ^ (κ / 2)) ^ 2 = (Real.sin ε) ^ κ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsin_pos.le]; congr 1; push_cast; ring
      rw [div_pow, hsq, show (C_F * A_g) ^ 2 / (Real.sin ε) ^ κ =
        (C_F * A_g) ^ 2 * (1 / (Real.sin ε) ^ κ) by ring]
      exact (mul_le_mul_of_nonneg_left (inv_sin_rpow_le hε hκ.le) (by positivity)).trans_eq
        (by dsimp [K₁]; ring)
    have hfour_sq : ‖∫ u : ℝ, f u * Complex.exp (-I * ξ * u)‖ ^ 2 ≤ K₁ * ε ^ (-κ) :=
      (pow_le_pow_left₀ (norm_nonneg _) ((hZ_fourier ε hε ξ).trans hg_xi) 2).trans hsin_pow
    nlinarith [sq_nonneg ‖∫ s in (0 : ℝ)..H, Complex.exp (I * ξ * s)‖]
  have hnorm_real : (fun t : ℝ ↦ ‖∫ u in t..(t + H), f u‖ ^ 2) =
      fun t : ℝ ↦ (shortIntervalIntegral Z H ε t) ^ 2 := by
    ext t; rw [hF_eq t, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_real] at hI_sq hplanch
  refine ⟨hI_sq, hplanch.trans_le ?_⟩
  exact (mul_le_mul_of_nonneg_left (integral_mono hhat_int (hK_int.const_mul _) hpt)
    (by positivity)).trans_eq (by rw [integral_const_mul, hK_val]; field_simp [Real.pi_ne_zero])

/-! ### 2. Log-shifted $\psi$ / $\Psi(t)$ dyadic mean-square bounds -/

/-- Vertical log-shifted difference
$\Psi_H(t) = a_r^{-1} (-i) (r^{\kappa/2 + it}\psi(\kappa/2 + it) -
r^{\kappa/2 + i(t+H)}\psi(\kappa/2 + i(t+H)))$. -/
noncomputable def logShiftedDiff (ψ : ℂ → ℂ) (a_r : ℂ) (r : ℕ) (κ H t : ℝ) : ℂ :=
  a_r⁻¹ * ((-I) * ((r : ℂ) ^ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
      ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) -
    (r : ℂ) ^ (((κ / 2 : ℝ) : ℂ) + ((t + H : ℝ) : ℂ) * I) *
      ψ (((κ / 2 : ℝ) : ℂ) + ((t + H : ℝ) : ℂ) * I)))

/-- Definitional unfolding of `logShiftedDiff`. -/
theorem logShiftedDiff_def (ψ : ℂ → ℂ) (a_r : ℂ) (r : ℕ) (κ H t : ℝ) :
    logShiftedDiff ψ a_r r κ H t =
      a_r⁻¹ * ((-I) * ((r : ℂ) ^ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
          ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) -
        (r : ℂ) ^ (((κ / 2 : ℝ) : ℂ) + ((t + H : ℝ) : ℂ) * I) *
          ψ (((κ / 2 : ℝ) : ℂ) + ((t + H : ℝ) : ℂ) * I))) := by rfl

/-- At zero interval length $H = 0$, `logShiftedDiff` vanishes identically. -/
@[simp, grind =]
theorem logShiftedDiff_zero_length (ψ : ℂ → ℂ) (a_r : ℂ) (r : ℕ) (κ t : ℝ) :
    logShiftedDiff ψ a_r r κ 0 t = 0 := by simp [logShiftedDiff_def]

private lemma continuous_logShiftedDiff {ψ : ℂ → ℂ} {a_r : ℂ} {r : ℕ} {κ : ℝ} (hr : 1 ≤ r)
    (hψ_cont : Continuous fun t : ℝ ↦ ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)) (H : ℝ) :
    Continuous (logShiftedDiff ψ a_r r κ H) := by
  have h1 : Continuous (fun u : ℝ ↦ (r : ℂ) ^ (((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I)) :=
    continuous_const.cpow (by fun_prop) fun _ ↦
      Complex.ofReal_mem_slitPlane.mpr (by positivity : (0 : ℝ) < r)
  unfold logShiftedDiff
  exact continuous_const.mul (continuous_const.mul ((h1.mul hψ_cont).sub
    ((h1.comp (continuous_id.add continuous_const)).mul
      (hψ_cont.comp (continuous_id.add continuous_const)))))

private lemma exp_linear_sub_exp_le {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) :
    let u₀ : ℝ := max 0 (Real.log ((κ + 1) / B))
    ∀ u : ℝ, 0 ≤ u → κ * u - B * Real.exp u ≤ (κ + 1) * u₀ - u := by
  intro u₀ u _hu
  have _hu₀_nn : 0 ≤ u₀ := le_max_left _ _
  by_cases hle : u ≤ u₀
  · nlinarith [show 0 ≤ B * Real.exp u by positivity]
  · push Not at hle
    have hlog : Real.log ((κ + 1) / B) ≤ u₀ := le_max_right _ _
    have h1 := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity)] at h1
    have hBe : κ + 1 ≤ B * Real.exp u₀ := by linarith [(div_le_iff₀ hB).mp h1]
    have hlin : 1 + (u - u₀) ≤ Real.exp (u - u₀) := by linarith [Real.add_one_le_exp (u - u₀)]
    have hprod := (mul_le_mul hBe hlin (by linarith) (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, add_sub_cancel])
    nlinarith

/-- **Mean-square bound for a completed log-shifted function $\Phi$ from Lekkerkerker bounds**:
from exponential decay at large $\mathrm{Im}\,z$ and
$O((\mathrm{Im}\,z)^{-\kappa/2} (\log(1/\mathrm{Im}\,z))^{-1})$ growth at small $\mathrm{Im}\,z$,
$\int_{\mathbb{R}} \lVert \Phi(t) \rVert^2 e^{(\pi - 2\varepsilon) t}\,\mathrm{d}t \le
D \varepsilon^{-\kappa}$ for $\varepsilon \in (0, \pi/2)$. -/
theorem exists_completed_mean_square_le {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    {Φ : ℝ → ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_decay : ∃ C_Φ > 0, ∃ B_Φ : ℝ,
      ∀ t : ℝ, ‖Φ t‖ ≤ C_Φ * (1 + |t|) ^ B_Φ * Real.exp (-(Real.pi / 2) * |t|))
    {g₁ : ℍ → ℂ}
    (hg₁_large : ∀ y₀ > 0, ∃ C₁ > 0, ∀ z : ℍ, y₀ ≤ z.im →
      ‖g₁ z‖ ≤ C₁ * Real.exp (-(2 * Real.pi * z.im / lam)))
    (hg₁_small : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ C₂ > 0, ∀ z : ℍ, z.im < η →
      ‖g₁ z‖ ≤ C₂ / (z.im ^ (κ / 2) * Real.log (1 / z.im)))
    {C_M : ℝ} (hCM : 0 < C_M)
    (hΦ_fourier : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ),
      ‖∫ t : ℝ, Φ t * Real.exp ((Real.pi / 2 - ε) * t) * Complex.exp (-I * ξ * t)‖ ≤
        C_M * Real.exp ((κ / 2) * ξ) *
          ‖g₁ (uhpRay ε ξ ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩)‖) :
    ∃ D > 0, ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 (Real.pi / 2) →
      Integrable (fun t : ℝ ↦ ‖Φ t‖ ^ 2 * Real.exp ((Real.pi - 2 * ε) * t)) ∧
        (∫ t : ℝ, ‖Φ t‖ ^ 2 * Real.exp ((Real.pi - 2 * ε) * t)) ≤ D * ε ^ (-κ) := by
  obtain ⟨C_Φ, hCΦ, B_Φ, hΦ_bd⟩ := hΦ_decay
  obtain ⟨η, hη, C₂, hC₂, hsmall⟩ := hg₁_small
  have hη_pos : 0 < η := hη.1
  obtain ⟨C₁, hC₁, hlarge⟩ := hg₁_large η hη_pos
  let c_η : ℝ := -Real.log η
  have hc_η : 0 < c_η := neg_pos.mpr (Real.log_neg hη_pos hη.2)
  let B : ℝ := 4 * Real.pi * η / lam
  have hB_pos : 0 < B := by positivity
  let u₀ : ℝ := max 0 (Real.log ((κ + 1) / B))
  let W : ℝ → ℝ := fun x ↦ C₂ ^ 2 * (c_η ^ 2 + x ^ 2)⁻¹ +
    C₁ ^ 2 * η ^ κ * Real.exp ((κ + 1) * u₀) * Real.exp (-|x|)
  have hW_int : Integrable W := by
    have heq : (fun x : ℝ ↦ (c_η ^ 2 + x ^ 2)⁻¹) =
        fun x : ℝ ↦ c_η⁻¹ ^ 2 * (1 + (c_η⁻¹ * x) ^ 2)⁻¹ := by
      ext x; have hc_ne : c_η ≠ 0 := hc_η.ne'; field_simp [hc_ne]
    have h1 : Integrable (fun x : ℝ ↦ (c_η ^ 2 + x ^ 2)⁻¹) :=
      heq ▸ (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc_η.ne')).const_mul _
    have h2 : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
      simpa only [neg_one_mul] using integrable_exp_neg_abs one_pos
    exact (h1.const_mul _).add (h2.const_mul _)
  let I_W : ℝ := max 1 (∫ x : ℝ, W x)
  let D : ℝ := (1 / (2 * Real.pi)) * C_M ^ 2 * (Real.pi / 2) ^ κ * I_W
  refine ⟨D, by positivity, fun {ε} hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_pi : ε ∈ Set.Ioo 0 Real.pi := ⟨hε_pos, hε.2.trans (by linarith [Real.pi_pos])⟩
  obtain ⟨M, _, α, hα, hexp_bd⟩ := exists_exp_decay_of_rapid_decay B_Φ hCΦ hε_pi
  let f : ℝ → ℂ := fun t ↦ Φ t * Real.exp ((Real.pi / 2 - ε) * t)
  have hf_bd : ∀ t : ℝ, ‖f t‖ ≤ M * Real.exp (-α * |t|) := fun t ↦ by
    dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (hΦ_bd t) (Real.exp_pos _).le).trans (hexp_bd t)
  obtain ⟨hf₁, hf₂⟩ := memLp_of_continuous_exp_decay (by fun_prop) hα hf_bd
  obtain ⟨hf_sq, hhat_int, hplanch⟩ := plancherel_norm_sq_fourier hf₁ hf₂
  have hnorm_f_sq : (fun t : ℝ ↦ ‖f t‖ ^ 2) =
      fun t : ℝ ↦ ‖Φ t‖ ^ 2 * Real.exp ((Real.pi - 2 * ε) * t) := by
    ext t; dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [hnorm_f_sq] at hf_sq hplanch
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_mem_Ioo hε_pi
  let ξ₀ : ℝ := Real.log (η / Real.sin ε)
  have hexp_ξ₀ : Real.exp ξ₀ * Real.sin ε = η := by
    rw [Real.exp_log (div_pos hη.1 hsin_pos), div_mul_cancel₀ _ hsin_pos.ne']
  have hpt : ∀ ξ : ℝ, ‖∫ t : ℝ, f t * Complex.exp (-I * ξ * t)‖ ^ 2 ≤
      (C_M ^ 2 / (Real.sin ε) ^ κ) * W (ξ - ξ₀) := fun ξ ↦ by
    let z : ℍ := uhpRay ε ξ hε_pi
    have hz_im : z.im = η * Real.exp (ξ - ξ₀) := by
      calc z.im = Real.exp (ξ₀ + (ξ - ξ₀)) * Real.sin ε := by rw [im_uhpRay]; congr 2; ring
        _ = η * Real.exp (ξ - ξ₀) := by rw [Real.exp_add, mul_right_comm, hexp_ξ₀]
    have hsq_exp : (Real.exp ((κ / 2) * ξ)) ^ 2 = Real.exp (κ * ξ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine ((pow_le_pow_left₀ (norm_nonneg _) (hΦ_fourier ε hε ξ) 2).trans_eq
      (by rw [mul_pow, mul_pow, hsq_exp, mul_assoc])).trans ?_
    have hg_W : Real.exp (κ * ξ) * ‖g₁ z‖ ^ 2 ≤ (1 / (Real.sin ε) ^ κ) * W (ξ - ξ₀) := by
      by_cases hlt : ξ < ξ₀
      · have him_lt : z.im < η :=
          hz_im ▸ mul_lt_of_lt_one_right hη.1 (Real.exp_lt_one_iff.mpr (by linarith))
        have hlog_eq : Real.log (1 / z.im) = c_η + (ξ₀ - ξ) := by
          rw [one_div, Real.log_inv, hz_im, Real.log_mul hη.1.ne' (Real.exp_pos _).ne',
            Real.log_exp]; dsimp [c_η]; ring
        have hlog_pos : 0 < Real.log (1 / z.im) := by rw [hlog_eq]; linarith
        have hg_bd := hsmall z him_lt
        have him_pow : (z.im ^ (κ / 2)) ^ 2 = Real.exp (κ * ξ) * (Real.sin ε) ^ κ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul z.im_pos.le,
            show κ / 2 * (2 : ℕ) = κ by push_cast; ring, im_uhpRay,
            Real.mul_rpow (Real.exp_pos ξ).le hsin_pos.le, ← Real.exp_mul, mul_comm ξ κ]
        have hexp_ne : Real.exp (κ * ξ) ≠ 0 := (Real.exp_pos _).ne'
        have hW_ge : C₂ ^ 2 * (c_η ^ 2 + (ξ - ξ₀) ^ 2)⁻¹ ≤ W (ξ - ξ₀) := by
          dsimp [W]; linarith [show 0 ≤ C₁ ^ 2 * η ^ κ * Real.exp ((κ + 1) * u₀) *
            Real.exp (-|ξ - ξ₀|) by positivity]
        calc Real.exp (κ * ξ) * ‖g₁ z‖ ^ 2
            ≤ Real.exp (κ * ξ) * (C₂ / (z.im ^ (κ / 2) * Real.log (1 / z.im))) ^ 2 := by gcongr
          _ = (1 / (Real.sin ε) ^ κ) * (C₂ ^ 2 * ((Real.log (1 / z.im)) ^ 2)⁻¹) := by
              rw [div_pow, mul_pow, him_pow]; field_simp [hexp_ne]
          _ ≤ (1 / (Real.sin ε) ^ κ) * W (ξ - ξ₀) := mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by rw [hlog_eq]; nlinarith))
                (by positivity)).trans hW_ge) (by positivity)
      · have _hge : ξ₀ ≤ ξ := not_lt.mp hlt
        have hg_bd := hlarge z
          (hz_im ▸ le_mul_of_one_le_right hη.1.le (Real.one_le_exp (by linarith)))
        have hlin := exp_linear_sub_exp_le hκ hB_pos (ξ - ξ₀) (by linarith)
        have hexp_xi : Real.exp (κ * ξ) = (η / Real.sin ε) ^ κ * Real.exp (κ * (ξ - ξ₀)) := by
          rw [show κ * ξ = κ * ξ₀ + κ * (ξ - ξ₀) by ring, Real.exp_add, mul_comm κ ξ₀,
            Real.exp_mul, Real.exp_log (div_pos hη.1 hsin_pos)]
        have h1 : Real.exp (κ * (ξ - ξ₀)) *
            Real.exp ((2 : ℕ) * -(2 * Real.pi * (η * Real.exp (ξ - ξ₀)) / lam)) =
            Real.exp (κ * (ξ - ξ₀) - B * Real.exp (ξ - ξ₀)) := by
          rw [← Real.exp_add]; congr 1; dsimp [B]; ring
        have hW_ge : C₁ ^ 2 * η ^ κ * Real.exp ((κ + 1) * u₀) * Real.exp (-|ξ - ξ₀|) ≤
            W (ξ - ξ₀) := by
          dsimp [W]; linarith [show 0 ≤ C₂ ^ 2 * (c_η ^ 2 + (ξ - ξ₀) ^ 2)⁻¹ by positivity]
        calc Real.exp (κ * ξ) * ‖g₁ z‖ ^ 2
            ≤ Real.exp (κ * ξ) * (C₁ * Real.exp (-(2 * Real.pi * z.im / lam))) ^ 2 := by gcongr
          _ = (1 / (Real.sin ε) ^ κ) * (C₁ ^ 2 * η ^ κ *
                Real.exp (κ * (ξ - ξ₀) - B * Real.exp (ξ - ξ₀))) := by
              rw [hexp_xi, Real.div_rpow hη.1.le hsin_pos.le, mul_pow, ← Real.exp_nat_mul, hz_im,
                div_eq_mul_inv (η ^ κ), show η ^ κ * ((Real.sin ε) ^ κ)⁻¹ *
                  Real.exp (κ * (ξ - ξ₀)) *
                  (C₁ ^ 2 * Real.exp ((2 : ℕ) * -(2 * Real.pi * (η * Real.exp (ξ - ξ₀)) / lam))) =
                  (1 / (Real.sin ε) ^ κ) * (C₁ ^ 2 * η ^ κ * (Real.exp (κ * (ξ - ξ₀)) *
                    Real.exp ((2 : ℕ) * -(2 * Real.pi * (η * Real.exp (ξ - ξ₀)) / lam)))) by ring,
                h1]
          _ ≤ (1 / (Real.sin ε) ^ κ) *
                (C₁ ^ 2 * η ^ κ * Real.exp ((κ + 1) * u₀) * Real.exp (-|ξ - ξ₀|)) :=
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin)
                (by positivity)) (by positivity)).trans_eq
                (by rw [abs_of_nonneg (by linarith : 0 ≤ ξ - ξ₀), sub_eq_add_neg,
                  Real.exp_add]; ring)
          _ ≤ (1 / (Real.sin ε) ^ κ) * W (ξ - ξ₀) :=
              mul_le_mul_of_nonneg_left hW_ge (by positivity)
    exact (mul_le_mul_of_nonneg_left hg_W (sq_nonneg C_M)).trans_eq (by ring)
  refine ⟨hf_sq, hplanch.trans_le ?_⟩
  have hsin_pow := inv_sin_rpow_le hε hκ.le
  calc (1 / (2 * Real.pi)) * ∫ ξ : ℝ, ‖∫ t : ℝ, f t * Complex.exp (-I * ξ * t)‖ ^ 2
      ≤ (1 / (2 * Real.pi)) * C_M ^ 2 * (1 / (Real.sin ε) ^ κ) * ∫ x : ℝ, W x :=
        (mul_le_mul_of_nonneg_left
          (integral_mono hhat_int ((hW_int.comp_sub_right ξ₀).const_mul _) hpt)
          (by positivity)).trans_eq
          (by rw [integral_const_mul, integral_sub_right_eq_self W ξ₀]; ring)
    _ ≤ D * ε ^ (-κ) := by
        have hIW_nn : 0 ≤ ∫ x : ℝ, W x := integral_nonneg fun x ↦ by dsimp [W]; positivity
        have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hsin_pow
          (by positivity : 0 ≤ (1 / (2 * Real.pi)) * C_M ^ 2))
          (le_max_right 1 (∫ x : ℝ, W x)) hIW_nn (by positivity)
        exact h3.trans_eq (by dsimp [D, I_W]; ring)

private lemma rpow_ge_min_const_mul (γ : ℝ) {T u c : ℝ} (hT : 0 < T) (hc : 1 ≤ c)
    (hu_lo : T ≤ u) (hu_hi : u ≤ c * T) :
    min 1 (c ^ γ) * T ^ γ ≤ u ^ γ := by
  rcases le_total 0 γ with hγ | hγ
  · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (one_mul _)).trans (Real.rpow_le_rpow hT.le hu_lo hγ)
  · exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (Real.mul_rpow (by positivity) hT.le).symm).trans
      (Real.rpow_le_rpow_of_nonpos (hT.trans_le hu_lo) hu_hi hγ)

/-- **Dyadic $L^2([T, 2T])$ mean-square bound for $\psi(\kappa/2 + it)$**: combining
`exists_completed_mean_square_le` at $\varepsilon = 1/T$ with a Stirling-type lower bound on $\Phi$,
$\int_T^{2T} \lVert \psi(\kappa/2 + it) \rVert^2\,\mathrm{d}t \le C_\psi T$ for $T \ge T_2$. -/
theorem exists_logShifted_mean_square_le {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    {ψ : ℂ → ℂ} (hψ_cont : Continuous fun t : ℝ ↦ ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I))
    {Φ : ℝ → ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_decay : ∃ C_Φ > 0, ∃ B_Φ : ℝ,
      ∀ t : ℝ, ‖Φ t‖ ≤ C_Φ * (1 + |t|) ^ B_Φ * Real.exp (-(Real.pi / 2) * |t|))
    (hΦ_lb : ∃ A₀ > 0, ∃ T₁ ≥ (1 : ℝ), ∀ t : ℝ, T₁ ≤ |t| →
      A₀ * |t| ^ (κ / 2 - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) *
        ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ ‖Φ t‖)
    {g₁ : ℍ → ℂ}
    (hg₁_large : ∀ y₀ > 0, ∃ C₁ > 0, ∀ z : ℍ, y₀ ≤ z.im →
      ‖g₁ z‖ ≤ C₁ * Real.exp (-(2 * Real.pi * z.im / lam)))
    (hg₁_small : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ C₂ > 0, ∀ z : ℍ, z.im < η →
      ‖g₁ z‖ ≤ C₂ / (z.im ^ (κ / 2) * Real.log (1 / z.im)))
    {C_M : ℝ} (hCM : 0 < C_M)
    (hΦ_fourier : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ),
      ‖∫ t : ℝ, Φ t * Real.exp ((Real.pi / 2 - ε) * t) * Complex.exp (-I * ξ * t)‖ ≤
        C_M * Real.exp ((κ / 2) * ξ) *
          ‖g₁ (uhpRay ε ξ ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩)‖) :
    ∃ C_ψ > 0, ∃ T₂ ≥ (1 : ℝ), ∀ {T : ℝ}, T₂ ≤ T →
      ∫ t in T..(2 * T), ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ C_ψ * T := by
  obtain ⟨D, hD, hmean⟩ := exists_completed_mean_square_le hκ hlam hΦ_cont hΦ_decay
    hg₁_large hg₁_small hCM hΦ_fourier
  obtain ⟨A₀, hA₀, T₁, hT₁, hlb⟩ := hΦ_lb
  let c₂ : ℝ := min 1 ((2 : ℝ) ^ (κ - 1))
  have _hc₂ : 0 < c₂ := lt_min zero_lt_one (by positivity)
  let A : ℝ := A₀ ^ 2 * Real.exp (-4) * c₂
  have hA : 0 < A := by positivity
  refine ⟨D / A, div_pos hD hA, max T₁ (4 / Real.pi), hT₁.trans (le_max_left _ _), fun {T} hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith [hT₁]) ((le_max_left _ _).trans hT)
  obtain ⟨hint_Φ, hbd_Φ⟩ := hmean (ε := 1 / T) ⟨by positivity, by
    rw [div_lt_div_iff₀ hT_pos two_pos]
    linarith [(div_le_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans hT), Real.pi_pos]⟩
  have h_pt : ∀ t ∈ Set.Icc T (2 * T),
      A * T ^ (κ - 1) * ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        ‖Φ t‖ ^ 2 * Real.exp ((Real.pi - 2 * (1 / T)) * t) := fun t ht ↦ by
    have ht_pos : 0 < t := hT_pos.trans_le ht.1
    have hsq := pow_le_pow_left₀ (by positivity)
      (hlb t (by rw [abs_of_pos ht_pos]; exact ((le_max_left _ _).trans hT).trans ht.1)) 2
    rw [abs_of_pos ht_pos] at hsq
    have hpow_t : (t ^ (κ / 2 - 1 / 2)) ^ 2 = t ^ (κ - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
    have hexp_t : (Real.exp (-(Real.pi / 2) * t)) ^ 2 *
        Real.exp ((Real.pi - 2 * (1 / T)) * t) = Real.exp (-(2 * t / T)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hexp_ge : Real.exp (-4) ≤ Real.exp (-(2 * t / T)) := Real.exp_le_exp.mpr
      (by linarith [(div_le_iff₀ hT_pos).mpr (by linarith [ht.2] : 2 * t ≤ 4 * T)])
    have hrpow_ge := rpow_ge_min_const_mul (κ - 1) hT_pos one_le_two ht.1 ht.2
    calc A * T ^ (κ - 1) * ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2
        = A₀ ^ 2 * (c₂ * T ^ (κ - 1)) * Real.exp (-4) *
            ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 := by dsimp [A]; ring
      _ ≤ A₀ ^ 2 * t ^ (κ - 1) * Real.exp (-(2 * t / T)) *
            ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 := by gcongr
      _ = (A₀ * t ^ (κ / 2 - 1 / 2) * Real.exp (-(Real.pi / 2) * t) *
            ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖) ^ 2 *
            Real.exp ((Real.pi - 2 * (1 / T)) * t) := by
          rw [mul_pow, mul_pow, mul_pow, hpow_t, ← hexp_t]; ring
      _ ≤ ‖Φ t‖ ^ 2 * Real.exp ((Real.pi - 2 * (1 / T)) * t) := by gcongr
  have h_int_sub :
      A * T ^ (κ - 1) * ∫ t in T..(2 * T), ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        D * T ^ κ := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    exact ((setIntegral_mono_on
      (((hψ_cont.norm.pow 2).const_mul _).intervalIntegrable (μ := volume) T (2 * T) |>.1)
      hint_Φ.integrableOn measurableSet_Ioc fun t ht ↦ h_pt t (Set.Ioc_subset_Icc_self ht)).trans
      (setIntegral_le_integral (s := Set.Ioc T (2 * T)) hint_Φ
        (Eventually.of_forall fun _ ↦ by positivity))).trans (hbd_Φ.trans_eq
          (by rw [one_div, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le, neg_neg]))
  rw [← le_div_iff₀' (by positivity : 0 < A * T ^ (κ - 1))] at h_int_sub
  exact h_int_sub.trans_eq (by
    rw [show D * T ^ κ / (A * T ^ (κ - 1)) = (D / A) * (T ^ κ / T ^ (κ - 1)) by ring,
      ← Real.rpow_sub hT_pos, show κ - (κ - 1) = 1 by ring, Real.rpow_one])

/-- **Dyadic $L^2([T, 2T])$ mean-square bound for $\Psi_H(t)$**: for $1 \le r$ and $a_r \neq 0$, a
dyadic $O(T)$ bound on $\psi$ implies $\int_T^{2T} \lVert \Psi_H(t) \rVert^2\,\mathrm{d}t \le K_4 T$
uniformly for $H > 0$ and $T \ge \max(T_2, H)$. -/
theorem exists_logShiftedDiff_mean_square_le {κ : ℝ} {ψ : ℂ → ℂ} {a_r : ℂ} {r : ℕ}
    (hr : 1 ≤ r) (har : a_r ≠ 0)
    (hψ_cont : Continuous fun t : ℝ ↦ ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I))
    {C_ψ T₂ : ℝ} (hCψ : 0 < C_ψ) (hT₂ : 1 ≤ T₂)
    (hψ_mean : ∀ {T : ℝ}, T₂ ≤ T →
      ∫ t in T..(2 * T), ‖ψ (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ C_ψ * T) :
    ∃ K₄ > 0, ∀ {H T : ℝ}, 0 < H → max T₂ H ≤ T →
      ∫ t in T..(2 * T), ‖logShiftedDiff ψ a_r r κ H t‖ ^ 2 ≤ K₄ * T := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have _har_pos : 0 < ‖a_r‖ := norm_pos_iff.mpr har
  let K₄ : ℝ := 8 * (r : ℝ) ^ κ / ‖a_r‖ ^ 2 * C_ψ
  refine ⟨K₄, by positivity, fun {H T} hH hT ↦ ?_⟩
  have hT_T₂ : T₂ ≤ T := (le_max_left _ _).trans hT
  have hT_H : H ≤ T := (le_max_right _ _).trans hT
  let γ : ℝ → ℂ := fun u ↦ ((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I
  let g : ℝ → ℝ := fun u ↦ ‖ψ (γ u)‖ ^ 2
  have hg_cont : Continuous g := hψ_cont.norm.pow 2
  have hg_shift_cont : Continuous (fun t : ℝ ↦ g (t + H)) :=
    hg_cont.comp (continuous_id.add continuous_const)
  have hpt : ∀ t : ℝ, ‖logShiftedDiff ψ a_r r κ H t‖ ^ 2 ≤
      (2 * (r : ℝ) ^ κ / ‖a_r‖ ^ 2) * (g t + g (t + H)) := fun t ↦ by
    have hnr : ∀ u : ℝ, ‖(r : ℂ) ^ (γ u)‖ = (r : ℝ) ^ (κ / 2) := fun u ↦ by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]; simp [γ]
    rw [logShiftedDiff_def, norm_mul, norm_mul, norm_inv, norm_neg, Complex.norm_I, one_mul,
      mul_pow]
    change ‖a_r‖⁻¹ ^ 2 * ‖(r : ℂ) ^ (γ t) * ψ (γ t) - (r : ℂ) ^ (γ (t + H)) * ψ (γ (t + H))‖ ^ 2 ≤ _
    have htri : ‖(r : ℂ) ^ (γ t) * ψ (γ t) - (r : ℂ) ^ (γ (t + H)) * ψ (γ (t + H))‖ ≤
        (r : ℝ) ^ (κ / 2) * (‖ψ (γ t)‖ + ‖ψ (γ (t + H))‖) :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul, hnr t, hnr (t + H), ← mul_add])
    have hsq_sum : (‖ψ (γ t)‖ + ‖ψ (γ (t + H))‖) ^ 2 ≤ 2 * (g t + g (t + H)) := by
      dsimp [g]; nlinarith [sq_nonneg (‖ψ (γ t)‖ - ‖ψ (γ (t + H))‖)]
    have hr_sq : ((r : ℝ) ^ (κ / 2)) ^ 2 = (r : ℝ) ^ κ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; push_cast; ring
    calc ‖a_r‖⁻¹ ^ 2 * ‖(r : ℂ) ^ (γ t) * ψ (γ t) - (r : ℂ) ^ (γ (t + H)) * ψ (γ (t + H))‖ ^ 2
        ≤ ‖a_r‖⁻¹ ^ 2 * ((r : ℝ) ^ (κ / 2) * (‖ψ (γ t)‖ + ‖ψ (γ (t + H))‖)) ^ 2 := by gcongr
      _ = (r : ℝ) ^ κ / ‖a_r‖ ^ 2 * (‖ψ (γ t)‖ + ‖ψ (γ (t + H))‖) ^ 2 := by
          rw [mul_pow, hr_sq, inv_pow, div_eq_mul_inv]; ring
      _ ≤ (2 * (r : ℝ) ^ κ / ‖a_r‖ ^ 2) * (g t + g (t + H)) :=
          (mul_le_mul_of_nonneg_left hsq_sum (by positivity)).trans_eq (by ring)
  have h_shift_int : ∫ t in T..(2 * T), g (t + H) ≤ 3 * C_ψ * T := by
    rw [intervalIntegral.integral_comp_add_right g H, intervalIntegral.integral_of_le
      (by linarith : T + H ≤ 2 * T + H)]
    have hsub : Set.Ioc (T + H) (2 * T + H) ⊆ Set.Ioc T (4 * T) :=
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h_mono := setIntegral_mono_set ((hg_cont.intervalIntegrable (μ := volume) T (4 * T)).1)
      (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity) hsub.eventuallySubset
    rw [← intervalIntegral.integral_of_le (by linarith : T ≤ 4 * T),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable T (2 * T))
        (hg_cont.intervalIntegrable (2 * T) (4 * T)),
      show (4 : ℝ) * T = 2 * (2 * T) by ring] at h_mono
    linarith [hψ_mean hT_T₂, hψ_mean (by linarith : T₂ ≤ 2 * T)]
  have h_sum_int : ∫ t in T..(2 * T), (g t + g (t + H)) ≤ 4 * C_ψ * T := by
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable T (2 * T))
      (hg_shift_cont.intervalIntegrable T (2 * T))]
    linarith [hψ_mean hT_T₂, h_shift_int]
  exact (intervalIntegral.integral_mono_on (by linarith)
    (((continuous_logShiftedDiff hr hψ_cont H).norm.pow 2).intervalIntegrable T (2 * T))
    (((hg_cont.add hg_shift_cont).const_mul _).intervalIntegrable T (2 * T))
    fun t _ ↦ hpt t).trans ((intervalIntegral.integral_const_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left h_sum_int (by positivity)).trans_eq (by dsimp [K₄]; ring)))

/-! ### 3. Nonvanishing multiplier sign preservation and Gamma completion -/

private lemma continuous_real_of_mul_on_line {F h : ℂ → ℂ} {Z : ℝ → ℝ} {c₀ : ℂ} {σ : ℝ}
    (hF : Differentiable ℂ F) (hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ}) (hc₀ : c₀ ≠ 0)
    (hZ : ∀ t : ℝ, c₀ * (Z t : ℂ) = h ((σ : ℂ) + (t : ℂ) * I) * F ((σ : ℂ) + (t : ℂ) * I)) :
    Continuous Z := by
  have hcomp : Continuous (fun t : ℝ ↦ (Z t : ℂ)) := continuous_iff_continuousAt.mpr fun t₀ ↦ by
    let γ : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * I
    have hγ : Continuous γ := by fun_prop
    have heq : (fun t : ℝ ↦ (Z t : ℂ)) = fun t : ℝ ↦ c₀⁻¹ * (h (γ t) * F (γ t)) := by
      ext t; dsimp [γ]; rw [← hZ t, ← mul_assoc, inv_mul_cancel₀ hc₀, one_mul]
    exact heq ▸ continuousAt_const.mul (((hh_an (γ t₀) (by simp [γ])).continuousAt.comp
      hγ.continuousAt).mul (hF.continuous.continuousAt.comp hγ.continuousAt))
  exact (Complex.continuous_re.comp hcomp).congr fun _ ↦ by simp

private lemma exists_local_factor_of_mul_on_line {F h : ℂ → ℂ} {Z : ℝ → ℝ} {c₀ : ℂ} {σ : ℝ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ}) (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0)
    (hc₀ : c₀ ≠ 0)
    (hZ : ∀ t : ℝ, c₀ * (Z t : ℂ) = h ((σ : ℂ) + (t : ℂ) * I) * F ((σ : ℂ) + (t : ℂ) * I))
    (t₀ : ℝ) :
    ∃ w : ℝ → ℝ, ContinuousAt w t₀ ∧ w t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀,
      Z t = (t - t₀) ^ analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I) * w t := by
  obtain ⟨s, hs⟩ := hne
  let γ : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * I
  let z₀ : ℂ := γ t₀
  let n : ℕ := analyticOrderNatAt F z₀
  have hFan : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF.analyticAt z
  have htop : analyticOrderAt F z₀ ≠ ⊤ :=
    hFan.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s)
      (Set.mem_univ z₀) (by simp [(hF.analyticAt s).analyticOrderAt_eq_zero.2 hs])
  obtain ⟨uF, huF, huF0, hFu⟩ :=
    (hF.analyticAt z₀).analyticOrderAt_eq_natCast.mp (Nat.cast_analyticOrderNatAt htop).symm
  have hγ_cont : Continuous γ := by fun_prop
  let v : ℝ → ℂ := fun t ↦ I ^ n * (h (γ t) * uF (γ t)) / c₀
  have hv_cont : ContinuousAt v t₀ := (continuousAt_const.mul
    ((ContinuousAt.comp (g := h) (f := γ) (hh_an z₀ (by simp [z₀, γ])).continuousAt
      hγ_cont.continuousAt).mul
      (ContinuousAt.comp (g := uF) (f := γ) huF.continuousAt hγ_cont.continuousAt))).div_const c₀
  have hv0 : v t₀ ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ I_ne_zero)
    (mul_ne_zero (hh_ne z₀ (by simp [z₀, γ])) huF0)) hc₀
  have hfeq : ∀ᶠ t in 𝓝 t₀, (Z t : ℂ) = (((t - t₀) ^ n : ℝ) : ℂ) * v t := by
    filter_upwards [(hγ_cont.continuousAt.tendsto).eventually hFu] with t ht
    have hsub : γ t - z₀ = ((t - t₀ : ℝ) : ℂ) * I := by simp only [γ, z₀, ofReal_sub]; ring
    refine mul_left_cancel₀ hc₀ ?_
    calc c₀ * (Z t : ℂ) = h (γ t) * ((γ t - z₀) ^ n • uF (γ t)) := by rw [hZ t, ht]
      _ = ((t - t₀ : ℝ) : ℂ) ^ n * (I ^ n * (h (γ t) * uF (γ t))) := by
          rw [hsub, mul_pow, smul_eq_mul]; ring
      _ = c₀ * ((((t - t₀) ^ n : ℝ) : ℂ) * v t) := by dsimp [v]; push_cast; field_simp [hc₀]
  have hv_real : ∀ᶠ t in 𝓝[≠] t₀, (v t).im = 0 := eventually_nhdsWithin_iff.mpr <| by
    filter_upwards [hfeq] with t ht hne_t
    have him := congrArg Complex.im ht
    simp only [ofReal_im, mul_im, ofReal_re, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne_t))
  have hv0_im : (v t₀).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.continuousAt.comp hv_cont).tendsto.mono_left
      nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hv_real.mono fun _ h ↦ h.symm))
  refine ⟨fun t ↦ (v t).re, Complex.continuous_re.continuousAt.comp hv_cont,
    fun hre ↦ hv0 (Complex.ext hre hv0_im), hfeq.mono fun t ht ↦ ?_⟩
  simpa only [ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] using congrArg Complex.re ht

/-- If $F(\sigma + it)$ has no odd-order zero on $(a, b)$ and
$c_0 Z(t) = h(\sigma + it) F(\sigma + it)$ with $F$ entire ($F \not\equiv 0$) and $h$ analytic and
nonvanishing on $\mathrm{Re}(s) = \sigma$, then for $w \ge 0$,
$\lvert \int_a^b w(t) Z(t)\,\mathrm{d}t \rvert = \int_a^b w(t) |Z(t)|\,\mathrm{d}t$. -/
theorem abs_intervalIntegral_mul_eq_of_mul_no_odd_zero {F h : ℂ → ℂ} {Z w : ℝ → ℝ} {c₀ : ℂ}
    {σ a b : ℝ} (hab : a ≤ b) (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ}) (hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0)
    (hc₀ : c₀ ≠ 0)
    (hZ : ∀ t : ℝ, c₀ * (Z t : ℂ) = h ((σ : ℂ) + (t : ℂ) * I) * F ((σ : ℂ) + (t : ℂ) * I))
    (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hno : ∀ t ∈ Set.Ioo a b, ¬ Odd (analyticOrderNatAt F ((σ : ℂ) + (t : ℂ) * I))) :
    |∫ t in a..b, w t * Z t| = ∫ t in a..b, w t * |Z t| := by
  have hZ_cont : Continuous Z := continuous_real_of_mul_on_line hF hh_an hc₀ hZ
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hOpen : ∀ g : ℝ → ℝ, Continuous g →
      IsOpen {t₀ ∈ Set.Ioo a b | ∀ᶠ t in 𝓝[≠] t₀, 0 < g t} := fun g hg ↦
    isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦ by
      obtain ⟨U, hUf, hU_open, ht₀U⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht₀.2)
      refine mem_of_superset (inter_mem (isOpen_Ioo.mem_nhds ht₀.1) (hU_open.mem_nhds ht₀U))
        fun t₁ ht₁ ↦ ⟨ht₁.1, ?_⟩
      rcases eq_or_ne t₁ t₀ with rfl | h10
      · exact ht₀.2
      · exact (hg.continuousAt.eventually (lt_mem_nhds (hUf t₁ ht₁.2 h10))).filter_mono
          nhdsWithin_le_nhds
  let Upos : Set ℝ := {t₀ ∈ Set.Ioo a b | ∀ᶠ t in 𝓝[≠] t₀, 0 < Z t}
  let Uneg : Set ℝ := {t₀ ∈ Set.Ioo a b | ∀ᶠ t in 𝓝[≠] t₀, 0 < (-Z) t}
  have hdisj : Disjoint Upos Uneg := Set.disjoint_iff.mpr fun t₀ ⟨h1, h2⟩ ↦ by
    have : (𝓝[≠] t₀).NeBot := inferInstance
    obtain ⟨t, ht1, ht2⟩ := (h1.2.and h2.2).exists
    linarith [show Z t < 0 by simpa using ht2]
  have hcov : Set.Ioo a b ⊆ Upos ∪ Uneg := fun t₀ ht₀ ↦ by
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp (hno t₀ ht₀)
    obtain ⟨v, hv_cont, hv0, hZv⟩ :=
      exists_local_factor_of_mul_on_line hF hne hh_an hh_ne hc₀ hZ t₀
    have hpow_pos : ∀ {t : ℝ}, t ≠ t₀ →
        0 < (t - t₀) ^ analyticOrderNatAt F ((σ : ℂ) + (t₀ : ℂ) * I) := fun hne_t ↦ by
      rw [hk, ← two_mul, pow_mul]; exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne_t)) k
    rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
    · right; refine ⟨ht₀, eventually_nhdsWithin_iff.mpr ?_⟩
      filter_upwards [hZv, hv_cont.eventually (gt_mem_nhds hv_neg)] with t hZt hvt hne_t
      simp only [Pi.neg_apply, hZt]; linarith [mul_neg_of_pos_of_neg (hpow_pos hne_t) hvt]
    · left; refine ⟨ht₀, eventually_nhdsWithin_iff.mpr ?_⟩
      filter_upwards [hZv, hv_cont.eventually (lt_mem_nhds hv_pos)] with t hZt hvt hne_t
      rw [hZt]; exact mul_pos (hpow_pos hne_t) hvt
  have hnn : 0 ≤ ∫ t in a..b, w t * |Z t| :=
    intervalIntegral.integral_nonneg hab fun t ht ↦ mul_nonneg (hw_nn t ht) (abs_nonneg _)
  rcases isPreconnected_Ioo.subset_or_subset (hOpen Z hZ_cont) (hOpen (-Z) hZ_cont.neg)
      hdisj hcov with hsub | hsub
  · have hpos : ∀ t ∈ Set.Ioo a b, 0 ≤ Z t := fun t₀ ht₀ ↦ by
      have : (𝓝[≠] t₀).NeBot := inferInstance
      exact ge_of_tendsto (hZ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hsub ht₀).2.mono fun _ h ↦ h.le)
    have hcongr : Set.EqOn (fun t ↦ w t * Z t) (fun t ↦ w t * |Z t|) (Set.uIcc a b) :=
      fun t ht ↦ congrArg (w t * ·) (abs_of_nonneg <| (closure_Ioo hlt.ne ▸
        (isClosed_Ici.preimage hZ_cont).closure_subset_iff.mpr hpos) (Set.uIcc_of_le hab ▸ ht)).symm
    rw [intervalIntegral.integral_congr hcongr, abs_of_nonneg hnn]
  · have hneg : ∀ t ∈ Set.Ioo a b, Z t ≤ 0 := fun t₀ ht₀ ↦ by
      have : (𝓝[≠] t₀).NeBot := inferInstance
      have hle : 0 ≤ -Z t₀ := ge_of_tendsto
        (hZ_cont.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hsub ht₀).2.mono fun _ h ↦ h.le)
      linarith
    have hcongr : Set.EqOn (fun t ↦ -(w t * Z t)) (fun t ↦ w t * |Z t|) (Set.uIcc a b) :=
      fun t ht ↦ by
        have hneg_cc := (closure_Ioo hlt.ne ▸
          (isClosed_Iic.preimage hZ_cont).closure_subset_iff.mpr hneg) (Set.uIcc_of_le hab ▸ ht)
        dsimp only; rw [abs_of_nonpos hneg_cc, mul_neg]
    rw [← abs_neg, ← intervalIntegral.integral_neg, intervalIntegral.integral_congr hcongr,
      abs_of_nonneg hnn]

/-- Analyticity, nonvanishing, and Stirling upper and lower bounds on $\mathrm{Re}(s) = \sigma$
for the standard Gamma multiplier $h(s) = \mu^{-s} \Gamma(s)$ ($\mu > 0$, $\sigma > 0$). -/
theorem gammaMultiplier_spec {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    let h : ℂ → ℂ := fun s ↦ (μ : ℂ) ^ (-s) * Complex.Gamma s
    AnalyticOnNhd ℂ h {s : ℂ | s.re = σ} ∧ (∀ s : ℂ, s.re = σ → h s ≠ 0) ∧
      (∃ C_h > 0, ∃ B_h ≥ (0 : ℝ), ∀ t : ℝ,
        ‖h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_h * (1 + |t|) ^ B_h * Real.exp (-(Real.pi / 2) * |t|)) ∧
      (∃ K_h > 0, ∃ T_h ≥ (1 : ℝ), ∀ t : ℝ, T_h ≤ |t| →
        K_h * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) ≤
          ‖h ((σ : ℂ) + (t : ℂ) * I)‖) := by
  intro h
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hnot_neg_nat : ∀ {s : ℂ}, 0 < s.re → ∀ m : ℕ, s ≠ -(m : ℂ) := fun hs m hm ↦ by
    have := congrArg Complex.re hm; simp at this; linarith [m.cast_nonneg (α := ℝ)]
  have h_diff_U : DifferentiableOn ℂ h {s : ℂ | 0 < s.re} := fun s hs ↦
    ((differentiableAt_id.neg.const_cpow (Or.inl hμ_ne)).mul
      (Complex.differentiableAt_Gamma s (hnot_neg_nat hs))).differentiableWithinAt
  have hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = σ} :=
    (h_diff_U.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono fun s hs ↦ by
      change 0 < s.re; linarith [show s.re = σ from hs]
  have hh_ne : ∀ s : ℂ, s.re = σ → h s ≠ 0 := fun s hs ↦
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hμ_ne))
      (Complex.Gamma_ne_zero (hnot_neg_nat (hs.symm ▸ hσ)))
  have hnorm_μ : ∀ t : ℝ, ‖(μ : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ = μ ^ (-σ) := fun t ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hμ]; simp
  obtain ⟨C_G, hCG, T₀, hT₀, hG_up⟩ := exists_norm_Gamma_le_on_strip σ σ
  obtain ⟨T_h, hTh, hG_lo⟩ := exists_norm_Gamma_ge_on_line σ
  have h_cont_line : Continuous (fun t : ℝ ↦ ‖h ((σ : ℂ) + (t : ℂ) * I)‖) :=
    continuous_norm.comp <| continuous_iff_continuousAt.mpr fun t ↦
      (hh_an _ (by simp)).continuousAt.comp (by fun_prop)
  obtain ⟨M_c, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    h_cont_line.continuousOn (s := Set.Icc (-T₀) T₀)
  let B_h : ℝ := max (σ - 1 / 2) 0
  let C_h : ℝ := max (μ ^ (-σ) * C_G) (max M_c 0 * Real.exp ((Real.pi / 2) * T₀)) + 1
  refine ⟨hh_an, hh_ne, ⟨C_h, by dsimp [C_h]; positivity, B_h, le_max_right _ _, fun t ↦ ?_⟩,
    ⟨μ ^ (-σ) * Real.sqrt (Real.pi / 2), by positivity, T_h, hTh, fun t ht ↦ ?_⟩⟩
  · by_cases ht : T₀ ≤ |t|
    · have hG := hG_up ((σ : ℂ) + (t : ℂ) * I) (by simp) (by simpa using ht)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hG
      have hrpow : |t| ^ (σ - 1 / 2) ≤ (1 + |t|) ^ B_h :=
        (Real.rpow_le_rpow_of_exponent_le (hT₀.trans ht) (le_max_left _ _)).trans
          (Real.rpow_le_rpow (abs_nonneg t) (by linarith) (le_max_right _ _))
      dsimp [h]; rw [norm_mul, hnorm_μ t]
      calc μ ^ (-σ) * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ (μ ^ (-σ) * C_G) * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) :=
            (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by ring)
        _ ≤ C_h * (1 + |t|) ^ B_h * Real.exp (-(Real.pi / 2) * |t|) := by
            gcongr; dsimp [C_h]; linarith [le_max_left (μ ^ (-σ) * C_G)
              (max M_c 0 * Real.exp ((Real.pi / 2) * T₀))]
    · push Not at ht
      have hM : ‖h ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max M_c 0 :=
        (le_abs_self _ |>.trans (hMc t (abs_le.mp ht.le))).trans (le_max_left _ _)
      have h1 : (1 : ℝ) ≤ (1 + |t|) ^ B_h :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) (le_max_right _ _)
      have hexp : 1 ≤ Real.exp ((Real.pi / 2) * T₀) * Real.exp (-(Real.pi / 2) * |t|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos, ht.le])
      calc ‖h ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ max M_c 0 * 1 * (Real.exp ((Real.pi / 2) * T₀) * Real.exp (-(Real.pi / 2) * |t|)) := by
            nlinarith [norm_nonneg (h ((σ : ℂ) + (t : ℂ) * I))]
        _ ≤ (max M_c 0 * Real.exp ((Real.pi / 2) * T₀)) * (1 + |t|) ^ B_h *
              Real.exp (-(Real.pi / 2) * |t|) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
              (by positivity)).trans_eq (by ring)
        _ ≤ C_h * (1 + |t|) ^ B_h * Real.exp (-(Real.pi / 2) * |t|) := by
            gcongr; dsimp [C_h]; linarith [le_max_right (μ ^ (-σ) * C_G)
              (max M_c 0 * Real.exp ((Real.pi / 2) * T₀))]
  · dsimp [h]; rw [norm_mul, hnorm_μ t]
    calc μ ^ (-σ) * Real.sqrt (Real.pi / 2) * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)
        = μ ^ (-σ) * (Real.sqrt (Real.pi / 2) * |t| ^ (σ - 1 / 2) *
            Real.exp (-(Real.pi / 2) * |t|)) := by ring
      _ ≤ μ ^ (-σ) * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ := by gcongr; exact hG_lo t ht

/-! ### 4. Master Hardy–Littlewood–Lekkerkerker linear zero lower bounds -/

private lemma exists_ne_zero_of_dirichlet_hasSum {F : ℂ → ℂ} {a : ℕ → ℂ} {r : ℕ}
    {C_a α_a σ_D : ℝ} (hr : 1 ≤ r) (har : a r ≠ 0) (ha_zero : ∀ n < r, a n = 0)
    (hCa : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α_a)
    (hσ_D : max α_a 0 + 1 < σ_D) (hF_diff : Differentiable ℂ F)
    (hF_sum : ∀ s : ℂ, σ_D < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (F s)) :
    ∃ s : ℂ, F s ≠ 0 := by
  by_contra! hF0
  have hsd : ∀ z : ℂ, shiftedDirichlet F a r z = -a r := fun z ↦ by
    rw [shiftedDirichlet_def, hF0 z, mul_zero, zero_sub]
  have hlsd : ∀ z : ℂ, logShiftedDirichlet F a r z = 0 := fun z ↦ by
    rw [logShiftedDirichlet_def, show (fun u : ℝ ↦ shiftedDirichlet F a r (z + u)) =
      fun _ ↦ -a r from funext fun u ↦ hsd (z + u), setIntegral_const, Measure.real_def,
      Real.volume_Ioi, ENNReal.toReal_top, zero_smul, mul_zero]
  have hv := integral_shiftedDirichlet_vertical hr hF_diff ha_zero hCa ha_bound hσ_D hF_sum 0 0 1
  simp only [hsd, hlsd, intervalIntegral.integral_const, sub_zero, one_smul, mul_zero,
    neg_eq_zero] at hv
  exact har hv

private lemma continuous_sliding_integral {q : ℝ → ℝ} (hq : Continuous q) (H : ℝ) :
    Continuous (fun t : ℝ ↦ ∫ u in t..(t + H), q u) := by
  have hp := intervalIntegral.continuous_primitive
    (fun a b ↦ hq.intervalIntegrable (μ := volume) a b) 0
  have heq : (fun t : ℝ ↦ ∫ u in t..(t + H), q u) =
      fun t ↦ (∫ u in (0 : ℝ)..(t + H), q u) - ∫ u in (0 : ℝ)..t, q u := funext fun t ↦
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (μ := volume) 0 t) (hq.intervalIntegrable (μ := volume) t (t + H)))
  exact heq ▸ (hp.comp (continuous_id.add continuous_const)).sub hp

private lemma line_rapid_decay_of_poly_growth {L h : ℂ → ℂ} {σ C_L B_L C_h B_h : ℝ}
    (hL_cont : Continuous fun t : ℝ ↦ L ((σ : ℂ) + (t : ℂ) * I)) (hCL : 0 < C_L)
    (hL_gr : ∀ t : ℝ, 1 ≤ |t| → ‖L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_L * |t| ^ B_L) (hCh : 0 < C_h)
    (hh_up : ∀ t : ℝ, ‖h ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      C_h * (1 + |t|) ^ B_h * Real.exp (-(Real.pi / 2) * |t|)) :
    ∃ C > 0, ∃ B : ℝ, ∀ t : ℝ, ‖h ((σ : ℂ) + (t : ℂ) * I) * L ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      C * (1 + |t|) ^ B * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨M_c, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hL_cont.norm.continuousOn (s := Set.Icc (-1 : ℝ) 1)
  let B₁ : ℝ := max B_L 0
  let K_L : ℝ := C_L + max M_c 0
  have hKL : 0 < K_L := by dsimp [K_L]; positivity
  refine ⟨C_h * K_L, by positivity, B_h + B₁, fun t ↦ ?_⟩
  have hL_all : ‖L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K_L * (1 + |t|) ^ B₁ := by
    by_cases ht : 1 ≤ |t|
    · exact (hL_gr t ht).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (le_max_left B_L 0)) hCL.le).trans
        (mul_le_mul (by dsimp [K_L]; linarith [le_max_right M_c 0])
          (Real.rpow_le_rpow (abs_nonneg t) (by linarith) (le_max_right B_L 0))
          (by positivity) hKL.le))
    · have hM : ‖L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max M_c 0 :=
        (le_abs_self _ |>.trans (hMc t (abs_le.mp (not_le.mp ht).le))).trans (le_max_left _ _)
      exact (hM.trans_eq (mul_one _).symm).trans (mul_le_mul (by dsimp [K_L]; linarith)
        (Real.one_le_rpow (by linarith [abs_nonneg t]) (le_max_right B_L 0)) zero_le_one hKL.le)
  rw [norm_mul, Real.rpow_add (by positivity : 0 < 1 + |t|)]
  exact (mul_le_mul (hh_up t) hL_all (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma shortIntervalAbsIntegral_ge {κ : ℝ} {F h : ℂ → ℂ} {a : ℕ → ℂ} {r : ℕ}
    {C_a α_a σ_D K_h T_h : ℝ} {Z : ℝ → ℝ} {c₀ : ℂ}
    (hr : 1 ≤ r) (har : a r ≠ 0) (ha_zero : ∀ n < r, a n = 0)
    (hCa : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α_a)
    (hσ_D : max α_a 0 + 1 < σ_D) (hF_diff : Differentiable ℂ F)
    (hF_sum : ∀ s : ℂ, σ_D < s.re →
      HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (F s))
    (hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = κ / 2}) (hKh : 0 < K_h)
    (hh_lo : ∀ u : ℝ, T_h ≤ |u| → K_h * |u| ^ (κ / 2 - 1 / 2) * Real.exp (-(Real.pi / 2) * |u|) ≤
      ‖h (((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I)‖) (hc₀ : c₀ ≠ 0)
    (hZ : ∀ u : ℝ, c₀ * (Z u : ℂ) =
      h (((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I) * F (((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I)) :
    ∃ K₃ > 0, ∀ {H T : ℝ}, 0 < H → max T_h (6 * H) ≤ T → ∀ t ∈ Set.Icc T (2 * T),
      K₃ * T ^ (κ / 2 - 1 / 2) *
        (H + (logShiftedDiff (logShiftedDirichlet F a r) (a r) r κ H t).re) ≤
        shortIntervalAbsIntegral Z H (1 / T) t := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have _har_pos : 0 < ‖a r‖ := norm_pos_iff.mpr har
  let c₃ : ℝ := min 1 ((3 : ℝ) ^ (κ / 2 - 1 / 2))
  have _hc₃ : 0 < c₃ := lt_min zero_lt_one (by positivity)
  let K₃ : ℝ := ‖c₀‖⁻¹ * K_h * c₃ * Real.exp (-3) * (r : ℝ) ^ (-(κ / 2)) * ‖a r‖
  have hZ_cont : Continuous Z := continuous_real_of_mul_on_line hF_diff hh_an hc₀ hZ
  refine ⟨K₃, by positivity, fun {H T} hH hT t ht ↦ ?_⟩
  have hT_Th : T_h ≤ T := (le_max_left _ _).trans hT
  have h6H : 6 * H ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith
  let s : ℝ → ℂ := fun u ↦ ((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I
  have hs_sd_cont : Continuous (fun u : ℝ ↦ shiftedDirichlet F a r (s u)) := by
    have heq : (fun u : ℝ ↦ shiftedDirichlet F a r (s u)) =
        fun u ↦ ((r : ℝ) : ℂ) ^ (s u) * F (s u) - a r := funext fun u ↦ by
      rw [shiftedDirichlet_def, Complex.ofReal_natCast]
    exact heq ▸ ((continuous_const.cpow (by fun_prop) fun _ ↦
      Complex.ofReal_mem_slitPlane.mpr hr_pos).mul (hF_diff.continuous.comp (by fun_prop))).sub
      continuous_const
  have hpt : ∀ u ∈ Set.Icc t (t + H),
      K₃ * T ^ (κ / 2 - 1 / 2) * (1 + ((a r)⁻¹ * shiftedDirichlet F a r (s u)).re) ≤
        |Z u| * Real.exp ((Real.pi / 2 - 1 / T) * u) := fun u hu ↦ by
    have hu_pos : 0 < u := hT_pos.trans_le (ht.1.trans hu.1)
    have hrpow : c₃ * T ^ (κ / 2 - 1 / 2) ≤ u ^ (κ / 2 - 1 / 2) :=
      rpow_ge_min_const_mul (κ / 2 - 1 / 2) (c := 3) hT_pos (by norm_num) (ht.1.trans hu.1)
        (by linarith [ht.2, hu.2])
    have hexp : Real.exp (-3) ≤
        Real.exp (-(Real.pi / 2) * u) * Real.exp ((Real.pi / 2 - 1 / T) * u) := by
      rw [← Real.exp_add, show -(Real.pi / 2) * u + (Real.pi / 2 - 1 / T) * u = -(u / T) by ring]
      exact Real.exp_le_exp.mpr
        (by linarith [(div_le_iff₀ hT_pos).mpr (by linarith [ht.2, hu.2] : u ≤ 3 * T)])
    have hF_fac : F (s u) =
        (r : ℂ) ^ (-s u) * (a r * (1 + (a r)⁻¹ * shiftedDirichlet F a r (s u))) := by
      rw [mul_add, mul_one, mul_inv_cancel_left₀ har, shiftedDirichlet_def, add_sub_cancel,
        ← mul_assoc, ← Complex.cpow_add _ _ hr_ne, neg_add_cancel, Complex.cpow_zero, one_mul]
    have hF_norm : (r : ℝ) ^ (-(κ / 2)) * ‖a r‖ *
        (1 + ((a r)⁻¹ * shiftedDirichlet F a r (s u)).re) ≤ ‖F (s u)‖ := by
      rw [hF_fac, norm_mul, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, show (-s u).re = -(κ / 2) by simp [s],
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa using Complex.re_le_norm (1 + (a r)⁻¹ * shiftedDirichlet F a r (s u)))
        (by positivity)
    have hZ_norm : |Z u| = ‖c₀‖⁻¹ * ‖h (s u)‖ * ‖F (s u)‖ := by
      have h1 := congrArg norm (hZ u)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul] at h1
      rw [show |Z u| = ‖c₀‖⁻¹ * (‖c₀‖ * |Z u|) by field_simp [hc₀_pos.ne'], h1]; ring
    have hh_u : K_h * (c₃ * T ^ (κ / 2 - 1 / 2)) * Real.exp (-(Real.pi / 2) * u) ≤ ‖h (s u)‖ := by
      have h1 := hh_lo u (by rw [abs_of_pos hu_pos]; exact hT_Th.trans (ht.1.trans hu.1))
      rw [abs_of_pos hu_pos] at h1
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hKh.le)
        (Real.exp_pos _).le).trans h1
    have hZ_exp : ‖c₀‖⁻¹ * K_h * c₃ * Real.exp (-3) * T ^ (κ / 2 - 1 / 2) * ‖F (s u)‖ ≤
        |Z u| * Real.exp ((Real.pi / 2 - 1 / T) * u) := by
      rw [hZ_norm]
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity))
        (norm_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_u (by positivity))
            (norm_nonneg _)) (Real.exp_pos _).le)
    exact (Eq.trans_le (by dsimp [K₃]; ring) (mul_le_mul_of_nonneg_left hF_norm
      (by positivity : 0 ≤ ‖c₀‖⁻¹ * K_h * c₃ * Real.exp (-3) * T ^ (κ / 2 - 1 / 2)))).trans hZ_exp
  have hre_cont : Continuous (fun u : ℝ ↦ ((a r)⁻¹ * shiftedDirichlet F a r (s u)).re) :=
    Complex.continuous_re.comp (continuous_const.mul hs_sd_cont)
  have h_lhs_cont : Continuous (fun u : ℝ ↦
      K₃ * T ^ (κ / 2 - 1 / 2) * (1 + ((a r)⁻¹ * shiftedDirichlet F a r (s u)).re)) := by fun_prop
  have hint_mono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + H)
    (h_lhs_cont.intervalIntegrable (μ := volume) t (t + H))
    ((hZ_cont.abs.mul (by fun_prop)).intervalIntegrable (μ := volume) t (t + H)) hpt
  rw [shortIntervalAbsIntegral_def]
  refine Eq.trans_le ?_ hint_mono
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ)))
      (hre_cont.intervalIntegrable (μ := volume) t (t + H)),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left]
  congr 2
  have hre_comm := (Complex.reCLM.intervalIntegral_comp_comm
    ((hs_sd_cont.const_mul (a r)⁻¹).intervalIntegrable (μ := volume) t (t + H))).symm
  dsimp only [Complex.reCLM_apply] at hre_comm
  rw [← hre_comm, intervalIntegral.integral_const_mul,
    integral_shiftedDirichlet_vertical hr hF_diff ha_zero hCa ha_bound hσ_D hF_sum
      (κ / 2) t (t + H), ← logShiftedDiff_def]

private lemma setIntegral_abs_le_sqrt_mul {g : ℝ → ℝ} (hg : Continuous g) {T B : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hsq : ∫ t in T..(2 * T), (g t) ^ 2 ≤ B)
    {S : Set ℝ} (hS_sub : S ⊆ Set.Ioc T (2 * T)) :
    ∫ t in S, |g t| ≤ Real.sqrt (B * T) := by
  let c : ℝ := Real.sqrt (B / T)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB hT)
  have hpt : ∀ t : ℝ, |g t| ≤ c / 2 + (1 / (2 * c)) * (g t) ^ 2 := fun t ↦ by
    have h1 : 2 * c * |g t| ≤ c ^ 2 + (g t) ^ 2 := by
      nlinarith [sq_nonneg (|g t| - c), sq_abs (g t)]
    calc |g t| = (2 * c)⁻¹ * (2 * c * |g t|) := by field_simp [hc.ne']
      _ ≤ (2 * c)⁻¹ * (c ^ 2 + (g t) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c / 2 + (1 / (2 * c)) * (g t) ^ 2 := by field_simp [hc.ne']
  have h1 : ∫ t in S, |g t| ≤ ∫ t in Set.Ioc T (2 * T), |g t| :=
    setIntegral_mono_set (hg.abs.intervalIntegrable (μ := volume) T (2 * T)).1
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hS_sub.eventuallySubset
  rw [← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)] at h1
  have h2 := intervalIntegral.integral_mono_on (by linarith)
    (hg.abs.intervalIntegrable (μ := volume) T (2 * T))
    ((intervalIntegrable_const (c := c / 2)).add
      (((hg.pow 2).const_mul _).intervalIntegrable (μ := volume) T (2 * T))) fun t _ ↦ hpt t
  rw [intervalIntegral.integral_add (intervalIntegrable_const (c := c / 2))
    (((hg.pow 2).const_mul _).intervalIntegrable (μ := volume) T (2 * T)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    show 2 * T - T = T by ring] at h2
  have hBT : B = c ^ 2 * T := by rw [Real.sq_sqrt (div_pos hB hT).le, div_mul_cancel₀ _ hT.ne']
  have h_eq : T * (c / 2) + (1 / (2 * c)) * B = Real.sqrt (B * T) := by
    rw [show T * (c / 2) + (1 / (2 * c)) * B = c * T by rw [hBT]; field_simp [hc.ne']; ring,
      show B * T = (c * T) ^ 2 by rw [hBT]; ring, Real.sqrt_sq (by positivity : 0 ≤ c * T)]
  exact h1.trans (h2.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_left hsq (by positivity)) _).trans_eq h_eq))

private lemma measure_eqAbs_lt_div_twelve {κ H T K₁ K₃ K₄ : ℝ} {Z : ℝ → ℝ} {Ψ : ℝ → ℂ}
    (hZ_cont : Continuous Z) (hΨ_cont : Continuous Ψ) (hH_pos : 0 < H) (hT_pos : 0 < T)
    (h4pi : 4 / Real.pi ≤ T) (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hK₄ : 0 < K₄)
    (hH_strict : Real.sqrt K₁ * Real.sqrt H < K₃ * (H / 12 - Real.sqrt K₄))
    (hI_sq : ∀ ε ∈ Set.Ioo 0 (Real.pi / 2),
      Integrable (fun t : ℝ ↦ (shortIntervalIntegral Z H ε t) ^ 2) ∧
        (∫ t : ℝ, (shortIntervalIntegral Z H ε t) ^ 2) ≤ K₁ * ε ^ (-κ) * H)
    (hJ_ge : ∀ t ∈ Set.Icc T (2 * T),
      K₃ * T ^ (κ / 2 - 1 / 2) * (H + (Ψ t).re) ≤ shortIntervalAbsIntegral Z H (1 / T) t)
    (hΨ_sq : ∫ t in T..(2 * T), ‖Ψ t‖ ^ 2 ≤ K₄ * T) :
    (volume (Set.Ioc T (2 * T) ∩
      {t : ℝ | |shortIntervalIntegral Z H (1 / T) t| =
        shortIntervalAbsIntegral Z H (1 / T) t})).toReal < T / 12 := by
  let I_fn : ℝ → ℝ := shortIntervalIntegral Z H (1 / T)
  let J_fn : ℝ → ℝ := shortIntervalAbsIntegral Z H (1 / T)
  have hI_cont : Continuous I_fn := continuous_sliding_integral (by fun_prop) H
  have hJ_cont : Continuous J_fn := continuous_sliding_integral (by fun_prop) H
  let S : Set ℝ := Set.Ioc T (2 * T) ∩ {t : ℝ | |I_fn t| = J_fn t}
  have hSm : MeasurableSet S :=
    measurableSet_Ioc.inter (isClosed_eq hI_cont.abs hJ_cont).measurableSet
  have hS_sub : S ⊆ Set.Ioc T (2 * T) := Set.inter_subset_left
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono hS_sub)
  by_contra h_ge; push Not at h_ge
  obtain ⟨hI_int, hI_bd⟩ := hI_sq (1 / T) ⟨by positivity, by
    rw [div_lt_div_iff₀ hT_pos two_pos]; linarith [(div_le_iff₀ Real.pi_pos).mp h4pi, Real.pi_pos]⟩
  have hI_T : ∫ t in T..(2 * T), (I_fn t) ^ 2 ≤ K₁ * T ^ κ * H := by
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    exact (setIntegral_le_integral (s := Set.Ioc T (2 * T)) hI_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans (hI_bd.trans_eq
        (by rw [one_div, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le, neg_neg]))
  have hI_S : ∫ t in S, |I_fn t| ≤ Real.sqrt K₁ * Real.sqrt H * T ^ (κ / 2 + 1 / 2) := by
    refine (setIntegral_abs_le_sqrt_mul hI_cont hT_pos (by positivity) hI_T hS_sub).trans_eq ?_
    have hpow : T ^ κ * T = (T ^ (κ / 2 + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_add_one hT_pos.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]
      congr 1; push_cast; ring
    rw [show K₁ * T ^ κ * H * T = K₁ * H * (T ^ (κ / 2 + 1 / 2)) ^ 2 by rw [← hpow]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul hK₁.le, Real.sqrt_sq (by positivity)]
  let ψ_re : ℝ → ℝ := fun t ↦ (Ψ t).re
  have hψ_re_cont : Continuous ψ_re := Complex.continuous_re.comp hΨ_cont
  have hΨ_T : ∫ t in T..(2 * T), (ψ_re t) ^ 2 ≤ K₄ * T :=
    (intervalIntegral.integral_mono_on (by linarith)
      ((hψ_re_cont.pow 2).intervalIntegrable (μ := volume) T (2 * T))
      ((hΨ_cont.norm.pow 2).intervalIntegrable (μ := volume) T (2 * T)) fun t _ ↦ by
        simpa [ψ_re, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans hΨ_sq
  have hΨ_S : ∫ t in S, |ψ_re t| ≤ Real.sqrt K₄ * T :=
    (setIntegral_abs_le_sqrt_mul hψ_re_cont hT_pos (by positivity) hΨ_T hS_sub).trans_eq
      (by rw [mul_assoc, ← sq, Real.sqrt_mul hK₄.le, Real.sqrt_sq hT_pos.le])
  have h_lo_S : K₃ * T ^ (κ / 2 - 1 / 2) * (H * (volume S).toReal - ∫ t in S, |ψ_re t|) ≤
      ∫ t in S, |I_fn t| := by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ H) S := integrableOn_const (hs := hS_fin)
    have hψ_int : IntegrableOn (fun t : ℝ ↦ |ψ_re t|) S :=
      (hψ_re_cont.abs.intervalIntegrable (μ := volume) T (2 * T)).1.mono_set hS_sub
    have hI_on : IntegrableOn (fun t : ℝ ↦ |I_fn t|) S :=
      (hI_cont.abs.intervalIntegrable (μ := volume) T (2 * T)).1.mono_set hS_sub
    have h1 := setIntegral_mono_on ((hc_int.sub hψ_int).const_mul (K₃ * T ^ (κ / 2 - 1 / 2)))
      hI_on hSm fun t ht ↦ by
        have hJ : K₃ * T ^ (κ / 2 - 1 / 2) * (H + (Ψ t).re) ≤ J_fn t :=
          hJ_ge t (Set.Ioc_subset_Icc_self ht.1)
        rw [← ht.2] at hJ; dsimp only [Pi.sub_apply]
        exact (mul_le_mul_of_nonneg_left (by dsimp [ψ_re]; linarith [neg_abs_le (Ψ t).re])
          (by positivity)).trans hJ
    simpa [integral_const_mul, integral_sub hc_int hψ_int, Measure.real_def, mul_comm H] using h1
  have hpow : T ^ (κ / 2 - 1 / 2) * T = T ^ (κ / 2 + 1 / 2) := by
    rw [← Real.rpow_add_one hT_pos.ne']; congr 1; ring
  have h_comb : K₃ * (H / 12 - Real.sqrt K₄) * T ^ (κ / 2 + 1 / 2) ≤
      Real.sqrt K₁ * Real.sqrt H * T ^ (κ / 2 + 1 / 2) :=
    ((Eq.trans_le (by rw [← hpow]; ring) (mul_le_mul_of_nonneg_left
      (by nlinarith : (H / 12 - Real.sqrt K₄) * T ≤ H * (volume S).toReal - ∫ t in S, |ψ_re t|)
      (by positivity))).trans h_lo_S).trans hI_S
  linarith [le_of_mul_le_mul_right h_comb (by positivity : 0 < T ^ (κ / 2 + 1 / 2))]

private lemma hardy_littlewood_contrast_core {κ : ℝ} {F h : ℂ → ℂ} {Z : ℝ → ℝ} {c₀ : ℂ}
    (hF : Differentiable ℂ F) (hne : ∃ s, F s ≠ 0)
    (hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = κ / 2}) (hh_ne : ∀ s : ℂ, s.re = κ / 2 → h s ≠ 0)
    (hc₀ : c₀ ≠ 0)
    (hZ : ∀ t : ℝ, c₀ * (Z t : ℂ) =
      h (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) * F (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I))
    {K₁ K₃ K₄ T₁ T₂ : ℝ} (hK₁ : 0 < K₁) (hK₃ : 0 < K₃) (hK₄ : 0 < K₄)
    (hI_sq : ∀ {H ε : ℝ}, 0 < H → ε ∈ Set.Ioo 0 (Real.pi / 2) →
      Integrable (fun t : ℝ ↦ (shortIntervalIntegral Z H ε t) ^ 2) ∧
        (∫ t : ℝ, (shortIntervalIntegral Z H ε t) ^ 2) ≤ K₁ * ε ^ (-κ) * H)
    {Ψ : ℝ → ℝ → ℂ} (hΨ_cont : ∀ H : ℝ, Continuous (Ψ H))
    (hJ_ge : ∀ {H T : ℝ}, 0 < H → max T₁ (6 * H) ≤ T → ∀ t ∈ Set.Icc T (2 * T),
      K₃ * T ^ (κ / 2 - 1 / 2) * (H + (Ψ H t).re) ≤ shortIntervalAbsIntegral Z H (1 / T) t)
    (hΨ_sq : ∀ {H T : ℝ}, 0 < H → max T₂ H ≤ T → ∫ t in T..(2 * T), ‖Ψ H t‖ ^ 2 ≤ K₄ * T) :
    ∃ d > 0, ∃ T₀ > 0, ∀ T ≥ T₀, d * T ≤ (criticalOddZeroCount F (κ / 2) T : ℝ) := by
  have hZ_cont : Continuous Z := continuous_real_of_mul_on_line hF hh_an hc₀ hZ
  let H : ℝ := max 1 (max (24 * Real.sqrt K₄) ((24 * Real.sqrt K₁ / K₃ + 1) ^ 2))
  have hH_pos : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hH_K₄ : 24 * Real.sqrt K₄ ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hH_K₁ : 24 * Real.sqrt K₁ / K₃ + 1 ≤ Real.sqrt H :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans (le_max_right _ _))
  have hH_strict : Real.sqrt K₁ * Real.sqrt H < K₃ * (H / 12 - Real.sqrt K₄) := by
    have h1 : Real.sqrt K₁ < (K₃ / 24) * Real.sqrt H := by
      have := mul_lt_mul_of_pos_left (by linarith : 24 * Real.sqrt K₁ / K₃ < Real.sqrt H) hK₃
      linarith [show K₃ * (24 * Real.sqrt K₁ / K₃) = 24 * Real.sqrt K₁ by field_simp [hK₃.ne']]
    nlinarith [(mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hH_pos)).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt hH_pos.le])]
  let T_b : ℝ := max (max T₁ T₂) (max (6 * H) (4 / Real.pi))
  have hTb_pos : 0 < T_b := lt_of_lt_of_le (by positivity)
    ((le_max_left _ _).trans (le_max_right _ _))
  have h_dyadic : ∀ {T : ℝ}, T_b ≤ T →
      T / (4 * H) ≤ (criticalOddZeroCount F (κ / 2) (2 * T) : ℝ) := fun {T} hT ↦ by
    have hT_T₁ : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
    have hT_T₂ : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have h6H : 6 * H ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    have h4pi : 4 / Real.pi ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have hT_pos : 0 < T := hTb_pos.trans_le hT
    let S : Set ℝ := Set.Ioc T (2 * T) ∩
      {t : ℝ | |shortIntervalIntegral Z H (1 / T) t| = shortIntervalAbsIntegral Z H (1 / T) t}
    have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_left)
    have hS_meas_lt : (volume S).toReal < T / 12 := measure_eqAbs_lt_div_twelve hZ_cont
      (hΨ_cont H) hH_pos hT_pos h4pi hK₁ hK₃ hK₄ hH_strict (fun _ hε ↦ hI_sq hH_pos hε)
      (hJ_ge hH_pos (max_le hT_T₁ h6H)) (hΨ_sq hH_pos (max_le hT_T₂ (by linarith)))
    classical
    let N : ℕ := ⌊T / (2 * H)⌋₊
    let a_j : Fin N → ℝ := fun j ↦ T + 2 * (j : ℝ) * H
    let m_j : Fin N → ℝ := fun j ↦ T + (2 * (j : ℝ) + 1) * H
    let b_j : Fin N → ℝ := fun j ↦ T + 2 * ((j : ℝ) + 1) * H
    let A_j : Fin N → Set ℝ := fun j ↦ Set.Ioo (a_j j) (b_j j)
    let L_j : Fin N → Set ℝ := fun j ↦ Set.Ioc (a_j j) (m_j j)
    have hbj_le : ∀ j : Fin N, b_j j ≤ 2 * T := fun j ↦ by
      have hj : ((j : ℕ) + 1 : ℝ) ≤ T / (2 * H) :=
        (by exact_mod_cast j.is_lt : ((j : ℕ) + 1 : ℝ) ≤ N).trans (Nat.floor_le (by positivity))
      dsimp [b_j]; linarith [(le_div_iff₀ (by positivity : 0 < 2 * H)).mp hj]
    have hdisj_lt : ∀ {i j : Fin N}, (i : ℕ) < j → Disjoint (A_j i) (A_j j) := fun {i j} hlt ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
        dsimp [A_j, a_j, b_j] at hx₁ hx₂
        nlinarith [hx₁.2, hx₂.1, mul_le_mul_of_nonneg_right hle hH_pos.le]
    have hA_disj : Pairwise fun i j : Fin N ↦ Disjoint (A_j i) (A_j j) := fun i j hij ↦
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
    let Good : Finset (Fin N) := Finset.univ.filter fun j ↦
      ∃ u ∈ A_j j, Odd (analyticOrderNatAt F (((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I))
    let Bad : Finset (Fin N) := Finset.univ \ Good
    have hBad_sub : ∀ j ∈ Bad, L_j j ⊆ S := fun j hj t ht ↦ by
      have hnotP : ¬ ∃ u ∈ A_j j, Odd (analyticOrderNatAt F (((κ / 2 : ℝ) : ℂ) + (u : ℂ) * I)) :=
        fun hPj ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hPj⟩)
      have hbj := hbj_le j
      refine ⟨⟨by dsimp [L_j, a_j] at ht; nlinarith [ht.1],
        by dsimp [L_j, m_j, b_j] at ht hbj; nlinarith [ht.2]⟩, ?_⟩
      change |shortIntervalIntegral Z H (1 / T) t| = shortIntervalAbsIntegral Z H (1 / T) t
      have heq := abs_intervalIntegral_mul_eq_of_mul_no_odd_zero (a := t) (b := t + H)
        (w := fun u ↦ Real.exp ((Real.pi / 2 - 1 / T) * u)) (by linarith) hF hne hh_an hh_ne hc₀ hZ
        (fun u _ ↦ (Real.exp_pos _).le) fun u hu hodd ↦
          hnotP ⟨u, ⟨by dsimp [L_j, a_j] at ht; linarith [ht.1, hu.1],
            by dsimp [L_j, m_j, b_j] at ht; linarith [ht.2, hu.2]⟩, hodd⟩
      simpa only [shortIntervalIntegral_def, shortIntervalAbsIntegral_def, mul_comm (Real.exp _)]
        using heq
    have hL_sub_A : ∀ j : Fin N, L_j j ⊆ A_j j := fun j x hx ↦
      ⟨hx.1, by dsimp [L_j, m_j, b_j] at hx ⊢; linarith [hx.2]⟩
    have h_vol_bad : volume (⋃ j ∈ Bad, L_j j) = Bad.card * ENNReal.ofReal H := by
      rw [measure_biUnion_finset (fun i _ j _ hij ↦ (hA_disj hij).mono (hL_sub_A i) (hL_sub_A j))
        (fun _ _ ↦ measurableSet_Ioc)]
      have hvol : ∀ j : Fin N, volume (L_j j) = ENNReal.ofReal H := fun j ↦ by
        rw [Real.volume_Ioc]; congr 1; dsimp [a_j, m_j]; ring
      simp [hvol]
    have hBad_le : (Bad.card : ℝ) * H < T / 12 := by
      have h1 := ENNReal.toReal_mono hS_fin
        (h_vol_bad ▸ measure_mono (Set.iUnion₂_subset hBad_sub))
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hH_pos.le] at h1
      exact h1.trans_lt hS_meas_lt
    have hN_gt : T / 3 < (N : ℝ) * H := by
      have hmul := mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (T / (2 * H)))
        (by positivity : 0 < 2 * H)
      rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 * H) ≠ 0), one_mul] at hmul; linarith
    have hcards : (Bad.card : ℝ) + (Good.card : ℝ) = (N : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)).trans
        (Finset.card_fin N)
    let e : Fin Good.card ≃ Good := Good.equivFin.symm
    have hcount := card_le_criticalOddZeroCount_of_pairwise_disjoint hF hne
      (σ := κ / 2) (T := 2 * T) (a := fun i ↦ a_j (e i)) (b := fun i ↦ b_j (e i))
      (fun i x hx ↦ ⟨by dsimp [a_j] at hx; nlinarith [hx.1], (hx.2).trans_le (hbj_le (e i))⟩)
      (fun i j hij ↦ hA_disj (Subtype.val_injective.ne (e.injective.ne hij)))
      (fun i ↦ (Finset.mem_filter.mp (e i).2).2)
    have hGood_H : T / 4 < (Good.card : ℝ) * H := by
      linarith [show (Bad.card : ℝ) * H + (Good.card : ℝ) * H = (N : ℝ) * H by
        rw [← add_mul, hcards]]
    exact (show T / (4 * H) ≤ (Good.card : ℝ) from
      (div_le_iff₀ (by positivity)).mpr (by linarith)).trans (Nat.cast_le.mpr hcount)
  refine ⟨1 / (8 * H), by positivity, 2 * T_b, by positivity, fun T hT ↦ ?_⟩
  have h1 := h_dyadic (T := T / 2) (by linarith)
  rwa [show 2 * (T / 2) = T by ring, show (T / 2) / (4 * H) = (1 / (8 * H)) * T by ring] at h1

private lemma ereal_liminf_gt_of_linear_lower {f : ℝ → ℕ} {d T₀ : ℝ} (hd : 0 < d) (hT₀ : 0 < T₀)
    (hle : ∀ T ≥ T₀, d * T ≤ (f T : ℝ)) :
    ∃ d' > 0, ((d' : ℝ) : EReal) <
      Filter.liminf (fun T : ℝ ↦ (((f T : ℝ) / T : ℝ) : EReal)) atTop := by
  refine ⟨d / 2, half_pos hd, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (half_lt_self hd)) ?_⟩
  rw [Filter.liminf_eq]
  exact le_sSup (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦
    EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (hT₀.trans_le hT)).mpr (hle T hT))⟩)

section HardyLittlewoodMaster

variable {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
  {F : ℂ → ℂ} {a : ℕ → ℂ} {r : ℕ} {C_a α_a σ_D : ℝ}
  (hr : 1 ≤ r) (har : a r ≠ 0) (ha_zero : ∀ n < r, a n = 0)
  (hCa : 0 < C_a) (ha_bound : ∀ n : ℕ, ‖a n‖ ≤ C_a * (n : ℝ) ^ α_a)
  (hσ_D : max α_a 0 + 1 < σ_D) (hF_diff : Differentiable ℂ F)
  (hF_sum : ∀ s : ℂ, σ_D < s.re →
    HasSum (fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s) (F s))
  (hF_growth : ∃ C_F_gr > 0, ∃ B_F : ℝ, ∀ s : ℂ,
    κ / 2 ≤ s.re → s.re ≤ max (κ / 2) (σ_D + 1) → 1 ≤ |s.im| → ‖F s‖ ≤ C_F_gr * |s.im| ^ B_F)
  {Z : ℝ → ℝ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
  {C_F A_g : ℝ} {g : ℍ → ℂ} (hCF : 0 < C_F) (hAg : 0 < A_g)
  (hg_bound : ∀ w : ℍ, ‖g w‖ ≤ A_g / w.im ^ (κ / 2))
  (hZ_fourier : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ),
    ‖∫ t : ℝ, (Z t : ℂ) * Real.exp ((Real.pi / 2 - ε) * t) * Complex.exp (-I * ξ * t)‖ ≤
      C_F * Real.exp ((κ / 2) * ξ) *
        ‖g (uhpRay ε ξ ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩)‖)
  {g₁ : ℍ → ℂ}
  (hg₁_large : ∀ y₀ > 0, ∃ C₁ > 0, ∀ z : ℍ, y₀ ≤ z.im →
    ‖g₁ z‖ ≤ C₁ * Real.exp (-(2 * Real.pi * z.im / lam)))
  (hg₁_small : ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ C₂ > 0, ∀ z : ℍ, z.im < η →
    ‖g₁ z‖ ≤ C₂ / (z.im ^ (κ / 2) * Real.log (1 / z.im)))
  {C_M : ℝ} (hCM : 0 < C_M)

section GeneralMultiplier

variable {h : ℂ → ℂ} (hh_an : AnalyticOnNhd ℂ h {s : ℂ | s.re = κ / 2})
  (hh_ne : ∀ s : ℂ, s.re = κ / 2 → h s ≠ 0)
  (hh_up : ∃ C_h > 0, ∃ B_h ≥ (0 : ℝ), ∀ t : ℝ,
    ‖h (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      C_h * (1 + |t|) ^ B_h * Real.exp (-(Real.pi / 2) * |t|))
  (hh_lo : ∃ K_h > 0, ∃ T_h ≥ (1 : ℝ), ∀ t : ℝ, T_h ≤ |t| →
    K_h * |t| ^ (κ / 2 - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) ≤
      ‖h (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖)
  (hZ : ∀ t : ℝ, c₀ * (Z t : ℂ) =
    h (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) * F (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I))
  (hΦ_fourier : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ),
    ‖∫ t : ℝ, h (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        logShiftedDirichlet F a r (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        Real.exp ((Real.pi / 2 - ε) * t) * Complex.exp (-I * ξ * t)‖ ≤
      C_M * Real.exp ((κ / 2) * ξ) *
        ‖g₁ (uhpRay ε ξ ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩)‖)

include hκ hlam hr har ha_zero hCa ha_bound hσ_D hF_diff hF_sum hF_growth hc₀ hCF hAg hg_bound
  hZ_fourier hg₁_large hg₁_small hCM hh_an hh_ne hh_up hh_lo hZ hΦ_fourier

/-- **General Hardy–Littlewood–Lekkerkerker linear odd-order zero lower bound**: for any
$\kappa > 0$, entire Dirichlet series $F$, analytic nonvanishing multiplier $h$ with Stirling-type
bounds, and upper half-plane transforms $g, g_1$ with cusp and Lekkerkerker bounds,
$N_0(T) \ge d T$. -/
theorem hardy_littlewood_odd_zero_lower_bound :
    ∃ d > 0, ∃ T₀ > 0, ∀ T ≥ T₀, d * T ≤ (criticalOddZeroCount F (κ / 2) T : ℝ) := by
  have hne := exists_ne_zero_of_dirichlet_hasSum hr har ha_zero hCa ha_bound hσ_D hF_diff hF_sum
  have hZ_cont : Continuous Z := continuous_real_of_mul_on_line hF_diff hh_an hc₀ hZ
  obtain ⟨C_h, hCh, B_h, _, hh_up_bd⟩ := hh_up
  obtain ⟨K_h, hKh, T_h, hTh, hh_lo_bd⟩ := hh_lo
  obtain ⟨C_Fg, hCFg, B_F, hFg_bd⟩ := hF_growth
  let γ : ℝ → ℂ := fun t ↦ ((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hre (t : ℝ) : (γ t).re = κ / 2 := by simp [γ]
  have him (t : ℝ) : (γ t).im = t := by simp [γ]
  have hh_line_cont : Continuous (fun t : ℝ ↦ h (γ t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hh_an _ (hre t)).continuousAt.comp (by fun_prop)
  obtain ⟨C_Zd, hCZd, B_Zd, hZd_bd⟩ := line_rapid_decay_of_poly_growth (σ := κ / 2)
    (hF_diff.continuous.comp (by fun_prop)) hCFg
    (fun t ht ↦ him t ▸ hFg_bd (γ t) (hre t).ge
      ((hre t).trans_le (le_max_left _ _)) ((him t).symm ▸ ht)) hCh hh_up_bd
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have hZ_decay : ∃ C_Z > 0, ∃ B_Z : ℝ,
      ∀ t : ℝ, |Z t| ≤ C_Z * (1 + |t|) ^ B_Z * Real.exp (-(Real.pi / 2) * |t|) :=
    ⟨‖c₀‖⁻¹ * C_Zd, by positivity, B_Zd, fun t ↦ by
      have h1 := congrArg norm (hZ t)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      rw [show |Z t| = ‖c₀‖⁻¹ * ‖h (γ t) * F (γ t)‖ by
        rw [← h1, inv_mul_cancel_left₀ hc₀_pos.ne']]
      exact (mul_le_mul_of_nonneg_left (hZd_bd t) (by positivity)).trans_eq (by ring)⟩
  obtain ⟨K₁, hK₁, hI_sq⟩ := exists_shortIntervalIntegral_sq_le hZ_cont hZ_decay hκ hCF hAg
    hg_bound hZ_fourier
  let ψ : ℂ → ℂ := logShiftedDirichlet F a r
  have hψ_line_cont : Continuous (fun t : ℝ ↦ ψ (γ t)) :=
    (differentiable_logShiftedDirichlet hr hF_diff ha_zero hCa ha_bound hσ_D hF_sum).continuous.comp
      (by fun_prop)
  obtain ⟨C_ψg, hCψg, B_ψ, hψg_bd⟩ := exists_logShiftedDirichlet_vertical_bound hr
    hF_diff.continuous ha_zero hCa ha_bound hσ_D hF_sum (σ₁ := κ / 2) (σ₂ := κ / 2)
    ⟨C_Fg, hCFg, B_F, hFg_bd⟩
  let Φ : ℝ → ℂ := fun t ↦ h (γ t) * ψ (γ t)
  obtain ⟨C_Φ, hCΦ, B_Φ, hΦ_bd⟩ := line_rapid_decay_of_poly_growth (σ := κ / 2) hψ_line_cont hCψg
    (fun t ht ↦ him t ▸ hψg_bd (γ t) (hre t).ge (hre t).le ((him t).symm ▸ ht)) hCh hh_up_bd
  obtain ⟨C_ψ, hCψ, T₂, hT₂, hψ_mean⟩ := exists_logShifted_mean_square_le hκ hlam hψ_line_cont
    (Φ := Φ) (hh_line_cont.mul hψ_line_cont) ⟨C_Φ, hCΦ, B_Φ, hΦ_bd⟩
    ⟨K_h, hKh, T_h, hTh, fun t ht ↦ by
      dsimp [Φ]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hh_lo_bd t ht) (norm_nonneg _)⟩
    hg₁_large hg₁_small hCM hΦ_fourier
  obtain ⟨K₄, hK₄, hΨ_sq⟩ := exists_logShiftedDiff_mean_square_le hr har hψ_line_cont hCψ hT₂
    hψ_mean
  obtain ⟨K₃, hK₃, hJ_ge⟩ := shortIntervalAbsIntegral_ge hr har ha_zero hCa ha_bound hσ_D hF_diff
    hF_sum hh_an hKh hh_lo_bd hc₀ hZ
  exact hardy_littlewood_contrast_core hF_diff hne hh_an hh_ne hc₀ hZ hK₁ hK₃ hK₄
    hI_sq (continuous_logShiftedDiff hr hψ_line_cont) hJ_ge hΨ_sq

/-- Extended-real `Filter.liminf` corollary of `hardy_littlewood_odd_zero_lower_bound`:
there exists $d > 0$ such that $\liminf_{T \to \infty} N_0(T) / T > d$ in `EReal`. -/
theorem hardy_littlewood_odd_zero_ereal_liminf_gt :
    ∃ d > 0, ((d : ℝ) : EReal) <
      Filter.liminf (fun T : ℝ ↦ (((criticalOddZeroCount F (κ / 2) T : ℝ) / T : ℝ) : EReal))
        atTop := by
  obtain ⟨d, hd, T₀, hT₀, hle⟩ := hardy_littlewood_odd_zero_lower_bound hκ hlam hr har ha_zero hCa
    ha_bound hσ_D hF_diff hF_sum hF_growth hc₀ hCF hAg hg_bound hZ_fourier hg₁_large hg₁_small hCM
    hh_an hh_ne hh_up hh_lo hZ hΦ_fourier
  exact ereal_liminf_gt_of_linear_lower hd hT₀ hle

end GeneralMultiplier

section GammaMultiplier

variable {μ : ℝ} (hμ : 0 < μ)
  (hZ_gamma : ∀ t : ℝ, c₀ * (Z t : ℂ) =
    ((μ : ℂ) ^ (-(((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
      Complex.Gamma (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
      F (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I))
  (hΦ_gamma : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 (Real.pi / 2)) (ξ : ℝ),
    ‖∫ t : ℝ, ((μ : ℂ) ^ (-(((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
          Complex.Gamma (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
        logShiftedDirichlet F a r (((κ / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        Real.exp ((Real.pi / 2 - ε) * t) * Complex.exp (-I * ξ * t)‖ ≤
      C_M * Real.exp ((κ / 2) * ξ) *
        ‖g₁ (uhpRay ε ξ ⟨hε.1, hε.2.trans (by linarith [Real.pi_pos])⟩)‖)

include hκ hlam hr har ha_zero hCa ha_bound hσ_D hF_diff hF_sum hF_growth hc₀ hCF hAg hg_bound
  hZ_fourier hg₁_large hg₁_small hCM hμ hZ_gamma hΦ_gamma

/-- **Gamma-completed Hardy–Littlewood–Lekkerkerker linear odd-order zero lower bound**:
specialization of `hardy_littlewood_odd_zero_lower_bound` to $h(s) = \mu^{-s} \Gamma(s)$. -/
theorem hardy_littlewood_gamma_odd_zero_lower_bound :
    ∃ d > 0, ∃ T₀ > 0, ∀ T ≥ T₀, d * T ≤ (criticalOddZeroCount F (κ / 2) T : ℝ) := by
  obtain ⟨hh_an, hh_ne, hh_up, hh_lo⟩ := gammaMultiplier_spec hμ (half_pos hκ)
  dsimp only at hh_up hh_lo
  exact hardy_littlewood_odd_zero_lower_bound hκ hlam hr har ha_zero hCa ha_bound hσ_D hF_diff
    hF_sum hF_growth hc₀ hCF hAg hg_bound hZ_fourier hg₁_large hg₁_small hCM hh_an hh_ne hh_up
    hh_lo hZ_gamma hΦ_gamma

/-- Extended-real `Filter.liminf` corollary of `hardy_littlewood_gamma_odd_zero_lower_bound`:
there exists $d > 0$ such that $\liminf_{T \to \infty} N_0(T) / T > d$ in `EReal`. -/
theorem hardy_littlewood_gamma_odd_zero_ereal_liminf_gt :
    ∃ d > 0, ((d : ℝ) : EReal) <
      Filter.liminf (fun T : ℝ ↦ (((criticalOddZeroCount F (κ / 2) T : ℝ) / T : ℝ) : EReal))
        atTop := by
  obtain ⟨d, hd, T₀, hT₀, hle⟩ := hardy_littlewood_gamma_odd_zero_lower_bound hκ hlam hr har
    ha_zero hCa ha_bound hσ_D hF_diff hF_sum hF_growth hc₀ hCF hAg hg_bound hZ_fourier hg₁_large
    hg₁_small hCM hμ hZ_gamma hΦ_gamma
  exact ereal_liminf_gt_of_linear_lower hd hT₀ hle

end GammaMultiplier

end HardyLittlewoodMaster

end PaperLib.CriticalLineZeros
