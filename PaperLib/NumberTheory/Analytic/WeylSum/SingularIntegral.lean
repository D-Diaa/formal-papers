module

public import PaperLib.NumberTheory.Analytic.WeylSum.MajorArc
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Waring Singular Integral, Oscillatory Decay, Truncation, and Gamma Ratios

This module develops the continuous Waring oscillatory integral $v_k(\beta; R)$ for real upper
limits $R$, its van der Corput decay and $L^1$ tail bounds, the exact Fourier–convolution
evaluation of the Waring singular integral, quantitative truncation comparisons for standard and
generalized Waring boxes, and dimension-free Stirling bounds on $\Gamma(1 + 1/k)^d / \Gamma(d/k)$.

## Main declarations

- `CircleMethod.weylOscIntegralReal` with `_def`, `_zero_bound`, `_zero_freq`, `_natCast`,
  `_neg_freq`, `continuous_weylOscIntegralReal`, `norm_weylOscIntegralReal_le_self`, and
  `weylOscIntegralReal_scale`.
- `CircleMethod.norm_weylOscIntegralReal_le`, `CircleMethod.norm_weylOscIntegralReal_le_rpow`,
  `CircleMethod.norm_weylOscIntegral_le_rpow`: van der Corput decay bounds for $k \ge 2$.
- `CircleMethod.integrable_prod_weylOscIntegralReal_mul_stdExp`,
  `CircleMethod.integrable_weylOscIntegralReal_pow_mul_stdExp`,
  `CircleMethod.norm_setIntegral_prod_weylOscIntegralReal_tail_le`,
  `CircleMethod.norm_setIntegral_weylOscIntegralReal_pow_tail_le`: global integrability and
  explicit tail bounds on $\{|\beta| > T\}$ for $d \ge k + 1$.
- `CircleMethod.integral_weylOscIntegralReal_pow_mul_stdExp`,
  `CircleMethod.integral_weylOscIntegralReal_two_three`: exact Waring singular integral evaluation
  and its $(k, d, N) = (2, 3, 1)$ specialization evaluating to $\pi / 4$.
- `CircleMethod.norm_integral_prod_weylOscIntegral_sub_singularIntegral_le`,
  `CircleMethod.norm_integral_weylOscIntegral_sub_singularIntegral_le`: quantitative truncation
  comparisons replacing continuous box limits by integer floors.
- `CircleMethod.exists_gamma_ratio_dimension_free_bounds`: dimension-free two-sided Stirling
  bounds $c_1^d d^{-d/k} \le \Gamma(1 + 1/k)^d / \Gamma(d/k) \le c_2^d d^{-d/k}$ ($d \ge 1$).
-/

public section

namespace CircleMethod

open MeasureTheory
open scoped FourierTransform Convolution

local notation:67 f " ⋆ᵣ " g =>
  MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume

/-! ### Continuous Weyl oscillatory integral for real limits -/

/-- Continuous Weyl oscillatory integral $v_k(\beta; R) = \int_0^R e(\beta \gamma^k)\, d\gamma$
for a real upper limit $R$. -/
noncomputable def weylOscIntegralReal (k : ℕ) (R β : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..R, stdExp (β * γ ^ k)

/-- Definitional equality for `CircleMethod.weylOscIntegralReal`. -/
theorem weylOscIntegralReal_def (k : ℕ) (R β : ℝ) :
    weylOscIntegralReal k R β = ∫ γ in (0 : ℝ)..R, stdExp (β * γ ^ k) := by rfl

/-- At upper limit $R = 0$, `CircleMethod.weylOscIntegralReal` vanishes. -/
@[simp, grind =]
theorem weylOscIntegralReal_zero_bound (k : ℕ) (β : ℝ) : weylOscIntegralReal k 0 β = 0 := by
  simp [weylOscIntegralReal_def]

/-- At frequency $\beta = 0$, `CircleMethod.weylOscIntegralReal k R 0` equals $R$. -/
@[simp, grind =]
theorem weylOscIntegralReal_zero_freq (k : ℕ) (R : ℝ) : weylOscIntegralReal k R 0 = (R : ℂ) := by
  simp [weylOscIntegralReal_def]

/-- Agreement of `CircleMethod.weylOscIntegralReal` at natural-number limits with
`CircleMethod.weylOscIntegral`. -/
@[simp, grind =]
theorem weylOscIntegralReal_natCast (k P : ℕ) (β : ℝ) :
    weylOscIntegralReal k (P : ℝ) β = weylOscIntegral k P β := by
  rw [weylOscIntegralReal_def, weylOscIntegral_def]

/-- Negating the frequency conjugates `CircleMethod.weylOscIntegralReal`. -/
theorem weylOscIntegralReal_neg_freq (k : ℕ) (R β : ℝ) :
    weylOscIntegralReal k R (-β) = star (weylOscIntegralReal k R β) := by
  rw [weylOscIntegralReal_def, weylOscIntegralReal_def, Complex.star_def,
    ← intervalIntegral.intervalIntegral_conj]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [neg_mul, ← star_stdExp, Complex.star_def]

/-- Continuity of `CircleMethod.weylOscIntegralReal k R` in the frequency $\beta$. -/
@[fun_prop]
theorem continuous_weylOscIntegralReal (k : ℕ) (R : ℝ) : Continuous (weylOscIntegralReal k R) := by
  refine Metric.continuous_iff.mpr fun β₀ ε hε ↦ ?_
  set M : ℝ := 2 * Real.pi * |R| ^ (k + 1) + 1; have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun β hβ ↦ ?_⟩
  rw [Complex.dist_eq, weylOscIntegralReal_def, weylOscIntegralReal_def,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous fun γ : ℝ ↦
      stdExp (β * γ ^ k)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun γ : ℝ ↦ stdExp (β₀ * γ ^ k)).intervalIntegrable _ _)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi * |R| ^ k *
      |β - β₀|) (a := (0 : ℝ)) (b := R) (f := fun γ ↦ stdExp (β * γ ^ k) - stdExp (β₀ * γ ^ k))
      fun γ hγ ↦ by
    have hγ_le : |γ| ≤ |R| := by
      rcases le_total 0 R with hR | hR
      · rw [Set.uIoc_of_le hR] at hγ; rw [abs_of_pos hγ.1, abs_of_nonneg hR]; exact hγ.2
      · rw [Set.uIoc_of_ge hR] at hγ; rw [abs_of_nonpos hγ.2, abs_of_nonpos hR]; linarith [hγ.1]
    exact (norm_stdExp_sub_stdExp_le _ _).trans ((by rw [← sub_mul, abs_mul, abs_pow] :
      _ = 2 * Real.pi * (|β - β₀| * |γ| ^ k)).trans_le ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hγ_le k) (abs_nonneg _))
        (by positivity)).trans_eq (by ring)))
  rw [sub_zero] at hint; rw [Real.dist_eq] at hβ
  exact ((hint.trans_eq (by rw [pow_succ]; ring :
      2 * Real.pi * |R| ^ k * |β - β₀| * |R| = 2 * Real.pi * |R| ^ (k + 1) * |β - β₀|)).trans
    (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (abs_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hβ hM).trans_eq (mul_div_cancel₀ ε hM.ne'))

/-- Trivial triangle-inequality bound $|v_k(\beta; R)| \le R$ for $R \ge 0$. -/
theorem norm_weylOscIntegralReal_le_self {k : ℕ} {R : ℝ} (hR : 0 ≤ R) (β : ℝ) :
    ‖weylOscIntegralReal k R β‖ ≤ R := by
  rw [weylOscIntegralReal_def]
  simpa [abs_of_nonneg hR] using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := (0 : ℝ)) (b := R) (f := fun γ ↦ stdExp (β * γ ^ k)) fun _ _ ↦ (norm_stdExp _).le

private lemma rpow_one_div_pow_eq {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (k : ℝ))) ^ k = x := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hx, one_div_mul_cancel hk_pos.ne', Real.rpow_one]

/-- Homogeneous scaling identity for `CircleMethod.weylOscIntegralReal`: for $k \ge 1$, $c > 0$,
and $R \ge 0$, $v_k(c\beta; c^{-1/k} R) = c^{-1/k} v_k(\beta; R)$. -/
theorem weylOscIntegralReal_scale {k : ℕ} (hk : 1 ≤ k) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R)
    (β : ℝ) :
    weylOscIntegralReal k (c ^ (-(1 / (k : ℝ))) * R) (c * β) =
      ((c ^ (-(1 / (k : ℝ))) : ℝ) : ℂ) * weylOscIntegralReal k R β := by
  have hk_pos : (0 : ℝ) < k := by positivity
  set a : ℝ := c ^ (-(1 / (k : ℝ))); have ha_pos : 0 < a := Real.rpow_pos_of_pos hc _
  have ha_pow : c * a ^ k = 1 := by
    dsimp [a]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hc.le,
      show -(1 / (k : ℝ)) * (k : ℝ) = -1 by field_simp [hk_pos.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']
  rw [weylOscIntegralReal_def, weylOscIntegralReal_def,
    intervalIntegral.integral_of_le (mul_nonneg ha_pos.le hR), intervalIntegral.integral_of_le hR,
    show Set.Ioc 0 (a * R) = (fun t : ℝ ↦ a * t) '' Set.Ioc 0 R by
      ext γ; simp only [Set.mem_image, Set.mem_Ioc]
      exact ⟨fun ⟨hγ0, hγR⟩ ↦ ⟨a⁻¹ * γ, ⟨mul_pos (inv_pos.mpr ha_pos) hγ0,
        (mul_le_mul_of_nonneg_left hγR (inv_nonneg.mpr ha_pos.le)).trans_eq
          (inv_mul_cancel_left₀ ha_pos.ne' R)⟩, mul_inv_cancel_left₀ ha_pos.ne' γ⟩,
        fun ⟨_, ⟨ht0, htR⟩, hγ⟩ ↦ hγ ▸ ⟨mul_pos ha_pos ht0,
          mul_le_mul_of_nonneg_left htR ha_pos.le⟩⟩,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun t _ ↦ by simpa [mul_one] using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ ha_pos.ne' h)]
  simp_rw [abs_of_pos ha_pos, Complex.real_smul, integral_const_mul]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
    rw [mul_pow, show c * β * (a ^ k * t ^ k) = (c * a ^ k) * (β * t ^ k) by ring, ha_pow, one_mul]

/-! ### Van der Corput decay and global tail bounds -/

/-- Van der Corput decay bound $|v_k(\beta; R)| \le \min(R, 2|\beta|^{-1/k})$ for $k \ge 2$,
$R \ge 0$, and $\beta \ne 0$. -/
theorem norm_weylOscIntegralReal_le {k : ℕ} (hk : 2 ≤ k) {R β : ℝ} (hR : 0 ≤ R) (hβ : β ≠ 0) :
    ‖weylOscIntegralReal k R β‖ ≤ min R (2 * |β| ^ (-(1 / (k : ℝ)))) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp [Real.rpow_nonneg (abs_nonneg β)]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hRk_pos : 0 < R ^ k := pow_pos hR_pos k
  have hRk_inv : (R ^ k) ^ (-(1 / (k : ℝ))) = R⁻¹ := by
    rw [← Real.rpow_natCast R k, ← Real.rpow_mul hR_pos.le,
      show (k : ℝ) * -(1 / (k : ℝ)) = -1 by field_simp [hk_pos.ne'], Real.rpow_neg_one]
  have hscale := weylOscIntegralReal_scale (by omega : 1 ≤ k) hRk_pos hR_pos.le β
  rw [hRk_inv, inv_mul_cancel₀ hR_pos.ne', show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    weylOscIntegralReal_natCast] at hscale
  have h1 := congrArg (fun z : ℂ ↦ (R : ℂ) * z) hscale
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR_pos.ne', Complex.ofReal_one,
    one_mul] at h1
  rw [← h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hunit := norm_weylOscIntegral_le hk (P := 1) (mul_ne_zero hRk_pos.ne' hβ)
  refine le_min ((mul_le_mul_of_nonneg_left (hunit.trans (min_le_left _ _)) hR_pos.le).trans_eq
    (by simp)) ((mul_le_mul_of_nonneg_left (hunit.trans (min_le_right _ _)) hR_pos.le).trans_eq ?_)
  rw [abs_mul, abs_of_pos hRk_pos, Real.mul_rpow hRk_pos.le (abs_nonneg β), hRk_inv]
  field_simp [hR_pos.ne']

/-- Unified van der Corput decay bound $|v_k(\beta; R)| \le 4 R (1 + R^k |\beta|)^{-1/k}$
for $k \ge 2$, $R \ge 0$, and $\beta \in \mathbb{R}$. -/
theorem norm_weylOscIntegralReal_le_rpow {k : ℕ} (hk : 2 ≤ k) {R : ℝ} (hR : 0 ≤ R) (β : ℝ) :
    ‖weylOscIntegralReal k R β‖ ≤ 4 * R * (1 + R ^ k * |β|) ^ (-(1 / (k : ℝ))) := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · simp
  have hk_pos : (0 : ℝ) < k := by positivity
  have hneg : -(1 / (k : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  have htwo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (k : ℝ))) :=
    (show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num).trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by
        have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) hk_pos.le
        linarith))
  rcases le_or_gt (R ^ k * |β|) 1 with hsmall | hlarge
  · exact (norm_weylOscIntegralReal_le_self hR_pos.le β).trans
      ((by linarith : R ≤ 4 * R * (1 / 2)).trans (mul_le_mul_of_nonneg_left
        (htwo.trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hneg))
        (by positivity)))
  · have hβ_ne : β ≠ 0 := by intro h0; subst h0; simp at hlarge; linarith
    have hsplit : (2 * (R ^ k * |β|)) ^ (-(1 / (k : ℝ))) =
        (2 : ℝ) ^ (-(1 / (k : ℝ))) * R⁻¹ * |β| ^ (-(1 / (k : ℝ))) := by
      rw [Real.mul_rpow zero_le_two (by positivity),
        Real.mul_rpow (pow_nonneg hR_pos.le k) (abs_nonneg β), ← Real.rpow_natCast R k,
        ← Real.rpow_mul hR_pos.le, show (k : ℝ) * -(1 / (k : ℝ)) = -1 by field_simp [hk_pos.ne'],
        Real.rpow_neg_one, mul_assoc]
    calc ‖weylOscIntegralReal k R β‖
        ≤ 2 * |β| ^ (-(1 / (k : ℝ))) :=
          (norm_weylOscIntegralReal_le hk hR_pos.le hβ_ne).trans (min_le_right _ _)
      _ = 4 * R * ((1 / 2) * R⁻¹ * |β| ^ (-(1 / (k : ℝ)))) := by field_simp [hR_pos.ne']; ring
      _ ≤ 4 * R * ((2 : ℝ) ^ (-(1 / (k : ℝ))) * R⁻¹ * |β| ^ (-(1 / (k : ℝ)))) := by gcongr
      _ ≤ 4 * R * (1 + R ^ k * |β|) ^ (-(1 / (k : ℝ))) := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (by positivity) (by linarith) hneg) (by positivity)

/-- Unified van der Corput decay bound for natural-number limits:
$|v_k(\beta; P)| \le 4 P (1 + P^k |\beta|)^{-1/k}$ for $k \ge 2$. -/
theorem norm_weylOscIntegral_le_rpow {k P : ℕ} (hk : 2 ≤ k) (β : ℝ) :
    ‖weylOscIntegral k P β‖ ≤ 4 * (P : ℝ) * (1 + (P : ℝ) ^ k * |β|) ^ (-(1 / (k : ℝ))) := by
  rw [← weylOscIntegralReal_natCast]
  exact norm_weylOscIntegralReal_le_rpow hk (Nat.cast_nonneg P) β

private lemma tail_set_eq_union {T : ℝ} : {β : ℝ | T < |β|} = Set.Ioi T ∪ Set.Iio (-T) := by
  ext β; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
  exact ⟨fun h ↦ h.imp id fun h' ↦ by linarith, fun h ↦ h.imp id fun h' ↦ by linarith⟩

private lemma integrableOn_abs_rpow_Ioi {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    IntegrableOn (fun β : ℝ ↦ |β| ^ a) (Set.Ioi T) :=
  (integrableOn_Ioi_rpow_of_lt ha hT).congr_fun
    (fun _ hβ ↦ by rw [abs_of_pos (lt_trans hT hβ)]) measurableSet_Ioi

private lemma integrableOn_abs_rpow_Iio {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    IntegrableOn (fun β : ℝ ↦ |β| ^ a) (Set.Iio (-T)) := by
  have h1 : IntegrableOn (fun β : ℝ ↦ (-β) ^ a) (Set.Iio (-T)) := by
    rw [show Set.Iio (-T) = (fun β : ℝ ↦ -β) ⁻¹' Set.Ioi T by ext β; simp]
    exact (integrableOn_Ioi_rpow_of_lt ha hT).comp_neg
  exact h1.congr_fun
    (fun β hβ ↦ by rw [abs_of_neg (by linarith [hβ.out] : β < 0)]) measurableSet_Iio

private lemma integral_abs_rpow_tail_eq {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    ∫ β in {β : ℝ | T < |β|}, |β| ^ a = 2 * T ^ (1 + a) / (-(1 + a)) := by
  rw [tail_set_eq_union, setIntegral_union
    (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.out, h₂.out]) measurableSet_Iio
    (integrableOn_abs_rpow_Ioi ha hT) (integrableOn_abs_rpow_Iio ha hT),
    show ∫ β in Set.Iio (-T), |β| ^ a = ∫ β in Set.Ioi T, |β| ^ a by
      rw [show Set.Iio (-T) = (fun β : ℝ ↦ -β) '' Set.Ioi T by
        ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun hx ↦ ⟨-x, by linarith, neg_neg x⟩, fun ⟨_, hy, hxy⟩ ↦ hxy ▸ by linarith⟩,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) (fun _ _ _ _ h ↦ neg_inj.mp h)]
      simp [abs_neg],
    setIntegral_congr_fun measurableSet_Ioi (fun _ hβ ↦ by rw [abs_of_pos (lt_trans hT hβ)]),
    integral_Ioi_rpow_of_lt ha hT, show 1 + a = a + 1 by ring]
  field_simp [(by linarith : a + 1 ≠ 0), (by linarith : -(a + 1) ≠ 0)]; ring

private lemma norm_prod_weylOscIntegralReal_le {k d : ℕ} (hk : 2 ≤ k)
    {c R : Fin d → ℝ} (hc : ∀ i, 0 < c i) (hR : ∀ i, 0 ≤ R i) {β : ℝ} (hβ : β ≠ 0) :
    ‖∏ i : Fin d, weylOscIntegralReal k (R i) (c i * β)‖ ≤
      (2 : ℝ) ^ d * (∏ i : Fin d, c i ^ (-(1 / (k : ℝ)))) * |β| ^ (-((d : ℝ) / k)) := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ; rw [norm_prod]
  calc ∏ i : Fin d, ‖weylOscIntegralReal k (R i) (c i * β)‖
      ≤ ∏ i : Fin d, (2 * c i ^ (-(1 / (k : ℝ))) * |β| ^ (-(1 / (k : ℝ)))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          ((norm_weylOscIntegralReal_le hk (hR i) (mul_ne_zero (hc i).ne' hβ)).trans
            (min_le_right _ _)).trans_eq (by
              rw [abs_mul, abs_of_pos (hc i), Real.mul_rpow (hc i).le hβ_pos.le, mul_assoc])
    _ = (2 : ℝ) ^ d * (∏ i : Fin d, c i ^ (-(1 / (k : ℝ)))) * |β| ^ (-((d : ℝ) / k)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (|β| ^ _) d,
          ← Real.rpow_mul hβ_pos.le]; congr 2; ring

/-- Global integrability of the weighted product of continuous Weyl oscillatory integrals against
$e(-\beta N)$ whenever $k \ge 2$ and $d \ge k + 1$. -/
theorem integrable_prod_weylOscIntegralReal_mul_stdExp {k d : ℕ} (hk : 2 ≤ k) (hd : k + 1 ≤ d)
    {c R : Fin d → ℝ} (hc : ∀ i, 0 < c i) (hR : ∀ i, 0 ≤ R i) (N : ℝ) :
    Integrable
      (fun β : ℝ ↦ (∏ i : Fin d, weylOscIntegralReal k (R i) (c i * β)) * stdExp (-(β * N))) := by
  set g : ℝ → ℂ := fun β ↦
    (∏ i : Fin d, weylOscIntegralReal k (R i) (c i * β)) * stdExp (-(β * N))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hexp : -((d : ℝ) / k) < -1 := by
    rw [neg_lt_neg_iff, one_lt_div (by positivity : (0 : ℝ) < k)]; exact_mod_cast (by omega : k < d)
  have htail : IntegrableOn g {β : ℝ | 1 < |β|} := by
    have hdom : IntegrableOn (fun β : ℝ ↦ |β| ^ (-((d : ℝ) / k))) {β : ℝ | 1 < |β|} := by
      rw [tail_set_eq_union]
      exact (integrableOn_abs_rpow_Ioi hexp zero_lt_one).union
        (integrableOn_abs_rpow_Iio hexp zero_lt_one)
    refine (hdom.const_mul ((2 : ℝ) ^ d * ∏ i : Fin d, c i ^ (-(1 / (k : ℝ))))).mono'
      hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with β hβ
    have hβ_ne : β ≠ 0 := by intro h0; subst h0; simp at hβ; linarith
    dsimp [g]; rw [norm_mul, norm_stdExp, mul_one]
    exact norm_prod_weylOscIntegralReal_le hk hc hR hβ_ne
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ {β : ℝ | 1 < |β|} by
    ext β; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    exact (le_or_gt |β| 1).imp abs_le.mp id]
  exact hg_cont.continuousOn.integrableOn_Icc.union htail

/-- Global integrability of $v_k(\beta; R)^d e(-\beta N)$ whenever $k \ge 2$, $d \ge k + 1$, and
$R \ge 0$. -/
theorem integrable_weylOscIntegralReal_pow_mul_stdExp {k d : ℕ} (hk : 2 ≤ k) (hd : k + 1 ≤ d)
    {R : ℝ} (hR : 0 ≤ R) (N : ℝ) :
    Integrable (fun β : ℝ ↦ weylOscIntegralReal k R β ^ d * stdExp (-(β * N))) := by
  simpa only [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    integrable_prod_weylOscIntegralReal_mul_stdExp hk hd
      (c := fun _ : Fin d ↦ (1 : ℝ)) (R := fun _ : Fin d ↦ R) (fun _ ↦ zero_lt_one) (fun _ ↦ hR) N

/-- Explicit tail bound on $\{|\beta| > T\}$ for the weighted product of oscillatory integrals. -/
theorem norm_setIntegral_prod_weylOscIntegralReal_tail_le {k d : ℕ} (hk : 2 ≤ k) (hd : k + 1 ≤ d)
    {c R : Fin d → ℝ} (hc : ∀ i, 0 < c i) (hR : ∀ i, 0 ≤ R i) {T : ℝ} (hT : 0 < T) (N : ℝ) :
    ‖∫ β in {β : ℝ | T < |β|},
        (∏ i : Fin d, weylOscIntegralReal k (R i) (c i * β)) * stdExp (-(β * N))‖ ≤
      (2 * (2 : ℝ) ^ d / ((d : ℝ) / k - 1)) * (∏ i : Fin d, c i ^ (-(1 / (k : ℝ)))) *
        T ^ (1 - (d : ℝ) / k) := by
  have hexp : -((d : ℝ) / k) < -1 := by
    rw [neg_lt_neg_iff, one_lt_div (by positivity : (0 : ℝ) < k)]; exact_mod_cast (by omega : k < d)
  set C : ℝ := (2 : ℝ) ^ d * ∏ i : Fin d, c i ^ (-(1 / (k : ℝ)))
  have hdom : IntegrableOn (fun β : ℝ ↦ |β| ^ (-((d : ℝ) / k))) {β : ℝ | T < |β|} := by
    rw [tail_set_eq_union]
    exact (integrableOn_abs_rpow_Ioi hexp hT).union (integrableOn_abs_rpow_Iio hexp hT)
  have hint := (integrable_prod_weylOscIntegralReal_mul_stdExp hk hd hc hR N).integrableOn
    (s := {β : ℝ | T < |β|})
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm
    (hdom.const_mul C) (measurableSet_lt measurable_const measurable_norm) fun β hβ ↦ by
      have hβ_ne : β ≠ 0 := by
        intro h0; subst h0; simp only [Set.mem_ofPred_eq, abs_zero] at hβ; linarith
      rw [norm_mul, norm_stdExp, mul_one]; exact norm_prod_weylOscIntegralReal_le hk hc hR hβ_ne
    ).trans_eq ?_)
  rw [integral_const_mul, integral_abs_rpow_tail_eq hexp hT,
    show 1 + -((d : ℝ) / k) = 1 - (d : ℝ) / k by ring,
    show -(1 - (d : ℝ) / k) = (d : ℝ) / k - 1 by ring]; dsimp [C]; ring

/-- Explicit tail bound on $\{|\beta| > T\}$ for $v_k(\beta; R)^d e(-\beta N)$. -/
theorem norm_setIntegral_weylOscIntegralReal_pow_tail_le {k d : ℕ} (hk : 2 ≤ k) (hd : k + 1 ≤ d)
    {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T) (N : ℝ) :
    ‖∫ β in {β : ℝ | T < |β|}, weylOscIntegralReal k R β ^ d * stdExp (-(β * N))‖ ≤
      (2 * (2 : ℝ) ^ d / ((d : ℝ) / k - 1)) * T ^ (1 - (d : ℝ) / k) := by
  simpa only [one_mul, Real.one_rpow, Finset.prod_const_one, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    norm_setIntegral_prod_weylOscIntegralReal_tail_le hk hd
      (c := fun _ : Fin d ↦ (1 : ℝ)) (R := fun _ : Fin d ↦ R)
      (fun _ ↦ zero_lt_one) (fun _ ↦ hR) hT N

/-! ### Exact Waring singular integral via convolution and Fourier inversion -/

private noncomputable def weylDensity (k : ℕ) (R u : ℝ) : ℝ :=
  if 0 < u ∧ u < R ^ k then (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1) else 0

private noncomputable def waringCoeff (k d : ℕ) : ℝ :=
  Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k)

private noncomputable def weylConv (k : ℕ) : ∀ {d : ℕ}, (Fin (d + 1) → ℝ) → ℝ → ℝ
  | 0, R => weylDensity k (R 0)
  | _ + 1, R => weylConv k (Fin.init R) ⋆ᵣ weylDensity k (R (Fin.last _))

private def RpowEnv (f : ℝ → ℝ) (C a : ℝ) : Prop :=
  0 < a ∧ AEStronglyMeasurable f volume ∧
    (∀ t ≤ 0, f t = 0) ∧ (∀ t > 0, 0 ≤ f t ∧ f t ≤ C * t ^ (a - 1))

private lemma RpowEnv.nonneg {f : ℝ → ℝ} {C a : ℝ} (hf : RpowEnv f C a) (t : ℝ) : 0 ≤ f t :=
  (le_or_gt t 0).elim (fun h ↦ by rw [hf.2.2.1 t h]) fun h ↦ (hf.2.2.2 t h).1

private lemma RpowEnv.norm_eq {f : ℝ → ℝ} {C a : ℝ} (hf : RpowEnv f C a) : (fun t ↦ ‖f t‖) = f := by
  ext t; rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg t)]

private lemma weylDensity_nonneg (k : ℕ) (R u : ℝ) : 0 ≤ weylDensity k R u := by
  dsimp [weylDensity]; split_ifs with h
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.1.le _)
  · exact le_rfl

private lemma weylDensity_eq_zero_of_nonpos (k : ℕ) (R : ℝ) {u : ℝ} (hu : u ≤ 0) :
    weylDensity k R u = 0 := by
  simp [weylDensity, show ¬(0 < u ∧ u < R ^ k) from fun h ↦ by linarith]

private lemma weylDensity_le_rpow (k : ℕ) (R : ℝ) {u : ℝ} (hu : 0 < u) :
    weylDensity k R u ≤ (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1) := by
  dsimp [weylDensity]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _)

private lemma weylDensity_mono {k : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) (u : ℝ) :
    weylDensity k R₁ u ≤ weylDensity k R₂ u := by
  dsimp [weylDensity]
  by_cases h₁ : 0 < u ∧ u < R₁ ^ k
  · simp [h₁, show 0 < u ∧ u < R₂ ^ k from ⟨h₁.1, lt_of_lt_of_le h₁.2 (pow_le_pow_left₀ hR₁ hle k)⟩]
  · simp only [h₁, ↓reduceIte]; split_ifs with h₂
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg h₂.1.le _)
    · exact le_rfl

private lemma waringCoeff_pos {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) : 0 < waringCoeff k d :=
  div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) d)
    (Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd : (0 : ℝ) < d) (by positivity)))

private lemma waringCoeff_one {k : ℕ} (hk : 1 ≤ k) : waringCoeff k 1 = 1 / (k : ℝ) := by
  dsimp [waringCoeff]; have hinv : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (by positivity)
  rw [pow_one, Nat.cast_one, add_comm 1 (1 / (k : ℝ)), Real.Gamma_add_one hinv.ne',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hinv).ne']

private lemma waringCoeff_succ {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    waringCoeff k d * (1 / (k : ℝ)) * (Real.Gamma ((d : ℝ) / k) * Real.Gamma (1 / (k : ℝ)) /
        Real.Gamma ((d : ℝ) / k + 1 / (k : ℝ))) = waringCoeff k (d + 1) := by
  dsimp [waringCoeff]; have hinv : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (by positivity)
  rw [show (d : ℝ) / k + 1 / (k : ℝ) = ((d + 1 : ℕ) : ℝ) / k by push_cast; ring, pow_succ,
    add_comm 1 (1 / (k : ℝ)), Real.Gamma_add_one hinv.ne']
  field_simp [(Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hd : (0 : ℝ) < d)
    (by positivity))).ne']

private lemma integrableOn_beta_real {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (x - t) ^ (b - 1)) (Set.Ioo 0 x) := by
  have h01 : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) (Set.Ioo 0 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
        (by simpa using ha) (by simpa using hb)).norm).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only; have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow hu.1.le, ← Complex.ofReal_cpow hu1,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hu.1.le _), abs_of_nonneg (Real.rpow_nonneg hu1 _)]
  rw [show Set.Ioo 0 x = (fun u : ℝ ↦ x * u) '' Set.Ioo 0 1 by
      ext t; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨fun ⟨ht0, htx⟩ ↦ ⟨t / x, ⟨div_pos ht0 hx, (div_lt_one hx).mpr htx⟩,
        mul_div_cancel₀ t hx.ne'⟩, fun ⟨_, ⟨hu0, hu1⟩, htu⟩ ↦ htu ▸ ⟨mul_pos hx hu0, by nlinarith⟩⟩,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ by simpa [mul_one] using ((hasDerivAt_id u).const_mul x).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hx.ne' h)]
  exact IntegrableOn.congr_fun (h01.const_mul (x * (x ^ (a - 1) * x ^ (b - 1)))) (fun u hu ↦ by
    rw [smul_eq_mul, abs_of_pos hx, Real.mul_rpow hx.le hu.1.le,
      show x - x * u = x * (1 - u) by ring, Real.mul_rpow hx.le (sub_nonneg.mpr hu.2.le)]; ring)
    measurableSet_Ioo

private lemma beta_integral_real_eq {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ∫ t in Set.Ioo 0 x, t ^ (a - 1) * (x - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) * x ^ (a + b - 1) := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.le,
    show ∫ t in (0 : ℝ)..x, ((t ^ (a - 1) * (x - t) ^ (b - 1) : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..x, (t : ℂ) ^ ((a : ℂ) - 1) * ((x : ℂ) - (t : ℂ)) ^ ((b : ℂ) - 1) by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
          Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]; simp [Complex.ofReal_sub],
    Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hx,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa using ha) (by simpa using hb),
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.le]; push_cast; ring

private lemma image_pow_Ioo {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    (fun γ : ℝ ↦ γ ^ k) '' Set.Ioo 0 R = Set.Ioo 0 (R ^ k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  ext u; simp only [Set.mem_image, Set.mem_Ioo]
  exact ⟨fun ⟨_, ⟨hγ0, hγR⟩, hγu⟩ ↦ hγu ▸ ⟨pow_pos hγ0 k,
    pow_lt_pow_left₀ hγR hγ0.le (Nat.ne_zero_of_lt hk)⟩, fun ⟨hu0, huR⟩ ↦
    ⟨u ^ (1 / (k : ℝ)), ⟨Real.rpow_pos_of_pos hu0 _,
      (Real.rpow_lt_rpow hu0.le huR (one_div_pos.mpr hk_pos)).trans_eq (by
        rw [← Real.rpow_natCast R k, ← Real.rpow_mul hR,
          mul_one_div_cancel hk_pos.ne', Real.rpow_one])⟩, rpow_one_div_pow_eq hk hu0.le⟩⟩

private lemma pow_jacobian_cancel {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    (k : ℝ) * γ ^ (k - 1) * ((1 / (k : ℝ)) * (γ ^ k) ^ (1 / (k : ℝ) - 1)) = 1 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [← Real.rpow_natCast γ k, ← Real.rpow_mul hγ.le, ← Real.rpow_natCast γ (k - 1),
    Nat.cast_sub hk, Nat.cast_one,
    show (k : ℝ) * γ ^ ((k : ℝ) - 1) * ((1 / (k : ℝ)) * γ ^ ((k : ℝ) * (1 / (k : ℝ) - 1))) =
      ((k : ℝ) * (1 / (k : ℝ))) * (γ ^ ((k : ℝ) - 1) * γ ^ ((k : ℝ) * (1 / (k : ℝ) - 1))) by ring,
    mul_one_div_cancel hk_pos.ne', one_mul, ← Real.rpow_add hγ,
    show (k : ℝ) - 1 + (k : ℝ) * (1 / (k : ℝ) - 1) = 0 by field_simp [hk_pos.ne']; ring,
    Real.rpow_zero]

private lemma integrable_weylDensity {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (weylDensity k R) := by
  rw [show weylDensity k R = (Set.Ioo 0 (R ^ k)).indicator
      (fun u : ℝ ↦ (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)) by
      ext u; dsimp [weylDensity, Set.indicator]; simp [Set.mem_Ioo],
    integrable_indicator_iff measurableSet_Ioo, ← image_pow_Ioo hk hR,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun γ _ ↦ (hasDerivAt_pow k γ).hasDerivWithinAt)
      (show StrictMonoOn (fun γ : ℝ ↦ γ ^ k) (Set.Ioo 0 R) from
        fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha.1.le (Nat.ne_zero_of_lt hk)).injOn]
  exact (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) _).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self).congr_fun (fun γ hγ ↦ by
      rw [smul_eq_mul, abs_of_pos (mul_pos (by positivity) (pow_pos hγ.1 _)),
        pow_jacobian_cancel hk hγ.1]) measurableSet_Ioo

private lemma fourier_weylDensity {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) (β : ℝ) :
    𝓕 (fun u : ℝ ↦ (weylDensity k R u : ℂ)) (-β) = weylOscIntegralReal k R β := by
  rw [Real.fourier_real_eq_integral_exp_smul, weylOscIntegralReal_def,
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo,
    show (fun u : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u * -β) * Complex.I) •
        (weylDensity k R u : ℂ)) =
      (Set.Ioo 0 (R ^ k)).indicator (fun u : ℝ ↦
        stdExp (β * u) * (((1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1) : ℝ) : ℂ)) by
      ext u; dsimp [weylDensity, Set.indicator]
      by_cases hu : 0 < u ∧ u < R ^ k
      · simp only [hu, Set.mem_Ioo, stdExp_def]; congr 2; push_cast; ring
      · simp [hu, Set.mem_Ioo],
    integral_indicator measurableSet_Ioo, ← image_pow_Ioo hk hR,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun γ _ ↦ (hasDerivAt_pow k γ).hasDerivWithinAt)
      (show StrictMonoOn (fun γ : ℝ ↦ γ ^ k) (Set.Ioo 0 R) from
        fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha.1.le (Nat.ne_zero_of_lt hk)).injOn]
  exact setIntegral_congr_fun measurableSet_Ioo fun γ hγ ↦ by
    rw [abs_of_pos (mul_pos (by positivity) (pow_pos hγ.1 _)), Complex.real_smul,
      show (((k : ℝ) * γ ^ (k - 1) : ℝ) : ℂ) *
          (stdExp (β * γ ^ k) * (((1 / (k : ℝ)) * (γ ^ k) ^ (1 / (k : ℝ) - 1) : ℝ) : ℂ)) =
        stdExp (β * γ ^ k) *
          ((((k : ℝ) * γ ^ (k - 1) * ((1 / (k : ℝ)) * (γ ^ k) ^ (1 / (k : ℝ) - 1)) : ℝ)) : ℂ) by
        push_cast; ring, pow_jacobian_cancel hk hγ.1, Complex.ofReal_one, mul_one]

private lemma weylDensity_rpowEnv {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    RpowEnv (weylDensity k R) (1 / (k : ℝ)) (1 / (k : ℝ)) :=
  ⟨by positivity, (integrable_weylDensity hk hR).aestronglyMeasurable,
    fun _ ht ↦ weylDensity_eq_zero_of_nonpos k R ht,
    fun t ht ↦ ⟨weylDensity_nonneg k R t, weylDensity_le_rpow k R ht⟩⟩

private lemma weylDensity_sub_rpowEnv {k : ℕ} (hk : 1 ≤ k) {r R : ℝ} (hr : 0 ≤ r) (hle : r ≤ R) :
    RpowEnv (fun u ↦ weylDensity k R u - weylDensity k r u) (1 / (k : ℝ)) (1 / (k : ℝ)) :=
  ⟨by positivity, ((integrable_weylDensity hk (hr.trans hle)).sub
      (integrable_weylDensity hk hr)).aestronglyMeasurable,
    fun _ ht ↦ by simp [weylDensity_eq_zero_of_nonpos k _ ht],
    fun t ht ↦ ⟨sub_nonneg.mpr (weylDensity_mono hr hle t),
      (sub_le_self _ (weylDensity_nonneg k r t)).trans (weylDensity_le_rpow k R ht)⟩⟩

private lemma RpowEnv.mul_sub_eq_zero {f g : ℝ → ℝ} {C₁ C₂ a b x : ℝ}
    (hf : RpowEnv f C₁ a) (hg : RpowEnv g C₂ b) (hx : x ≤ 0) (t : ℝ) : f t * g (x - t) = 0 :=
  (le_or_gt t 0).elim (fun ht ↦ by rw [hf.2.2.1 t ht, zero_mul])
    fun ht ↦ by rw [hg.2.2.1 (x - t) (by linarith), mul_zero]

private lemma RpowEnv.mul_sub_le_ind {f g : ℝ → ℝ} {C₁ C₂ a b x : ℝ}
    (hf : RpowEnv f C₁ a) (hg : RpowEnv g C₂ b) (t : ℝ) :
    f t * g (x - t) ≤
      (Set.Ioo 0 x).indicator (fun t : ℝ ↦ (C₁ * C₂) * (t ^ (a - 1) * (x - t) ^ (b - 1))) t := by
  by_cases ht : t ∈ Set.Ioo 0 x
  · rw [Set.indicator_of_mem ht]
    have h1 := hf.2.2.2 t ht.1; have h2 := hg.2.2.2 (x - t) (sub_pos.mpr ht.2)
    exact (mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem ht]; simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
    exact ht.elim (fun h ↦ by rw [hf.2.2.1 t h, zero_mul])
      fun h ↦ by rw [hg.2.2.1 (x - t) (by linarith), mul_zero]

private lemma RpowEnv.integrable_mul_sub {f g : ℝ → ℝ} {C₁ C₂ a b : ℝ}
    (hf : RpowEnv f C₁ a) (hg : RpowEnv g C₂ b) (x : ℝ) :
    Integrable (fun t : ℝ ↦ f t * g (x - t)) := by
  have hm := hf.2.1.mul (hg.2.1.comp_measurePreserving (Measure.measurePreserving_sub_left _ x))
  rcases le_or_gt x 0 with hx | hx
  · simp_rw [hf.mul_sub_eq_zero hg hx]; exact integrable_zero _ _ _
  · refine ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((integrableOn_beta_real hf.1 hg.1 hx).const_mul (C₁ * C₂))).mono' hm
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg t) (hg.nonneg (x - t)))]
    exact hf.mul_sub_le_ind hg t

private lemma RpowEnv.convolution {f g : ℝ → ℝ} {C₁ C₂ a b : ℝ}
    (hf : RpowEnv f C₁ a) (hg : RpowEnv g C₂ b) :
    RpowEnv (f ⋆ᵣ g) (C₁ * C₂ * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) (a + b) := by
  refine ⟨add_pos hf.1 hg.1, hf.2.1.convolution (L := ContinuousLinearMap.mul ℝ ℝ) hg.2.1,
    fun x hx ↦ by
      change ∫ t : ℝ, f t * g (x - t) = 0; simp_rw [hf.mul_sub_eq_zero hg hx, integral_zero],
    fun x hx ↦ ⟨integral_nonneg fun t ↦ mul_nonneg (hf.nonneg t) (hg.nonneg (x - t)), ?_⟩⟩
  have hdom := (integrable_indicator_iff measurableSet_Ioo).mpr
    ((integrableOn_beta_real hf.1 hg.1 hx).const_mul (C₁ * C₂))
  exact (integral_mono (hf.integrable_mul_sub hg x) hdom (hf.mul_sub_le_ind hg)).trans_eq
    (by rw [integral_indicator measurableSet_Ioo, integral_const_mul,
      beta_integral_real_eq hf.1 hg.1 hx]; ring)

private lemma RpowEnv.convolution_assoc {f g h : ℝ → ℝ} {C₁ C₂ C₃ a b c : ℝ}
    (hf : RpowEnv f C₁ a) (hg : RpowEnv g C₂ b) (hh : RpowEnv h C₃ c) (x : ℝ) :
    ((f ⋆ᵣ g) ⋆ᵣ h) x = (f ⋆ᵣ (g ⋆ᵣ h)) x :=
  MeasureTheory.convolution_assoc (L := ContinuousLinearMap.mul ℝ ℝ)
    (L₂ := ContinuousLinearMap.mul ℝ ℝ) (L₃ := ContinuousLinearMap.mul ℝ ℝ)
    (L₄ := ContinuousLinearMap.mul ℝ ℝ) (fun _ _ _ ↦ mul_assoc _ _ _) hf.2.1 hg.2.1 hh.2.1
    (Filter.Eventually.of_forall fun y ↦ hf.integrable_mul_sub hg y)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [hg.norm_eq, hh.norm_eq]; exact hg.integrable_mul_sub hh y)
    (by rw [hf.norm_eq, hg.norm_eq, hh.norm_eq]; exact hf.integrable_mul_sub (hg.convolution hh) x)

private lemma RpowEnv.convolution_swap_right {f g h : ℝ → ℝ} {C₁ C₂ C₃ a b c : ℝ}
    (hf : RpowEnv f C₁ a) (hg : RpowEnv g C₂ b) (hh : RpowEnv h C₃ c) (x : ℝ) :
    ((f ⋆ᵣ g) ⋆ᵣ h) x = ((f ⋆ᵣ h) ⋆ᵣ g) x := by
  rw [hf.convolution_assoc hg hh x, hf.convolution_assoc hh hg x,
    convolution_symm (f := g) (f' := h) (ContinuousLinearMap.mul ℝ ℝ) (by ext; simp)]

private lemma RpowEnv.convolution_sub_le {fS f gS g : ℝ → ℝ} {Cf Cg a b : ℝ}
    (hfS : RpowEnv fS Cf a) (hf : RpowEnv f Cf a) (hgS : RpowEnv gS Cg b) (hg : RpowEnv g Cg b)
    (hdf : RpowEnv (fun t ↦ fS t - f t) Cf a) (hdg : RpowEnv (fun t ↦ gS t - g t) Cg b)
    (hfl : ∀ t, f t ≤ fS t) (hgl : ∀ t, g t ≤ gS t) (x : ℝ) :
    (fS ⋆ᵣ gS) x - (f ⋆ᵣ g) x ≤
      ((fun t ↦ fS t - f t) ⋆ᵣ gS) x + (fS ⋆ᵣ (fun t ↦ gS t - g t)) x := by
  change (∫ t : ℝ, fS t * gS (x - t)) - (∫ t : ℝ, f t * g (x - t)) ≤
    (∫ t : ℝ, (fS t - f t) * gS (x - t)) + (∫ t : ℝ, fS t * (gS (x - t) - g (x - t)))
  rw [← integral_sub (hfS.integrable_mul_sub hgS x) (hf.integrable_mul_sub hg x),
    ← integral_add (hdf.integrable_mul_sub hgS x) (hfS.integrable_mul_sub hdg x)]
  exact integral_mono ((hfS.integrable_mul_sub hgS x).sub (hf.integrable_mul_sub hg x))
    ((hdf.integrable_mul_sub hgS x).add (hfS.integrable_mul_sub hdg x)) fun t ↦ by
      nlinarith [hfl t, hgl (x - t), hf.nonneg t, hg.nonneg (x - t)]

private lemma weylConv_basic {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ} {R : Fin (d + 1) → ℝ}, (∀ i, 0 ≤ R i) →
      Integrable (weylConv k R) ∧
        RpowEnv (weylConv k R) (waringCoeff k (d + 1)) (((d + 1 : ℕ) : ℝ) / k)
  | 0, R, hR => ⟨integrable_weylDensity hk (hR 0), by
      simpa only [weylConv, Nat.zero_add, Nat.cast_one, waringCoeff_one hk] using
        weylDensity_rpowEnv hk (hR 0)⟩
  | d + 1, R, hR => by
    have ih := weylConv_basic hk (R := Fin.init R) fun i ↦ hR i.castSucc
    refine ⟨ih.1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_weylDensity hk (hR (Fin.last (d + 1)))), ?_⟩
    have hconv := ih.2.convolution (weylDensity_rpowEnv hk (hR (Fin.last (d + 1))))
    rwa [waringCoeff_succ hk (Nat.succ_pos d),
      show ((d + 1 : ℕ) : ℝ) / k + 1 / (k : ℝ) = ((d + 2 : ℕ) : ℝ) / k by push_cast; ring] at hconv

private lemma weylConv_step_exact {k d : ℕ} (hk : 1 ≤ k) {R : Fin (d + 2) → ℝ}
    (hR : ∀ i, 0 ≤ R i) {x : ℝ} (hx : 0 < x)
    (hinit : ∀ t ∈ Set.Ioo 0 x,
      weylConv k (Fin.init R) t = waringCoeff k (d + 1) * t ^ (((d + 1 : ℕ) : ℝ) / k - 1))
    (hlast : x ≤ R (Fin.last (d + 1)) ^ k) :
    weylConv k R x = waringCoeff k (d + 2) * x ^ (((d + 2 : ℕ) : ℝ) / k - 1) := by
  have ih := weylConv_basic hk (R := Fin.init R) fun i ↦ hR i.castSucc
  change ∫ t : ℝ, weylConv k (Fin.init R) t * weylDensity k (R (Fin.last (d + 1))) (x - t) = _
  rw [show (fun t : ℝ ↦ weylConv k (Fin.init R) t * weylDensity k (R (Fin.last (d + 1))) (x - t)) =
      (Set.Ioo 0 x).indicator (fun t : ℝ ↦ (waringCoeff k (d + 1) * (1 / (k : ℝ))) *
        (t ^ (((d + 1 : ℕ) : ℝ) / k - 1) * (x - t) ^ (1 / (k : ℝ) - 1))) by
      ext t; by_cases ht : t ∈ Set.Ioo 0 x
      · rw [Set.indicator_of_mem ht, hinit t ht]
        have hc : 0 < x - t ∧ x - t < R (Fin.last (d + 1)) ^ k :=
          ⟨sub_pos.mpr ht.2, lt_of_lt_of_le (sub_lt_self x ht.1) hlast⟩
        simp only [weylDensity, hc, and_self, ↓reduceIte]; ring
      · rw [Set.indicator_of_notMem ht]; simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with h | h
        · rw [ih.2.2.2.1 t h, zero_mul]
        · rw [weylDensity_eq_zero_of_nonpos k _ (by linarith), mul_zero],
    integral_indicator measurableSet_Ioo, integral_const_mul,
    beta_integral_real_eq (a := ((d + 1 : ℕ) : ℝ) / k) (b := 1 / (k : ℝ))
      (by positivity) (by positivity) hx, ← mul_assoc, waringCoeff_succ hk (Nat.succ_pos d),
    show ((d + 1 : ℕ) : ℝ) / k + 1 / (k : ℝ) - 1 = ((d + 2 : ℕ) : ℝ) / k - 1 by push_cast; ring]

private lemma weylConv_eq_exact_lt {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ} {R : Fin (d + 1) → ℝ}, (∀ i, 0 ≤ R i) →
      ∀ {x : ℝ}, 0 < x → (∀ i, x < R i ^ k) →
        weylConv k R x = waringCoeff k (d + 1) * x ^ (((d + 1 : ℕ) : ℝ) / k - 1)
  | 0, R, _, x, hx, hlt => by
    have hc : 0 < x ∧ x < R 0 ^ k := ⟨hx, hlt 0⟩
    simp [weylConv, weylDensity, hc, waringCoeff_one hk]
  | d + 1, R, hR, x, hx, hlt =>
    weylConv_step_exact hk hR hx
      (fun _ ht ↦ weylConv_eq_exact_lt hk (fun i ↦ hR i.castSucc) ht.1
        fun i ↦ lt_trans ht.2 (hlt i.castSucc)) (hlt (Fin.last (d + 1))).le

private lemma weylConv_eq_exact_le {k d : ℕ} (hk : 1 ≤ k) {R : Fin (d + 2) → ℝ}
    (hR : ∀ i, 0 ≤ R i) {x : ℝ} (hx : 0 < x) (hle : ∀ i, x ≤ R i ^ k) :
    weylConv k R x = waringCoeff k (d + 2) * x ^ (((d + 2 : ℕ) : ℝ) / k - 1) :=
  weylConv_step_exact hk hR hx
    (fun _ ht ↦ weylConv_eq_exact_lt hk (fun i ↦ hR i.castSucc) ht.1
      fun i ↦ lt_of_lt_of_le ht.2 (hle i.castSucc)) (hle (Fin.last (d + 1)))

private lemma setIntegral_shift {s t : Set ℝ} {δ : ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ v, v - δ ∈ s ↔ v ∈ t) (f : ℝ → ℝ) : ∫ u in s, f (u + δ) = ∫ v in t, f v := by
  rw [← integral_indicator hs, ← integral_sub_right_eq_self _ δ, ← integral_indicator ht]
  congr 1; ext v; by_cases hv : v ∈ t
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem ((h v).mpr hv), sub_add_cancel]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt (h v).mp hv)]

private lemma integral_Ioc_weylDensity_le {k : ℕ} (hk : 1 ≤ k) {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h) :
    ∫ u in Set.Ioc 0 h, weylDensity k R u ≤ h ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1 : IntegrableOn (fun u : ℝ ↦ (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)) (Set.Ioc 0 h) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by linarith [one_div_pos.mpr hk_pos])).const_mul _
  refine (setIntegral_mono_on (integrable_weylDensity hk hR).integrableOn h1 measurableSet_Ioc
    fun _ hu ↦ weylDensity_le_rpow k R hu.1).trans_eq ?_
  rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [one_div_pos.mpr hk_pos])),
    sub_add_cancel, Real.zero_rpow (one_div_pos.mpr hk_pos).ne', sub_zero]
  field_simp [hk_pos.ne']

private lemma integral_abs_weylDensity_shift_le {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) (h : ℝ) :
    ∫ u : ℝ, |weylDensity k R (u + h) - weylDensity k R u| ≤ 2 * |h| ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hpos : ∀ δ : ℝ, 0 < δ →
      ∫ u : ℝ, |weylDensity k R (u + δ) - weylDensity k R u| ≤ 2 * δ ^ (1 / (k : ℝ)) := by
    intro δ hδ; have hg := integrable_weylDensity hk hR
    have hg_shift : Integrable (fun u : ℝ ↦ weylDensity k R (u + δ)) := hg.comp_add_right δ
    have habs : Integrable (fun u : ℝ ↦ |weylDensity k R (u + δ) - weylDensity k R u|) :=
      (hg_shift.sub hg).norm
    rw [← integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic habs, Set.compl_Iic]
    have hleft : ∫ u in Set.Iic (0 : ℝ), |weylDensity k R (u + δ) - weylDensity k R u| ≤
        δ ^ (1 / (k : ℝ)) := by
      rw [setIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
          rw [weylDensity_eq_zero_of_nonpos k R hu, sub_zero,
            abs_of_nonneg (weylDensity_nonneg k R (u + δ))],
        setIntegral_shift (s := Set.Iic (0 : ℝ)) (t := Set.Iic δ) (δ := δ)
          measurableSet_Iic measurableSet_Iic (fun _ ↦ by simp) (weylDensity k R),
        ← Set.Iic_union_Ioc_eq_Iic hδ.le, setIntegral_union
          (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.out, h₂.1]) measurableSet_Ioc
          hg.integrableOn hg.integrableOn, setIntegral_eq_zero_of_forall_eq_zero
          (fun _ hv ↦ weylDensity_eq_zero_of_nonpos k R hv), zero_add]
      exact integral_Ioc_weylDensity_le hk hR hδ
    have hright : ∫ u in Set.Ioi (0 : ℝ), |weylDensity k R (u + δ) - weylDensity k R u| ≤
        δ ^ (1 / (k : ℝ)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          have hle : weylDensity k R (u + δ) ≤ weylDensity k R u := by
            dsimp [weylDensity]
            by_cases h₁ : 0 < u + δ ∧ u + δ < R ^ k
            · have h₂ : 0 < u ∧ u < R ^ k := ⟨hu, by linarith [h₁.2]⟩
              simp only [h₁, h₂]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu (by linarith)
                (by linarith [div_le_one_of_le₀ (by exact_mod_cast hk : (1 : ℝ) ≤ k) hk_pos.le]))
                (by positivity)
            · simp only [h₁, ↓reduceIte]; split_ifs
              · exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _)
              · exact le_rfl
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)],
        integral_sub hg.integrableOn hg_shift.integrableOn,
        setIntegral_shift (s := Set.Ioi (0 : ℝ)) (t := Set.Ioi δ) (δ := δ)
          measurableSet_Ioi measurableSet_Ioi (fun _ ↦ by simp) (weylDensity k R),
        ← Set.Ioc_union_Ioi_eq_Ioi hδ.le, setIntegral_union
          (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.out]) measurableSet_Ioi
          hg.integrableOn hg.integrableOn, add_sub_cancel_right]
      exact integral_Ioc_weylDensity_le hk hR hδ
    linarith
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · rw [abs_of_neg hh, ← integral_add_right_eq_self
      (fun u : ℝ ↦ |weylDensity k R (u + h) - weylDensity k R u|) (-h),
      show (fun u : ℝ ↦ |weylDensity k R (u + -h + h) - weylDensity k R (u + -h)|) =
        fun u : ℝ ↦ |weylDensity k R (u + -h) - weylDensity k R u| by
        ext u; rw [neg_add_cancel_right, abs_sub_comm]]
    exact hpos (-h) (neg_pos.mpr hh)
  · simp only [add_zero, sub_self, abs_zero, integral_zero]; positivity
  · rw [abs_of_pos hh]; exact hpos h hh

private lemma continuous_convolution_weylDensity_of_bdd {k : ℕ} (hk : 1 ≤ k) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_bdd : ∀ t, |f t| ≤ M) :
    Continuous (f ⋆ᵣ weylDensity k R) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hg := integrable_weylDensity hk hR
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hlip : ∀ x : ℝ, |(f ⋆ᵣ weylDensity k R) x - (f ⋆ᵣ weylDensity k R) x₀| ≤
      (2 * M) * |x - x₀| ^ (1 / (k : ℝ)) := fun x ↦ by
    have hint : ∀ y : ℝ, Integrable (fun t : ℝ ↦ f t * weylDensity k R (y - t)) := fun y ↦
      ((hg.comp_sub_left y).const_mul M).mono' (hf_m.mul
        (hg.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left _ y)))
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weylDensity_nonneg k R _)]
          exact mul_le_mul_of_nonneg_right (hf_bdd t) (weylDensity_nonneg k R _))
    have hdom : Integrable
        (fun t : ℝ ↦ M * |weylDensity k R (x - t) - weylDensity k R (x₀ - t)|) :=
      ((hg.comp_sub_left x).sub (hg.comp_sub_left x₀)).norm.const_mul M
    have hleft : Integrable
        (fun t : ℝ ↦ |f t * (weylDensity k R (x - t) - weylDensity k R (x₀ - t))|) :=
      hdom.mono' (hf_m.mul
        ((hg.comp_sub_left x).sub (hg.comp_sub_left x₀)).aestronglyMeasurable).norm
        (Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_bdd t) (abs_nonneg _))
    have h1 : |∫ t : ℝ, f t * (weylDensity k R (x - t) - weylDensity k R (x₀ - t))| ≤
        ∫ t : ℝ, |f t * (weylDensity k R (x - t) - weylDensity k R (x₀ - t))| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun t : ℝ ↦ f t * (weylDensity k R (x - t) - weylDensity k R (x₀ - t)))
    rw [show (f ⋆ᵣ weylDensity k R) x - (f ⋆ᵣ weylDensity k R) x₀ =
        ∫ t : ℝ, f t * (weylDensity k R (x - t) - weylDensity k R (x₀ - t)) by
      change (∫ t, f t * weylDensity k R (x - t)) - (∫ t, f t * weylDensity k R (x₀ - t)) = _
      rw [← integral_sub (hint x) (hint x₀)]; congr 1; ext t; ring]
    refine h1.trans ((integral_mono hleft hdom fun t ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bdd t) (abs_nonneg _)).trans ?_)
    have htr : (fun t : ℝ ↦ |weylDensity k R (x - t) - weylDensity k R (x₀ - t)|) =
        fun t : ℝ ↦ |weylDensity k R (x₀ - t + (x - x₀)) - weylDensity k R (x₀ - t)| := by
      ext t; rw [show x₀ - t + (x - x₀) = x - t by ring]
    rw [integral_const_mul, htr, integral_sub_left_eq_self
      (fun u : ℝ ↦ |weylDensity k R (u + (x - x₀)) - weylDensity k R u|) volume x₀]
    exact (mul_le_mul_of_nonneg_left (integral_abs_weylDensity_shift_le hk hR (x - x₀)) hM).trans_eq
      (by ring)
  have hcont : Continuous (fun x : ℝ ↦ (2 * M) * |x - x₀| ^ (1 / (k : ℝ))) :=
    continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ ↦ Or.inr (by positivity))
  have htend : Filter.Tendsto (fun x : ℝ ↦ (2 * M) * |x - x₀| ^ (1 / (k : ℝ)))
      (nhds x₀) (nhds 0) := by
    have h0 := (hcont.continuousAt (x := x₀)).tendsto
    rwa [sub_self, abs_zero, Real.zero_rpow (one_div_pos.mpr hk_pos).ne', mul_zero] at h0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have h2 := hδ hx; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [Real.dist_eq]; linarith [hlip x]

private lemma weylConv_bdd_of_ge {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ}, k ≤ d + 1 → ∀ {R : Fin (d + 1) → ℝ}, (∀ i, 0 ≤ R i) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |weylConv k R x| ≤ M
  | d, hd, R, hR => by
    rcases eq_or_lt_of_le hd with heq | hlt
    · refine ⟨waringCoeff k (d + 1), (waringCoeff_pos hk (Nat.succ_pos d)).le, fun x ↦ ?_⟩
      have hb := weylConv_basic hk hR; rw [abs_of_nonneg (hb.2.nonneg x)]
      rcases le_or_gt x 0 with hx | hx
      · rw [hb.2.2.2.1 x hx]; exact (waringCoeff_pos hk (Nat.succ_pos d)).le
      · have hle := (hb.2.2.2.2 x hx).2
        rwa [show ((d + 1 : ℕ) : ℝ) / k - 1 = 0 by
          rw [← heq, div_self (by positivity : (k : ℝ) ≠ 0), sub_self],
          Real.rpow_zero, mul_one] at hle
    · cases d with
      | zero => omega
      | succ m =>
        obtain ⟨M, hM0, hM⟩ := weylConv_bdd_of_ge hk (by omega : k ≤ m + 1)
          (R := Fin.init R) fun i ↦ hR i.castSucc
        have hg := integrable_weylDensity hk (hR (Fin.last (m + 1)))
        have hf_int := (weylConv_basic hk (R := Fin.init R) fun i ↦ hR i.castSucc).1
        refine ⟨M * ∫ u : ℝ, weylDensity k (R (Fin.last (m + 1))) u,
          mul_nonneg hM0 (integral_nonneg (weylDensity_nonneg k _)), fun x ↦ ?_⟩
        rw [abs_of_nonneg ((weylConv_basic hk hR).2.nonneg x)]
        change ∫ t : ℝ, weylConv k (Fin.init R) t * weylDensity k (R (Fin.last (m + 1))) (x - t) ≤ _
        have hdom := (hg.comp_sub_left x).const_mul M
        have hleft := hdom.mono' (hf_int.aestronglyMeasurable.mul
          (hg.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left _ x)))
          (Filter.Eventually.of_forall fun t ↦ by
            simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (weylDensity_nonneg k _ _)]
            exact mul_le_mul_of_nonneg_right (hM t) (weylDensity_nonneg k _ _))
        exact (integral_mono hleft hdom fun t ↦ mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hM t)) (weylDensity_nonneg k _ _)).trans_eq
          (by rw [integral_const_mul, integral_sub_left_eq_self])

private lemma continuous_weylConv_of_ge {k d : ℕ} (hk : 1 ≤ k) (hd : k ≤ d)
    {R : Fin (d + 1) → ℝ} (hR : ∀ i, 0 ≤ R i) : Continuous (weylConv k R) := by
  cases d with
  | zero => omega
  | succ m =>
    obtain ⟨M, hM0, hM⟩ := weylConv_bdd_of_ge hk (by omega : k ≤ m + 1)
      (R := Fin.init R) fun i ↦ hR i.castSucc
    exact continuous_convolution_weylDensity_of_bdd hk (hR (Fin.last (m + 1))) hM0
      (weylConv_basic hk (R := Fin.init R) fun i ↦ hR i.castSucc).1.aestronglyMeasurable hM

private lemma fourier_ofReal_weylConv {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ} {R : Fin (d + 1) → ℝ}, (∀ i, 0 ≤ R i) → ∀ w : ℝ,
      𝓕 (fun x : ℝ ↦ (weylConv k R x : ℂ)) w =
        ∏ i : Fin (d + 1), weylOscIntegralReal k (R i) (-w)
  | 0, R, hR, w => by simpa [weylConv] using fourier_weylDensity hk (hR 0) (-w)
  | d + 1, R, hR, w => by
    have hf_int := (weylConv_basic hk (R := Fin.init R) fun i ↦ hR i.castSucc).1
    have hg_int := integrable_weylDensity hk (hR (Fin.last (d + 1)))
    have hcast : (fun x : ℝ ↦ (weylConv k R x : ℂ)) =
        (fun x : ℝ ↦ (weylConv k (Fin.init R) x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun x : ℝ ↦ (weylDensity k (R (Fin.last (d + 1))) x : ℂ)) := by
      ext x; dsimp only [weylConv, convolution_def, ContinuousLinearMap.mul_apply']
      rw [← integral_complex_ofReal]; simp_rw [Complex.ofReal_mul]
    have hlast : 𝓕 (fun x : ℝ ↦ (weylDensity k (R (Fin.last (d + 1))) x : ℂ)) w =
        weylOscIntegralReal k (R (Fin.last (d + 1))) (-w) := by
      simpa using fourier_weylDensity hk (hR (Fin.last (d + 1))) (-w)
    refine (congrArg (fun F : ℝ → ℂ ↦ 𝓕 F w) hcast).trans
      ((Real.fourier_mul_convolution_eq (R := ℂ) hf_int.ofReal hg_int.ofReal w).trans
        ((congrArg₂ (· * ·) (fourier_ofReal_weylConv hk (R := Fin.init R)
          (fun i ↦ hR i.castSucc) w) hlast).trans
          (Fin.prod_univ_castSucc fun i : Fin (d + 2) ↦ weylOscIntegralReal k (R i) (-w)).symm))

private lemma integral_prod_weylOscIntegralReal_mul_stdExp_eq_weylConv {k d : ℕ} (hk : 2 ≤ k)
    (hd : k ≤ d) {R : Fin (d + 1) → ℝ} (hR : ∀ i, 0 ≤ R i) (N : ℝ) :
    ∫ β : ℝ, (∏ i : Fin (d + 1), weylOscIntegralReal k (R i) β) * stdExp (-(β * N)) =
      (weylConv k R N : ℂ) := by
  set F : ℝ → ℂ := fun x ↦ (weylConv k R x : ℂ)
  have hF_int : Integrable F := (weylConv_basic (by omega) hR).1.ofReal
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp (continuous_weylConv_of_ge (by omega) hd hR)
  have hFT_eq : 𝓕 F = fun w : ℝ ↦ ∏ i : Fin (d + 1), weylOscIntegralReal k (R i) (-w) :=
    funext (fourier_ofReal_weylConv (by omega) hR)
  have hFT_int : Integrable (𝓕 F) := by
    rw [hFT_eq]
    have h1 := integrable_prod_weylOscIntegralReal_mul_stdExp hk (by omega : k + 1 ≤ d + 1)
      (c := fun _ : Fin (d + 1) ↦ (1 : ℝ)) (R := R) (fun _ ↦ zero_lt_one) hR 0
    simp only [one_mul, mul_zero, neg_zero, stdExp_zero, mul_one] at h1; exact h1.comp_neg
  have hinv := congrFun (hF_cont.fourierInv_fourier_eq hF_int hFT_int) N
  rw [Real.fourierInv_eq'] at hinv; dsimp only [F] at hinv
  rw [← hinv, hFT_eq, ← integral_neg_eq_self (f := fun v : ℝ ↦
    Complex.exp (↑(2 * Real.pi * inner ℝ v N) * Complex.I) •
      (fun w : ℝ ↦ ∏ i : Fin (d + 1), weylOscIntegralReal k (R i) (-w)) v)]
  congr 1; ext β; dsimp only; rw [smul_eq_mul, neg_neg, stdExp_def, mul_comm]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Exact evaluation of the Waring singular integral: for $k \ge 2$, $d \ge k + 1$, and $N > 0$,
$$\int_{\mathbb{R}} v_k(\beta; N^{1/k})^d\, e(-\beta N)\, d\beta
  = \frac{\Gamma(1 + 1/k)^d}{\Gamma(d/k)} N^{d/k - 1}.$$ -/
theorem integral_weylOscIntegralReal_pow_mul_stdExp {k d : ℕ} (hk : 2 ≤ k) (hd : k + 1 ≤ d)
    {N : ℝ} (hN : 0 < N) :
    ∫ β : ℝ, weylOscIntegralReal k (N ^ (1 / (k : ℝ))) β ^ d * stdExp (-(β * N)) =
      ((Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) *
        N ^ ((d : ℝ) / k - 1) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  set R : Fin (m' + 2) → ℝ := fun _ ↦ N ^ (1 / (k : ℝ))
  have hR_nn : ∀ i, 0 ≤ R i := fun _ ↦ Real.rpow_nonneg hN.le _
  have hmaster := integral_prod_weylOscIntegralReal_mul_stdExp_eq_weylConv hk
    (by omega : k ≤ m' + 1) hR_nn N
  simp only [R, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmaster
  rw [hmaster, weylConv_eq_exact_le (by omega) hR_nn hN
    fun _ ↦ (rpow_one_div_pow_eq (by omega) hN.le).ge]; rfl

/-- Non-vacuity specialization of `CircleMethod.integral_weylOscIntegralReal_pow_mul_stdExp` at
$(k, d, N) = (2, 3, 1)$: the singular integral for three squares at $N = 1$ equals $\pi / 4$. -/
theorem integral_weylOscIntegralReal_two_three :
    ∫ β : ℝ, weylOscIntegralReal 2 1 β ^ 3 * stdExp (-β) = ((Real.pi / 4 : ℝ) : ℂ) := by
  have h := integral_weylOscIntegralReal_pow_mul_stdExp (k := 2) (d := 3) (by omega) (by omega)
    (N := 1) zero_lt_one
  simp only [Real.one_rpow, mul_one, Nat.cast_ofNat] at h; rw [h]; congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hG]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-! ### Quantitative truncation comparisons for standard and generalized Waring boxes -/

private lemma weylConv_mono {k : ℕ} (hk : 1 ≤ k) :
    ∀ {d : ℕ} {R₁ R₂ : Fin (d + 1) → ℝ}, (∀ i, 0 ≤ R₁ i) → (∀ i, R₁ i ≤ R₂ i) →
      ∀ x, weylConv k R₁ x ≤ weylConv k R₂ x
  | 0, R₁, R₂, hR₁, hle, x => weylDensity_mono (hR₁ 0) (hle 0) x
  | d + 1, R₁, R₂, hR₁, hle, x => by
    have hR₂ : ∀ i, 0 ≤ R₂ i := fun i ↦ (hR₁ i).trans (hle i)
    have hb₁ := (weylConv_basic hk (R := Fin.init R₁) fun i ↦ hR₁ i.castSucc).2
    have hb₂ := (weylConv_basic hk (R := Fin.init R₂) fun i ↦ hR₂ i.castSucc).2
    exact integral_mono (hb₁.integrable_mul_sub (weylDensity_rpowEnv hk (hR₁ (Fin.last (d + 1)))) x)
      (hb₂.integrable_mul_sub (weylDensity_rpowEnv hk (hR₂ (Fin.last (d + 1)))) x) fun t ↦
      mul_le_mul (weylConv_mono hk (fun i ↦ hR₁ i.castSucc) (fun i ↦ hle i.castSucc) t)
        (weylDensity_mono (hR₁ (Fin.last (d + 1))) (hle (Fin.last (d + 1))) (x - t))
        (weylDensity_nonneg k _ _) (hb₂.nonneg t)

private lemma weylConv_const_sub_le_sum {k : ℕ} (hk : 1 ≤ k) :
    ∀ {m : ℕ} {R0 : ℝ}, 0 ≤ R0 → ∀ {R : Fin (m + 2) → ℝ},
      (∀ i, 0 ≤ R i) → (∀ i, R i ≤ R0) → ∀ x : ℝ,
      weylConv k (fun _ : Fin (m + 2) ↦ R0) x - weylConv k R x ≤
        ∑ i : Fin (m + 2),
          (weylConv k (fun _ : Fin (m + 1) ↦ R0) ⋆ᵣ
            (fun u ↦ weylDensity k R0 u - weylDensity k (R i) u)) x
  | 0, R0, hR0, R, hR, hRle, x => by
    have hgS := weylDensity_rpowEnv hk hR0
    rw [Fin.sum_univ_two]
    change (weylDensity k R0 ⋆ᵣ weylDensity k R0) x -
        (weylDensity k (R 0) ⋆ᵣ weylDensity k (R 1)) x ≤
      (weylDensity k R0 ⋆ᵣ (fun u ↦ weylDensity k R0 u - weylDensity k (R 0) u)) x +
      (weylDensity k R0 ⋆ᵣ (fun u ↦ weylDensity k R0 u - weylDensity k (R 1) u)) x
    rw [convolution_symm (f := weylDensity k R0)
      (f' := fun u ↦ weylDensity k R0 u - weylDensity k (R 0) u)
      (ContinuousLinearMap.mul ℝ ℝ) (by ext; simp)]
    exact hgS.convolution_sub_le (weylDensity_rpowEnv hk (hR 0)) hgS
      (weylDensity_rpowEnv hk (hR 1)) (weylDensity_sub_rpowEnv hk (hR 0) (hRle 0))
      (weylDensity_sub_rpowEnv hk (hR 1) (hRle 1))
      (fun t ↦ weylDensity_mono (hR 0) (hRle 0) t) (fun t ↦ weylDensity_mono (hR 1) (hRle 1) t) x
  | m + 1, R0, hR0, R, hR, hRle, x => by
    set fS := weylConv k (fun _ : Fin (m + 2) ↦ R0); set hS := weylConv k (fun _ : Fin (m + 1) ↦ R0)
    set f := weylConv k (Fin.init R); set gS := weylDensity k R0
    have hfS := weylConv_basic hk (R := fun _ : Fin (m + 2) ↦ R0) (fun _ ↦ hR0)
    have hhS := (weylConv_basic hk (R := fun _ : Fin (m + 1) ↦ R0) (fun _ ↦ hR0)).2
    have hf := weylConv_basic hk (R := Fin.init R) (fun i ↦ hR i.castSucc)
    have hgS := weylDensity_rpowEnv hk hR0
    have hdf : RpowEnv (fun t ↦ fS t - f t) (waringCoeff k (m + 2)) (((m + 2 : ℕ) : ℝ) / k) :=
      ⟨hfS.2.1, (hfS.1.sub hf.1).aestronglyMeasurable,
        fun t ht ↦ by dsimp only [fS, f]; rw [hfS.2.2.2.1 t ht, hf.2.2.2.1 t ht, sub_self],
        fun t ht ↦ ⟨sub_nonneg.mpr (weylConv_mono hk (fun i ↦ hR i.castSucc)
          (fun i ↦ hRle i.castSucc) t), (sub_le_self _ (hf.2.nonneg t)).trans (hfS.2.2.2.2 t ht).2⟩⟩
    have hstep1 := hfS.2.convolution_sub_le hf.2 hgS
      (weylDensity_rpowEnv hk (hR (Fin.last (m + 2)))) hdf
      (weylDensity_sub_rpowEnv hk (hR (Fin.last (m + 2))) (hRle (Fin.last (m + 2))))
      (fun t ↦ weylConv_mono hk (fun i ↦ hR i.castSucc) (fun i ↦ hRle i.castSucc) t)
      (fun t ↦ weylDensity_mono (hR (Fin.last (m + 2))) (hRle (Fin.last (m + 2))) t) x
    have hterm_ex : ∀ i : Fin (m + 2),
        Integrable (fun t : ℝ ↦ (hS ⋆ᵣ (fun u ↦ gS u - weylDensity k (R i.castSucc) u)) t *
          gS (x - t)) := fun i ↦
      (hhS.convolution (weylDensity_sub_rpowEnv hk (hR i.castSucc)
        (hRle i.castSucc))).integrable_mul_sub hgS x
    have hstep2 : ((fun t ↦ fS t - f t) ⋆ᵣ gS) x ≤
        ∑ i : Fin (m + 2), (fS ⋆ᵣ (fun u ↦ gS u - weylDensity k (R i.castSucc) u)) x := by
      refine (integral_mono (hdf.integrable_mul_sub hgS x)
        (integrable_finsetSum _ fun i _ ↦ hterm_ex i) fun t ↦ by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (weylConv_const_sub_le_sum hk hR0
            (fun i ↦ hR i.castSucc) (fun i ↦ hRle i.castSucc) t)
            (weylDensity_nonneg k _ _)).trans_eq ?_
      rw [integral_finsetSum _ fun i _ ↦ hterm_ex i]
      exact Finset.sum_congr rfl fun i _ ↦ hhS.convolution_swap_right
        (weylDensity_sub_rpowEnv hk (hR i.castSucc) (hRle i.castSucc)) hgS x
    rw [Fin.sum_univ_castSucc]; exact hstep1.trans (add_le_add hstep2 le_rfl)

private lemma gamma_add_inv_le_mul_gamma {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    Real.Gamma (t + 1 / (k : ℝ)) ≤ t * Real.Gamma t := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hinv_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
  have hconv := Real.convexOn_Gamma.2 (Set.mem_Ioi.mpr ht_pos)
    (Set.mem_Ioi.mpr (by linarith : 0 < t + 1)) (sub_nonneg.mpr hinv_le : 0 ≤ 1 - 1 / (k : ℝ))
    (by positivity : 0 ≤ 1 / (k : ℝ)) (by ring : (1 - 1 / (k : ℝ)) + 1 / (k : ℝ) = 1)
  rw [show (1 - 1 / (k : ℝ)) • t + (1 / (k : ℝ)) • (t + 1) = t + 1 / (k : ℝ) by
    simp only [smul_eq_mul]; ring, smul_eq_mul, smul_eq_mul, Real.Gamma_add_one ht_pos.ne'] at hconv
  have hlin : 1 + (t - 1) / (k : ℝ) ≤ t := by
    linarith [div_le_self (sub_nonneg.mpr ht) (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  exact hconv.trans ((by ring : _ = (1 + (t - 1) / (k : ℝ)) * Real.Gamma t).trans_le
    (mul_le_mul_of_nonneg_right hlin (Real.Gamma_pos_of_pos ht_pos).le))

private lemma one_half_lt_gamma_one_add_inv {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) < Real.Gamma (1 + 1 / (k : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := 1 + 1 / (k : ℝ)
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < k)]
  have ht32 : t ≤ 3 / 2 := by dsimp [t]; linarith [one_div_le_one_div_of_le two_pos hk2]
  have hsqrt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d2]
  have hrpow : (1 : ℝ) ≤ t ^ (t - 1 / 2) := Real.one_le_rpow ht1 (by linarith)
  have hexp : (1 / 5 : ℝ) < Real.exp (-t) := by
    rw [Real.exp_neg, ← one_div, one_div_lt_one_div (by norm_num) (Real.exp_pos t)]
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : Real.exp 1 ^ 3 < 25 := by nlinarith [sq_nonneg (Real.exp 1), (Real.exp_pos 1).le]
    exact (Real.exp_le_exp.mpr ht32).trans_lt (by nlinarith [Real.exp_pos (3 / 2)])
  have h1 : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) := by nlinarith
  exact (by nlinarith [Real.exp_pos (-t)] :
    (1 / 2 : ℝ) < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)).trans
    (Real.sqrt_two_pi_mul_rpow_lt_Gamma (lt_of_lt_of_le zero_lt_one ht1))

private lemma weylConv_diff_term_le {k m : ℕ} (hk : 2 ≤ k) (hm : k ≤ m + 1) {N r : ℝ}
    (hN : 0 < N) (hr0 : 0 ≤ r) (hrN : r ≤ N ^ (1 / (k : ℝ))) :
    (weylConv k (fun _ : Fin (m + 1) ↦ N ^ (1 / (k : ℝ))) ⋆ᵣ
        (fun u ↦ weylDensity k (N ^ (1 / (k : ℝ))) u - weylDensity k r u)) N ≤
      2 * (2 * (N - r ^ k) / N) ^ (((m + 1 : ℕ) : ℝ) / k) *
        (waringCoeff k (m + 2) * N ^ (((m + 2 : ℕ) : ℝ) / k - 1)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  set R0 : ℝ := N ^ (1 / (k : ℝ)); have hR0 : 0 ≤ R0 := Real.rpow_nonneg hN.le _
  have hR0k : R0 ^ k = N := rpow_one_div_pow_eq hk1 hN.le
  set A : ℝ := r ^ k; have hAN : A ≤ N := (pow_le_pow_left₀ hr0 hrN k).trans_eq hR0k
  set t : ℝ := ((m + 1 : ℕ) : ℝ) / k
  have ht1 : 1 ≤ t := by dsimp [t]; rw [one_le_div hk_pos]; exact_mod_cast hm
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  set M : ℝ := waringCoeff k (m + 2) * N ^ (((m + 2 : ℕ) : ℝ) / k - 1)
  have hM_pos : 0 < M :=
    mul_pos (waringCoeff_pos hk1 (by omega : 1 ≤ m + 2)) (Real.rpow_pos_of_pos hN _)
  have hf_env := (weylConv_basic hk1 (R := fun _ : Fin (m + 1) ↦ R0) (fun _ ↦ hR0)).2
  rcases lt_or_ge A (N / 2) with hsmall | hlarge
  · have hge1 : 1 ≤ (2 * (N - A) / N) ^ t :=
      Real.one_le_rpow ((one_le_div hN).mpr (by linarith)) ht_pos.le
    have hfull : (weylConv k (fun _ : Fin (m + 1) ↦ R0) ⋆ᵣ
          (fun u ↦ weylDensity k R0 u - weylDensity k r u)) N ≤ M :=
      (integral_mono (hf_env.integrable_mul_sub (weylDensity_sub_rpowEnv hk1 hr0 hrN) N)
        (hf_env.integrable_mul_sub (weylDensity_rpowEnv hk1 hR0) N) fun u ↦
        mul_le_mul_of_nonneg_left (sub_le_self _ (weylDensity_nonneg k _ _))
          (hf_env.nonneg u)).trans_eq
        (weylConv_eq_exact_le hk1 (fun _ ↦ hR0) hN (fun _ ↦ hR0k.ge))
    nlinarith
  · have hA_pos : 0 < A := by linarith
    have hex_np : 1 / (k : ℝ) - 1 ≤ 0 := by
      linarith [div_le_one_of_le₀ (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) hk_pos.le]
    rw [convolution_mul_swap (f := weylConv k (fun _ : Fin (m + 1) ↦ R0))
      (g := fun u ↦ weylDensity k R0 u - weylDensity k r u) (x := N)]
    set K : ℝ := waringCoeff k (m + 1) * ((1 / (k : ℝ)) * A ^ (1 / (k : ℝ) - 1))
    have hdom_int : Integrable ((Set.Ico A N).indicator (fun u : ℝ ↦ K * (N - u) ^ (t - 1))) :=
      (integrable_indicator_iff measurableSet_Ico).mpr
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ ↦ Or.inr (sub_nonneg.mpr ht1))).integrableOn_Icc.mono_set
          Set.Ico_subset_Icc_self)
    have hex_left : Integrable (fun u : ℝ ↦ weylConv k (fun _ : Fin (m + 1) ↦ R0) (N - u) *
        (weylDensity k R0 u - weylDensity k r u)) := by
      simpa only [sub_sub_cancel] using
        (hf_env.integrable_mul_sub (weylDensity_sub_rpowEnv hk1 hr0 hrN) N).comp_sub_left N
    have hpt : ∀ u : ℝ,
        weylConv k (fun _ : Fin (m + 1) ↦ R0) (N - u) * (weylDensity k R0 u - weylDensity k r u) ≤
          (Set.Ico A N).indicator (fun u : ℝ ↦ K * (N - u) ^ (t - 1)) u := fun u ↦ by
      by_cases hu : u ∈ Set.Ico A N
      · rw [Set.indicator_of_mem hu]
        exact (mul_le_mul (hf_env.2.2.2 (N - u) (sub_pos.mpr hu.2)).2
          ((sub_le_self _ (weylDensity_nonneg k r u)).trans
            ((weylDensity_le_rpow k R0 (lt_of_lt_of_le hA_pos hu.1)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hA_pos hu.1 hex_np)
                (by positivity)))) (sub_nonneg.mpr (weylDensity_mono hr0 hrN u))
          (mul_nonneg (waringCoeff_pos hk1 (Nat.succ_pos m)).le
            (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))).trans_eq (by dsimp [K]; ring)
      · rw [Set.indicator_of_notMem hu]; simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hu
        rcases hu with hltA | hgeN
        · rcases le_or_gt u 0 with hu0 | hu0
          · simp [weylDensity_eq_zero_of_nonpos k _ hu0]
          · have h1 : 0 < u ∧ u < R0 ^ k := ⟨hu0, hR0k.symm ▸ lt_of_lt_of_le hltA hAN⟩
            have h2 : 0 < u ∧ u < r ^ k := ⟨hu0, hltA⟩
            simp [weylDensity, h1, h2]
        · rw [hf_env.2.2.1 (N - u) (by linarith), zero_mul]
    have hcoeff_le : waringCoeff k (m + 1) * (1 / (k : ℝ)) / t ≤ waringCoeff k (m + 2) := by
      have hG1 := one_half_lt_gamma_one_add_inv hk
      have hG1_pos : 0 < Real.Gamma (1 + 1 / (k : ℝ)) := lt_trans (by norm_num) hG1
      have hGt_pos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht_pos
      have hGnext_pos : 0 < Real.Gamma (((m + 2 : ℕ) : ℝ) / k) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hgam := gamma_add_inv_le_mul_gamma hk1 ht1
      rw [show t + 1 / (k : ℝ) = ((m + 2 : ℕ) : ℝ) / k by dsimp [t]; push_cast; ring] at hgam
      rw [show waringCoeff k (m + 1) * (1 / (k : ℝ)) / t =
          waringCoeff k (m + 2) * ((1 / (k : ℝ)) / Real.Gamma (1 + 1 / (k : ℝ))) *
            (Real.Gamma (((m + 2 : ℕ) : ℝ) / k) / (t * Real.Gamma t)) by
        dsimp [waringCoeff, t]; rw [pow_succ]
        field_simp [hG1_pos.ne', hGt_pos.ne', hGnext_pos.ne', ht_pos.ne']; ring]
      have hw_nn := (waringCoeff_pos hk1 (by omega : 1 ≤ m + 2)).le
      exact (mul_le_of_le_one_right (mul_nonneg hw_nn (div_nonneg (by positivity) hG1_pos.le))
        ((div_le_one (mul_pos ht_pos hGt_pos)).mpr hgam)).trans
        (mul_le_of_le_one_right hw_nn ((div_le_one hG1_pos).mpr (by
          linarith [one_div_le_one_div_of_le two_pos (by exact_mod_cast hk : (2 : ℝ) ≤ k)])))
    have hpow_fac : A ^ (1 / (k : ℝ) - 1) * (N - A) ^ t =
        (N / A) ^ (1 - 1 / (k : ℝ)) * ((N - A) / N) ^ t * N ^ (((m + 2 : ℕ) : ℝ) / k - 1) := by
      rw [Real.div_rpow hN.le hA_pos.le, div_eq_mul_inv (N ^ _) (A ^ _),
        ← Real.rpow_neg hA_pos.le, neg_sub, Real.div_rpow (sub_nonneg.mpr hAN) hN.le,
        div_eq_mul_inv ((N - A) ^ t) (N ^ t), ← Real.rpow_neg hN.le]
      have h3 : N ^ (1 - 1 / (k : ℝ)) * N ^ (-t) * N ^ (((m + 2 : ℕ) : ℝ) / k - 1) = 1 := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN,
          show (1 - 1 / (k : ℝ)) + -t + (((m + 2 : ℕ) : ℝ) / k - 1) = 0 by
            dsimp [t]; push_cast; ring, Real.rpow_zero]
      calc A ^ (1 / (k : ℝ) - 1) * (N - A) ^ t
          = (N ^ (1 - 1 / (k : ℝ)) * N ^ (-t) * N ^ (((m + 2 : ℕ) : ℝ) / k - 1)) *
              (A ^ (1 / (k : ℝ) - 1) * (N - A) ^ t) := by rw [h3, one_mul]
        _ = _ := by ring
    have hNA_le2 : (N / A) ^ (1 - 1 / (k : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow (div_nonneg hN.le hA_pos.le) ((div_le_iff₀ hA_pos).mpr (by linarith))
        (by linarith)).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith [one_div_pos.mpr hk_pos])).trans_eq (Real.rpow_one 2))
    have hfrac_le : ((N - A) / N) ^ t ≤ (2 * (N - A) / N) ^ t :=
      Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hAN) hN.le)
        (by rw [mul_div_assoc]; linarith [div_nonneg (sub_nonneg.mpr hAN) hN.le]) ht_pos.le
    refine (integral_mono hex_left hdom_int hpt).trans ?_
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hAN, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ (t - 1)) N, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ht_pos.ne', sub_zero,
      show K * ((N - A) ^ t / t) =
        (waringCoeff k (m + 1) * (1 / (k : ℝ)) / t) * (A ^ (1 / (k : ℝ) - 1) * (N - A) ^ t) by
        dsimp [K]; ring]
    have hmid : (waringCoeff k (m + 1) * (1 / (k : ℝ)) / t) *
        (A ^ (1 / (k : ℝ) - 1) * (N - A) ^ t) ≤
        (N / A) ^ (1 - 1 / (k : ℝ)) * ((N - A) / N) ^ t * M :=
      (mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg (Real.rpow_nonneg hA_pos.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hAN) _))).trans_eq (by rw [hpow_fac]; dsimp [M]; ring)
    exact hmid.trans (mul_le_mul_of_nonneg_right (mul_le_mul hNA_le2 hfrac_le
      (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hAN) hN.le) _) zero_le_two) hM_pos.le)

private lemma pow_sub_floor_pow_div_le {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 < T) :
    (T ^ k - (⌊T⌋₊ : ℝ) ^ k) / T ^ k ≤ (k : ℝ) / T := by
  set X : ℝ := (⌊T⌋₊ : ℝ); have hXT : X ≤ T := Nat.floor_le hT.le
  have hsum : ∑ i ∈ Finset.range k, T ^ i * X ^ (k - 1 - i) ≤ (k : ℝ) * T ^ (k - 1) := by
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hXT (k - 1 - i))
      (pow_nonneg hT.le i)
    rwa [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))] at hle
  have hpow_sub : T ^ k - X ^ k ≤ (k : ℝ) * T ^ (k - 1) := by
    rw [← geom_sum₂_mul T X k]
    exact (mul_le_mul hsum (by linarith [Nat.lt_floor_add_one T] : T - X ≤ 1)
      (sub_nonneg.mpr hXT) (by positivity)).trans_eq (mul_one _)
  have hTk : T * T ^ (k - 1) = T ^ k := by
    simpa [Nat.sub_add_cancel hk] using (pow_succ' T (k - 1)).symm
  rw [div_le_div_iff₀ (pow_pos hT k) hT]
  exact (mul_le_mul_of_nonneg_right hpow_sub hT.le).trans_eq (by rw [← hTk]; ring)

/-- Quantitative truncation comparison for generalized Waring boxes: replacing the continuous box
limits $(N / c_i)^{1/k}$ by their integer floors $X_i = \lfloor (N / c_i)^{1/k} \rfloor$ in the
singular integral $\int_{\mathbb{R}} (\prod_i v_k(c_i \beta; X_i)) e(-\beta N)\, d\beta$
incurs relative error at most $2 d (2 k (c_{\max} / N)^{1/k})^{(d - 1) / k}$. -/
theorem norm_integral_prod_weylOscIntegral_sub_singularIntegral_le {k d N cMax : ℕ} (hk : 2 ≤ k)
    (hd : k + 1 ≤ d) (hN : 1 ≤ N) {c : Fin d → ℕ} (hc1 : ∀ i, 1 ≤ c i) (hcMax : ∀ i, c i ≤ cMax) :
    ‖(∫ β : ℝ,
        (∏ i : Fin d,
          weylOscIntegral k ⌊((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))⌋₊ ((c i : ℝ) * β)) *
          stdExp (-(β * (N : ℝ)))) -
      (((∏ i : Fin d, (c i : ℝ) ^ (-(1 / (k : ℝ)))) *
        (Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) *
          (N : ℝ) ^ ((d : ℝ) / k - 1)) : ℝ) : ℂ)‖ ≤
      (2 * (d : ℝ) *
        (2 * (k : ℝ) * ((cMax : ℝ) / (N : ℝ)) ^ (1 / (k : ℝ))) ^ (((d - 1 : ℕ) : ℝ) / k)) *
        ((∏ i : Fin d, (c i : ℝ) ^ (-(1 / (k : ℝ)))) *
          (Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) *
            (N : ℝ) ^ ((d : ℝ) / k - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hc1 hcMax hd ⊢
  have hk1 : 1 ≤ k := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set P : ℝ := ∏ i : Fin (m' + 2), (c i : ℝ) ^ (-(1 / (k : ℝ)))
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (by exact_mod_cast hc1 i) _
  set R0 : ℝ := (N : ℝ) ^ (1 / (k : ℝ))
  have hR0 : 0 ≤ R0 := Real.rpow_nonneg hN_pos.le _
  have hR0k : R0 ^ k = (N : ℝ) := rpow_one_div_pow_eq hk1 hN_pos.le
  set R : Fin (m' + 2) → ℝ := fun i ↦
    (c i : ℝ) ^ (1 / (k : ℝ)) * (⌊((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))⌋₊ : ℝ)
  have hR : ∀ i, 0 ≤ R i := fun i ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hRle : ∀ i, R i ≤ R0 := fun i ↦ by
    have hci_pos : (0 : ℝ) < c i := by exact_mod_cast hc1 i
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hci_pos.le _)).trans_eq (by
        rw [← Real.mul_rpow hci_pos.le (by positivity), mul_div_cancel₀ _ hci_pos.ne'])
  have hint_eq : (∫ β : ℝ,
      (∏ i : Fin (m' + 2),
        weylOscIntegral k ⌊((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))⌋₊ ((c i : ℝ) * β)) *
        stdExp (-(β * (N : ℝ)))) = (P : ℂ) * (weylConv k R (N : ℝ) : ℂ) := by
    have hprod : ∀ β : ℝ,
        (∏ i : Fin (m' + 2),
          weylOscIntegral k ⌊((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))⌋₊ ((c i : ℝ) * β)) =
        (P : ℂ) * ∏ i : Fin (m' + 2), weylOscIntegralReal k (R i) β := fun β ↦ by
      have hfac : ∀ i : Fin (m' + 2),
          weylOscIntegral k ⌊((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))⌋₊ ((c i : ℝ) * β) =
          (((c i : ℝ) ^ (-(1 / (k : ℝ))) : ℝ) : ℂ) * weylOscIntegralReal k (R i) β := fun i ↦ by
        have hci_pos : (0 : ℝ) < c i := by exact_mod_cast hc1 i
        rw [← weylOscIntegralReal_natCast, show (⌊((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))⌋₊ : ℝ) =
          (c i : ℝ) ^ (-(1 / (k : ℝ))) * R i by
            dsimp [R]; rw [← mul_assoc, ← Real.rpow_add hci_pos, neg_add_cancel, Real.rpow_zero,
              one_mul]]
        exact weylOscIntegralReal_scale hk1 hci_pos (hR i) β
      simp_rw [hfac, Finset.prod_mul_distrib]; dsimp [P]; rw [Complex.ofReal_prod]
    simp_rw [hprod, mul_assoc]
    rw [integral_const_mul, integral_prod_weylOscIntegralReal_mul_stdExp_eq_weylConv hk
      (by omega : k ≤ m' + 1) hR (N : ℝ)]
  set M : ℝ := waringCoeff k (m' + 2) * (N : ℝ) ^ (((m' + 2 : ℕ) : ℝ) / k - 1)
  have hM_eq : weylConv k (fun _ : Fin (m' + 2) ↦ R0) (N : ℝ) = M :=
    weylConv_eq_exact_le hk1 (fun _ ↦ hR0) hN_pos (fun _ ↦ hR0k.ge)
  change ‖_ - ((P * M : ℝ) : ℂ)‖ ≤ _ * (P * M)
  rw [hint_eq, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hP_pos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  nth_rw 1 [← hM_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr (weylConv_mono hk1 hR hRle (N : ℝ)))]
  have hterm_le : ∀ i : Fin (m' + 2),
      2 * (2 * ((N : ℝ) - R i ^ k) / (N : ℝ)) ^ (((m' + 1 : ℕ) : ℝ) / k) * M ≤
      2 * (2 * (k : ℝ) * ((cMax : ℝ) / (N : ℝ)) ^ (1 / (k : ℝ))) ^
        (((m' + 1 : ℕ) : ℝ) / k) * M := fun i ↦ by
    have hci_pos : (0 : ℝ) < c i := by exact_mod_cast hc1 i
    set T : ℝ := ((N : ℝ) / (c i : ℝ)) ^ (1 / (k : ℝ))
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (div_pos hN_pos hci_pos) _
    have hgap : ((N : ℝ) - R i ^ k) / (N : ℝ) = (T ^ k - (⌊T⌋₊ : ℝ) ^ k) / T ^ k := by
      have hTk : T ^ k = (N : ℝ) / (c i : ℝ) := rpow_one_div_pow_eq hk1 (by positivity)
      have hRik : R i ^ k = (c i : ℝ) * (⌊T⌋₊ : ℝ) ^ k := by
        dsimp [R, T]; rw [mul_pow, rpow_one_div_pow_eq hk1 hci_pos.le]
      rw [hRik, hTk]; field_simp [hci_pos.ne', hN_pos.ne']
    have hinvT : 1 / T ≤ ((cMax : ℝ) / (N : ℝ)) ^ (1 / (k : ℝ)) := by
      dsimp [T]; rw [one_div, ← Real.inv_rpow (div_pos hN_pos hci_pos).le, inv_div]
      exact Real.rpow_le_rpow (div_nonneg hci_pos.le hN_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hcMax i) hN_pos.le) (by positivity)
    have hbase : 2 * ((N : ℝ) - R i ^ k) / (N : ℝ) ≤
        2 * (k : ℝ) * ((cMax : ℝ) / (N : ℝ)) ^ (1 / (k : ℝ)) := by
      rw [mul_div_assoc, hgap]
      exact ((mul_le_mul_of_nonneg_left (pow_sub_floor_pow_div_le hk1 hT_pos) zero_le_two).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hinvT (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr
        ((pow_le_pow_left₀ (hR i) (hRle i) k).trans_eq hR0k))) hN_pos.le) hbase (by positivity))
      zero_le_two) (mul_nonneg (waringCoeff_pos hk1 (by omega : 1 ≤ m' + 2)).le
        (Real.rpow_nonneg hN_pos.le _))
  have htot := ((weylConv_const_sub_le_sum hk1 hR0 hR hRle (N : ℝ)).trans
    (Finset.sum_le_sum fun i _ ↦ (weylConv_diff_term_le hk (by omega : k ≤ m' + 1) hN_pos
      (hR i) (hRle i)).trans (hterm_le i))).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left htot hP_pos.le).trans_eq (by ring)

/-- Quantitative truncation comparison for standard Waring boxes: replacing $N^{1/k}$ by
$X = \lfloor N^{1/k} \rfloor$ in $\int_{\mathbb{R}} v_k(\beta; X)^d e(-\beta N)\, d\beta$ incurs
relative error at most $2 d (2 k / X)^{(d - 1) / k}$. -/
theorem norm_integral_weylOscIntegral_sub_singularIntegral_le {k d N : ℕ} (hk : 2 ≤ k)
    (hd : k + 1 ≤ d) (hN : 1 ≤ N) :
    ‖(∫ β : ℝ,
        weylOscIntegral k ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ β ^ d * stdExp (-(β * (N : ℝ)))) -
      ((Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) *
        (N : ℝ) ^ ((d : ℝ) / k - 1) : ℝ) : ℂ)‖ ≤
      (2 * (d : ℝ) *
        ((2 * (k : ℝ)) / (⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / k)) *
        (Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) *
          (N : ℝ) ^ ((d : ℝ) / k - 1)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hgen := norm_integral_prod_weylOscIntegral_sub_singularIntegral_le hk hd hN
    (cMax := 1) (c := fun _ : Fin d ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  simp only [Nat.cast_one, div_one, one_mul, Real.one_rpow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hgen
  refine hgen.trans ?_
  set X : ℕ := ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
  have hX_pos : (0 : ℝ) < X := by
    exact_mod_cast Nat.le_floor (by
      simpa using Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) (by positivity) :
      ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)))
  have hbase : 2 * (k : ℝ) * (1 / (N : ℝ)) ^ (1 / (k : ℝ)) ≤ (2 * (k : ℝ)) / (X : ℝ) := by
    rw [Real.div_rpow zero_le_one hN_pos.le, Real.one_rpow, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) hX_pos
      (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity))
      (by positivity))
    (mul_nonneg (waringCoeff_pos (by omega) (by omega)).le (Real.rpow_nonneg hN_pos.le _))

/-! ### Dimension-free Stirling Gamma ratio bounds -/

/-- Dimension-free two-sided Stirling bounds on the Waring singular-integral Gamma ratio
$\Gamma(1 + 1/k)^d / \Gamma(d/k)$: for every $k \ge 2$, there exist $c_1, c_2 > 0$ depending only
on $k$ such that $c_1^d d^{-d/k} \le \Gamma(1 + 1/k)^d / \Gamma(d/k) \le c_2^d d^{-d/k}$ for all
$d \ge 1$. -/
theorem exists_gamma_ratio_dimension_free_bounds {k : ℕ} (hk : 2 ≤ k) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ d : ℕ, 1 ≤ d →
      c₁ ^ d * (d : ℝ) ^ (-((d : ℝ) / k)) ≤
        Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) ∧
      Real.Gamma (1 + 1 / (k : ℝ)) ^ d / Real.Gamma ((d : ℝ) / k) ≤
        c₂ ^ d * (d : ℝ) ^ (-((d : ℝ) / k)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hG1_pos : 0 < Real.Gamma (1 + 1 / (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  set A : ℝ := Real.Gamma (1 + 1 / (k : ℝ)) * (k : ℝ) ^ (1 / (k : ℝ)) * Real.exp (1 / (k : ℝ))
  have hA_pos : 0 < A := by positivity
  set B : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * Real.exp ((k : ℝ) / 12))
  have hB_pos : 0 < B := by positivity
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.two_le_pi]
  have hB_le_one : B ≤ 1 := div_le_one_of_le₀ (by
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num : -(1 / 2 : ℝ) ≤ 0),
      Real.one_le_exp (by positivity : (0 : ℝ) ≤ (k : ℝ) / 12)]) (by positivity)
  refine ⟨B * A, 2 * A, by positivity, by positivity, fun d hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set t : ℝ := (d : ℝ) / k
  have ht_pos : 0 < t := div_pos hd_pos hk_pos
  have hst_id : Real.Gamma (1 + 1 / (k : ℝ)) ^ d /
      (Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t)) =
      (t ^ (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) * (A ^ d * (d : ℝ) ^ (-t)) := by
    have h1 : t ^ t = (d : ℝ) ^ t / ((k : ℝ) ^ (1 / (k : ℝ))) ^ d := by
      dsimp [t]; rw [Real.div_rpow hd_pos.le hk_pos.le, ← Real.rpow_natCast _ d,
        ← Real.rpow_mul hk_pos.le]; congr 2; ring
    have h2 : Real.exp (-t) = (Real.exp (1 / (k : ℝ)) ^ d)⁻¹ := by
      dsimp [t]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [show t ^ (t - 1 / 2) = t ^ t * t ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_add ht_pos, sub_eq_add_neg], h1, h2, Real.rpow_neg hd_pos.le,
      Real.rpow_neg ht_pos.le]
    dsimp [A]; rw [mul_pow, mul_pow]
    field_simp [(Real.rpow_pos_of_pos hd_pos _).ne', (Real.rpow_pos_of_pos ht_pos _).ne',
      (pow_pos (Real.rpow_pos_of_pos hk_pos _) d).ne', (pow_pos (Real.exp_pos _) d).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  constructor
  · have hstep := div_le_div_of_nonneg_left (pow_nonneg hG1_pos.le d)
      (Real.Gamma_pos_of_pos ht_pos) (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht_pos).le
    rw [← div_div, hst_id, mul_div_right_comm, div_div] at hstep
    have hfac : B ^ d ≤ t ^ (1 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * t))) :=
      (pow_le_of_le_one hB_pos.le hB_le_one (Nat.ne_zero_of_lt hd)).trans
        (div_le_div₀ (by positivity) (by
          rw [Real.rpow_neg hk_pos.le, ← Real.inv_rpow hk_pos.le]
          exact Real.rpow_le_rpow (by positivity)
            (by dsimp [t]; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hd1 hk_pos.le)
            (by norm_num)) (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              dsimp [t]; rw [show 1 / (12 * ((d : ℝ) / k)) = (k : ℝ) / (12 * d) by
                field_simp [hk_pos.ne', hd_pos.ne']]
              exact div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)))
          (by positivity)))
    exact ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans hstep).trans_eq'
      (by rw [mul_pow B A d, mul_assoc])
  · have hstep := div_le_div_of_nonneg_left (pow_nonneg hG1_pos.le d)
      (by positivity : 0 < Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t))
      (Real.sqrt_two_pi_mul_rpow_lt_Gamma ht_pos).le
    rw [hst_id] at hstep
    have hfac : t ^ (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi) ≤ (2 : ℝ) ^ d :=
      (div_le_self (by positivity) hsqrt1).trans
        (((Real.rpow_le_rpow ht_pos.le (div_le_self hd_pos.le hk1) (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _))).trans
          (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le))
    exact hstep.trans ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq
      (by rw [mul_pow (2 : ℝ) A d, mul_assoc]))

end CircleMethod
