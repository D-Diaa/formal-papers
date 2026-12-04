module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Finite Hankel-Contour Cauchy Fractional Differintegrals

Develops the finite Hankel-contour Cauchy fractional differintegral $D_{c+}^\nu f(x)$ on
$\mathbb{C}$ directly on `Mathlib`:

## Main declarations

- `Complex.IsNonNegIntOrder`, `Complex.IsNonNegIntOrder.Gamma_add_one_ne_zero`,
  `Complex.isNonNegIntOrder_zero`, `Complex.not_isNonNegIntOrder_neg_one`,
  `Complex.IsNonNegIntOrder.sub_nat`,
  `Complex.IsNonNegIntOrder.gamma_add_one_div_factorial_mul_gamma_sub`: negative-integer order
  exclusion ($\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$) and Gamma-binomial identity.
- `Complex.rayAlignedCpow`, `Complex.div_sub_mem_slitPlane_iff`,
  `Complex.ball_subset_rayAlignedSlitDomain`, `Complex.hasDerivAt_rayAlignedCpow`,
  `Complex.differentiableOn_rayAlignedCpow`, `Complex.rayAlignedCpow_zero_of_pos_real`,
  `Complex.rayAlignedCpow_zero_eq_cpow_of_segment`,
  `Complex.rayAlignedCpow_zero_eq_cpow_of_closedBall_slitPlane`,
  `Complex.intervalIntegrable_rayAlignedCpow_radial`: branch of $(z - c)^b$ cut along
  $\{c - t(x - c) : t \ge 0\}$, its holomorphy and derivative, and agreement with principal `cpow`.
- `Complex.hankelCauchyContourIntegral`, `Complex.hankelCauchyDifferintegral`,
  `Complex.hankelCauchyDifferintegral_smul`, `Complex.hankelCauchyDifferintegral_add`,
  `Complex.hankelCauchyDifferintegral_congr_on_contour`,
  `Complex.hankelCauchyDifferintegral_neg_one_eq_zero`,
  `Complex.hankelCauchyContourIntegral_mul_sub_pow`,
  `Complex.hankelCauchyContourIntegral_eq_scaled`: finite Hankel-contour integral and Cauchy
  fractional differintegral, $\mathbb{C}$-linearity, pole vanishing witness, order shift by
  $(z - x)^n$, and dimensionless scaling.
- `Complex.hankelCauchyContourIntegral_radius_invariance`,
  `Complex.hankelCauchyDifferintegral_radius_invariance`,
  `Complex.hankelCauchyDifferintegral_natCast_eq_cauchy_circleIntegral`,
  `Complex.hankelCauchyDifferintegral_natCast_eq_iteratedDeriv`,
  `Complex.hankelCauchyDifferintegral_eq_rl_integral_of_re_lt_zero`,
  `Complex.hankelCauchyDifferintegral_eq_rl_segment_integral_of_re_lt_zero`: radius invariance,
  integer-order reduction to Cauchy's integral formula and `iteratedDeriv`, and Riemann–Liouville
  integral equivalence for $\mathrm{Re}(\nu) < 0$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval NNReal Real Topology

namespace Complex

/-! ### Internal analytic helpers -/

section InternalHelpers

private lemma norm_ofReal_nonneg {t : ℝ} (ht : 0 ≤ t) : ‖(t : ℂ)‖ = t := by
  rw [norm_real, Real.norm_of_nonneg ht]

private lemma cpow_mul_self {z : ℂ} (hz : z ≠ 0) (a : ℂ) : z ^ a * z = z ^ (a + 1) := by
  rw [cpow_add _ _ hz, cpow_one]

private lemma exp_sub_exp_neg_eq_two_mul_I_mul_sin (z : ℂ) :
    exp (I * z) - exp (-I * z) = 2 * I * sin z := by
  rw [sin, show -z * I = -(I * z) by ring, show z * I = I * z by ring,
    show -I * z = -(I * z) by ring]
  have h : (exp (-(I * z)) - exp (I * z)) * I / 2 * (2 * I) =
      (exp (-(I * z)) - exp (I * z)) * I ^ 2 := by ring
  rw [mul_comm (2 * I), h, I_sq]; ring

private lemma norm_unitDir {c x : ℂ} (hxc : x ≠ c) : ‖((‖x - c‖ : ℂ)⁻¹ * (x - c))‖ = 1 := by
  have hL : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  rw [norm_mul, norm_inv, norm_ofReal_nonneg hL.le, inv_mul_cancel₀ hL.ne']

private lemma unitDir_ne_zero {c x : ℂ} (hxc : x ≠ c) : ((‖x - c‖ : ℂ)⁻¹ * (x - c)) ≠ 0 := by
  intro h; have := norm_unitDir hxc; rw [h, norm_zero] at this; norm_num at this

private lemma cpow_sub_eq_norm_cpow_mul_unitDir_cpow {c x : ℂ} (hxc : x ≠ c) (α : ℂ) :
    (x - c) ^ α = (‖x - c‖ : ℂ) ^ α * (((‖x - c‖ : ℂ)⁻¹ * (x - c)) ^ α) := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hL : 0 < ‖x - c‖ := norm_pos_iff.mpr hsub
  rw [cpow_def_of_ne_zero hsub, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hL.ne'),
    cpow_def_of_ne_zero (unitDir_ne_zero hxc), ← exp_add]
  congr 1
  have harg : (((‖x - c‖ : ℂ)⁻¹ * (x - c))).arg = (x - c).arg := by
    rw [mul_comm, ← ofReal_inv, arg_mul_real (inv_pos.mpr hL)]
  rw [log, log, log, norm_unitDir hxc, Real.log_one, ofReal_zero, zero_add, harg,
    norm_ofReal_nonneg hL.le, arg_ofReal_of_nonneg hL.le, ofReal_zero, zero_mul, add_zero]
  ring

private lemma continuousOn_ofReal_cpow {a b : ℝ} (ha : 0 < a) (μ : ℂ) :
    ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ μ) (Icc a b) :=
  continuousOn_of_forall_continuousAt fun _ hρ ↦
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ μ)
      (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (ha.trans_le hρ.1)))
      continuous_ofReal.continuousAt

private lemma intervalIntegrable_cpow_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (μ : ℂ)
    {g : ℝ → ℂ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) ^ μ * g ρ) volume a b :=
  hg.continuousOn_mul (by rw [uIcc_of_le hab]; exact continuousOn_ofReal_cpow ha μ)

private lemma mem_segment_sub_mul_unitDir {c x : ℂ} {ρ : ℝ} (hxc : x ≠ c)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ ‖x - c‖) :
    x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) ∈ segment ℝ c x := by
  have hL : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  rw [segment_eq_image']
  refine ⟨1 - ρ / ‖x - c‖, ⟨sub_nonneg.mpr ((div_le_one hL).mpr h1),
    sub_le_self _ (div_nonneg h0 hL.le)⟩, ?_⟩
  simp only [real_smul, ofReal_sub, ofReal_one, ofReal_div]; rw [div_eq_mul_inv]; ring

private lemma mem_closedBall_arc {c x : ℂ} {r : ℝ} (hxc : x ≠ c) (hr : 0 ≤ r) (θ : ℝ) :
    x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) ∈ closedBall x r := by
  rw [mem_closedBall, dist_eq_norm,
    show x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) - x =
      (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)) by ring,
    norm_mul, norm_mul, norm_ofReal_nonneg hr, mul_comm I (θ : ℂ), norm_exp_ofReal_mul_I,
    norm_unitDir hxc, mul_one, mul_one]

end InternalHelpers

/-! ### Non-negative-integer exclusion predicate and Gamma-binomial identity -/

section NonNegIntOrder

/-- Predicate asserting that $\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$, i.e. $\nu + 1$ avoids
all poles of `Complex.Gamma`. -/
def IsNonNegIntOrder (ν : ℂ) : Prop :=
  ∀ n : ℕ, ν ≠ -((n + 1 : ℕ) : ℂ)

lemma isNonNegIntOrder_def (ν : ℂ) :
    IsNonNegIntOrder ν ↔ ∀ n : ℕ, ν ≠ -((n + 1 : ℕ) : ℂ) := Iff.rfl

@[simp, grind =]
lemma isNonNegIntOrder_iff (ν : ℂ) :
    IsNonNegIntOrder ν ↔ ∀ n : ℕ, ν ≠ -((n + 1 : ℕ) : ℂ) := Iff.rfl

/-- If $\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$, then $\Gamma(\nu + 1) \ne 0$. -/
theorem IsNonNegIntOrder.Gamma_add_one_ne_zero {ν : ℂ} (hν : IsNonNegIntOrder ν) :
    Gamma (ν + 1) ≠ 0 :=
  Gamma_ne_zero fun m hm ↦ hν m (by push_cast; linear_combination hm)

/-- Every natural number order satisfies `IsNonNegIntOrder`. -/
theorem isNonNegIntOrder_natCast (m : ℕ) : IsNonNegIntOrder (m : ℂ) := fun n hn ↦ by
  have hre := congrArg Complex.re hn
  simp only [natCast_re, neg_re, Nat.cast_add, Nat.cast_one, add_re, one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]

/-- Every complex order with $\mathrm{Re}(\nu) > -1$ satisfies `IsNonNegIntOrder`. -/
theorem isNonNegIntOrder_of_re_gt_neg_one {ν : ℂ} (hν : -1 < ν.re) : IsNonNegIntOrder ν :=
  fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [neg_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Positive nontriviality witness: $0 \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$. -/
theorem isNonNegIntOrder_zero : IsNonNegIntOrder 0 := by simpa using isNonNegIntOrder_natCast 0

/-- Negative nontriviality witness: $-1 \notin \mathbb{C} \setminus \mathbb{Z}_{< 0}$. -/
theorem not_isNonNegIntOrder_neg_one : ¬ IsNonNegIntOrder (-1) := fun h ↦ by simpa using h 0

/-- Shifting a non-natural order $\nu \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$ downward by any
$n \in \mathbb{N}$ stays in $\mathbb{C} \setminus \mathbb{Z}_{< 0}$. -/
theorem IsNonNegIntOrder.sub_nat {ν : ℂ} (hν : IsNonNegIntOrder ν)
    (hnat : ∀ m : ℕ, ν ≠ (m : ℂ)) (n : ℕ) : IsNonNegIntOrder (ν - (n : ℂ)) := fun k hk ↦ by
  rcases lt_or_ge k n with hkn | hnk
  · refine hnat (n - 1 - k) ?_
    rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast at hk; linear_combination hk
  · refine hν (k - n) ?_
    rw [Nat.cast_add, Nat.cast_sub hnk]; push_cast at hk; linear_combination hk

private lemma ringChoose_succ_complex (ν : ℂ) (n : ℕ) :
    Ring.choose ν (n + 1) = Ring.choose ν n * ((ν - (n : ℂ)) / ((n : ℂ) + 1)) := by
  have hstep := Ring.choose_smul_choose ν (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_div_assoc', eq_div_iff hn1, mul_comm]; exact hstep

/-- Generalized binomial coefficient identity
$\binom{\nu}{n} = \frac{\Gamma(\nu + 1)}{n!\,\Gamma(\nu - n + 1)}$ whenever
$\nu - n \in \mathbb{C} \setminus \mathbb{Z}_{< 0}$. -/
theorem IsNonNegIntOrder.gamma_add_one_div_factorial_mul_gamma_sub
    {ν : ℂ} {n : ℕ} (hνn : IsNonNegIntOrder (ν - (n : ℂ))) :
    Ring.choose ν n = Gamma (ν + 1) / ((n.factorial : ℂ) * Gamma (ν - (n : ℂ) + 1)) := by
  induction n with
  | zero => simp [(by simpa using hνn : IsNonNegIntOrder ν).Gamma_add_one_ne_zero]
  | succ k ih =>
    have hk : IsNonNegIntOrder (ν - (k : ℂ)) := fun m hm ↦
      hνn (m + 1) (by push_cast at hm ⊢; linear_combination hm)
    have hne : ν - (k : ℂ) ≠ 0 := fun hz ↦ hνn 0 (by push_cast; linear_combination hz)
    have hΓstep : Gamma (ν - (k : ℂ) + 1) = (ν - (k : ℂ)) * Gamma (ν - ((k + 1 : ℕ) : ℂ) + 1) := by
      rw [show ν - ((k + 1 : ℕ) : ℂ) + 1 = ν - (k : ℂ) by push_cast; ring, Gamma_add_one _ hne]
    rw [ringChoose_succ_complex, ih hk, hΓstep, Nat.factorial_succ]
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast
    field_simp [hne, hνn.Gamma_add_one_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), hk1]

end NonNegIntOrder

/-! ### Ray-aligned complex power -/

section RayAlignedCpow

/-- Branch of $(z - c)^b$ cut along the opposite ray $\{c - t(x - c) : t \ge 0\}$ away from $x$,
anchored at $(x - c)^b$ when $z = x$. -/
noncomputable def rayAlignedCpow (c x b z : ℂ) : ℂ :=
  (x - c) ^ b * ((z - c) / (x - c)) ^ b

lemma rayAlignedCpow_def (c x b z : ℂ) :
    rayAlignedCpow c x b z = (x - c) ^ b * ((z - c) / (x - c)) ^ b := rfl

@[simp, grind =]
lemma rayAlignedCpow_zero_exp (c x z : ℂ) : rayAlignedCpow c x 0 z = 1 := by simp [rayAlignedCpow]

@[simp, grind =]
lemma rayAlignedCpow_self {c x : ℂ} (hxc : x ≠ c) (b : ℂ) :
    rayAlignedCpow c x b x = (x - c) ^ b := by
  simp [rayAlignedCpow, div_self (sub_ne_zero.mpr hxc)]

lemma rayAlignedCpow_add {c x z : ℂ} (hxc : x ≠ c) (hzc : z ≠ c) (b₁ b₂ : ℂ) :
    rayAlignedCpow c x (b₁ + b₂) z = rayAlignedCpow c x b₁ z * rayAlignedCpow c x b₂ z := by
  have h1 : x - c ≠ 0 := sub_ne_zero.mpr hxc
  simp only [rayAlignedCpow, cpow_add _ _ h1, cpow_add _ _ (div_ne_zero (sub_ne_zero.mpr hzc) h1)]
  ring

lemma rayAlignedCpow_of_segment {c x : ℂ} (hxc : x ≠ c) (b : ℂ) (t : ℝ) :
    rayAlignedCpow c x b (c + (t : ℂ) * (x - c)) = (x - c) ^ b * (t : ℂ) ^ b := by
  simp only [rayAlignedCpow, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxc)]

/-- The domain where $(z - c) / (x - c) \in \mathrm{slitPlane}$ is precisely the complement of the
opposite ray $\{c - t(x - c) : t \ge 0\}$. -/
theorem div_sub_mem_slitPlane_iff {c x z : ℂ} (hxc : x ≠ c) :
    (z - c) / (x - c) ∈ slitPlane ↔ z ∉ (fun t : ℝ ↦ c - (t : ℂ) * (x - c)) '' Ici 0 := by
  have h1 : x - c ≠ 0 := sub_ne_zero.mpr hxc
  rw [mem_slitPlane_iff]
  constructor
  · rintro h ⟨t, ht, rfl⟩
    rw [show (c - (t : ℂ) * (x - c) - c) / (x - c) = -(t : ℂ) by field_simp [h1]; ring] at h
    rcases h with hre | him
    · simp only [neg_re, ofReal_re] at hre; linarith [mem_Ici.mp ht]
    · simp at him
  · intro hz; by_contra hnot; push Not at hnot
    refine hz ⟨-((z - c) / (x - c)).re, by simp [hnot.1], ?_⟩
    have hq : (z - c) / (x - c) = (((z - c) / (x - c)).re : ℂ) :=
      Complex.ext rfl (by simp [hnot.2])
    calc c - (-(((z - c) / (x - c)).re) : ℝ) * (x - c)
        = c + ((z - c) / (x - c)) * (x - c) := by rw [ofReal_neg, ← hq]; ring
      _ = z := by rw [div_mul_cancel₀ _ h1]; ring

/-- Every point of the open ball $B(x, \|x - c\|)$ lies in the slit domain of `rayAlignedCpow`. -/
theorem ball_subset_rayAlignedSlitDomain {c x : ℂ} (hxc : x ≠ c) :
    ball x ‖x - c‖ ⊆ {z : ℂ | (z - c) / (x - c) ∈ slitPlane} := fun z hz ↦ by
  have h1 : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hlt : ‖(z - x) / (x - c)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1)]; simpa [mem_ball, dist_eq_norm] using hz
  rw [Set.mem_ofPred_eq, show (z - c) / (x - c) = 1 + (z - x) / (x - c) by field_simp [h1]; ring]
  exact mem_slitPlane_of_norm_lt_one hlt

/-- Complex derivative of `rayAlignedCpow c x b` on its slit domain. -/
theorem hasDerivAt_rayAlignedCpow {c x z : ℂ} (b : ℂ) (hxc : x ≠ c)
    (hz : (z - c) / (x - c) ∈ slitPlane) :
    HasDerivAt (rayAlignedCpow c x b) (b * rayAlignedCpow c x (b - 1) z) z := by
  have h1 : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hd_aff : HasDerivAt (fun w : ℂ ↦ (w - c) / (x - c)) (x - c)⁻¹ z := by
    simpa [one_div] using ((hasDerivAt_id z).sub_const c).div_const (x - c)
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (x - c) ^ b * ((w - c) / (x - c)) ^ b)
      ((x - c) ^ b * (b * ((z - c) / (x - c)) ^ (b - 1) * (x - c)⁻¹)) z :=
    (hd_aff.cpow_const (c := b) hz).const_mul ((x - c) ^ b)
  refine hd_pow.congr_deriv ?_
  rw [rayAlignedCpow, cpow_sub _ _ h1, cpow_one]; field_simp [h1]

/-- Holomorphy of `rayAlignedCpow c x b` on $\mathbb{C} \setminus \{c - t(x - c) : t \ge 0\}$. -/
theorem differentiableOn_rayAlignedCpow (c x b : ℂ) :
    DifferentiableOn ℂ (rayAlignedCpow c x b) {z : ℂ | (z - c) / (x - c) ∈ slitPlane} := by
  by_cases hxc : x = c
  · subst hxc; intro z hz
    simp only [Set.mem_ofPred_eq, sub_self, div_zero] at hz
    exact absurd hz zero_notMem_slitPlane
  · exact fun z hz ↦ (hasDerivAt_rayAlignedCpow b hxc hz).differentiableAt.differentiableWithinAt

/-- When $c = 0$ and $x$ is a positive real number, `rayAlignedCpow 0 x b z` agrees with `z ^ b`
everywhere on $\mathbb{C}$. -/
theorem rayAlignedCpow_zero_of_pos_real {t : ℝ} (ht : 0 < t) (b z : ℂ) :
    rayAlignedCpow 0 (t : ℂ) b z = z ^ b := by
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  rw [rayAlignedCpow_def, sub_zero, sub_zero]
  by_cases hz : z = 0
  · subst hz; by_cases hb : b = 0 <;> simp [hb]
  · rw [cpow_def_of_ne_zero ht_ne, cpow_def_of_ne_zero (div_ne_zero hz ht_ne),
      cpow_def_of_ne_zero hz, ← exp_add]
    congr 1
    have harg : (z / (t : ℂ)).arg = z.arg := by
      rw [div_eq_mul_inv, ← ofReal_inv, arg_mul_real (inv_pos.mpr ht)]
    rw [log, log, log, harg, arg_ofReal_of_nonneg ht.le, ofReal_zero, zero_mul, add_zero,
      norm_div, norm_ofReal_nonneg ht.le, Real.log_div (norm_ne_zero_iff.mpr hz) ht.ne', ofReal_sub]
    ring

/-- Along the segment $[0, x]$ ($x \ne 0$), `rayAlignedCpow 0 x b z` agrees with `z ^ b`. -/
theorem rayAlignedCpow_zero_eq_cpow_of_segment {x z : ℂ} (hx : x ≠ 0) (b : ℂ)
    (hz : z ∈ segment ℝ 0 x) :
    rayAlignedCpow 0 x b z = z ^ b := by
  rw [segment_eq_image'] at hz; rcases hz with ⟨t, ht, rfl⟩
  simp only [zero_add, sub_zero, real_smul]
  rw [rayAlignedCpow_def, sub_zero, sub_zero, mul_div_cancel_right₀ _ hx]
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · by_cases hb : b = 0 <;> simp [hb]
  · have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_pos.ne'
    rw [cpow_def_of_ne_zero hx, cpow_def_of_ne_zero ht_ne,
      cpow_def_of_ne_zero (mul_ne_zero ht_ne hx), ← exp_add]
    congr 1
    have harg : ((t : ℂ) * x).arg = x.arg := by rw [mul_comm, arg_mul_real ht_pos]
    rw [log, log, log, harg, arg_ofReal_of_nonneg ht_pos.le, ofReal_zero, zero_mul, add_zero,
      norm_mul, norm_ofReal_nonneg ht_pos.le, Real.log_mul ht_pos.ne' (norm_ne_zero_iff.mpr hx),
      ofReal_add]
    ring

/-- When $c = 0$ and $\overline{B}(x, r) \subseteq \mathrm{slitPlane}$ with $r < \|x\|$,
`rayAlignedCpow 0 x b z` agrees with `z ^ b` on $\overline{B}(x, r)$. -/
theorem rayAlignedCpow_zero_eq_cpow_of_closedBall_slitPlane {x z : ℂ} {r : ℝ} (b : ℂ)
    (hrx : r < ‖x‖) (hball : closedBall x r ⊆ slitPlane) (hz : z ∈ closedBall x r) :
    rayAlignedCpow 0 x b z = z ^ b := by
  have hx_ne : x ≠ 0 := slitPlane_ne_zero (hball (mem_closedBall_self (dist_nonneg.trans hz)))
  have hz_ne : z ≠ 0 := slitPlane_ne_zero (hball hz)
  have hlog : log z = log x + log (z / x) := by
    let γ : ℂ → ℂ := fun w ↦ x + w * (z - x)
    let Φ : ℝ → ℂ := fun s ↦ log (γ s) - log x - log (γ s / x)
    have hzx : ‖z - x‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hγ_ball : ∀ s ∈ uIcc (0 : ℝ) 1, γ s ∈ closedBall x r := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      rw [mem_closedBall, dist_eq_norm, show γ s - x = (s : ℂ) * (z - x) by dsimp [γ]; ring,
        norm_mul, norm_ofReal_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hzx
    have hγ_div : ∀ s ∈ uIcc (0 : ℝ) 1, γ s / x ∈ slitPlane := fun s hs ↦ by
      rw [show γ s / x = 1 + (γ s - x) / x by field_simp [hx_ne]; ring]
      refine mem_slitPlane_of_norm_lt_one ?_
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hx_ne)]
      exact (show ‖γ s - x‖ ≤ r by simpa [mem_closedBall, dist_eq_norm] using hγ_ball s hs).trans_lt
        hrx
    have hΦ_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ 0 s := fun s hs ↦ by
      have hγ_ne : γ s ≠ 0 := slitPlane_ne_zero (hball (hγ_ball s hs))
      have hdγ : HasDerivAt γ (z - x) (s : ℂ) := by
        simpa [γ, one_mul] using ((hasDerivAt_id (s : ℂ)).mul_const (z - x)).const_add x
      have hd1 : HasDerivAt (fun t : ℝ ↦ log (γ t)) ((z - x) / γ s) s :=
        (HasDerivAt.clog hdγ (hball (hγ_ball s hs))).comp_ofReal
      have hd2 : HasDerivAt (fun t : ℝ ↦ log (γ t / x)) (((z - x) / x) / (γ s / x)) s :=
        (HasDerivAt.clog (hdγ.div_const x) (hγ_div s hs)).comp_ofReal
      refine ((hd1.sub (hasDerivAt_const s (log x))).sub hd2).congr_deriv ?_
      field_simp [hγ_ne, hx_ne]; ring
    have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Φ, γ, ofReal_one, one_mul, add_sub_cancel,
      ofReal_zero, zero_mul, add_zero, div_self hx_ne, log_one, sub_self, sub_zero] at hzero
    linear_combination -hzero
  rw [rayAlignedCpow_def, sub_zero, sub_zero, cpow_def_of_ne_zero hx_ne,
    cpow_def_of_ne_zero (div_ne_zero hz_ne hx_ne), cpow_def_of_ne_zero hz_ne, ← exp_add, hlog]
  congr 1; ring

private lemma intervalIntegrable_cpow_one_sub_div {r L : ℝ} {b : ℂ}
    (hr : 0 < r) (hrL : r < L) (hb : -1 < b.re) :
    IntervalIntegrable (fun ρ : ℝ ↦ ((1 - ρ / L : ℝ) : ℂ) ^ b) volume r L := by
  have hL : 0 < L := hr.trans hrL
  have hnorm_int : IntervalIntegrable (fun ρ : ℝ ↦ (1 - ρ / L) ^ b.re) volume r L := by
    have h'' := ((intervalIntegral.intervalIntegrable_rpow' hb (a := 0) (b := 1 - r / L))
      |>.comp_sub_left 1).comp_mul_right (c := L⁻¹)
    rw [show (1 - 0) / L⁻¹ = L by field_simp [hL.ne']; ring,
      show (1 - (1 - r / L)) / L⁻¹ = r by field_simp [hL.ne']; ring] at h''
    exact h''.symm.congr fun ρ _ ↦ by rw [div_eq_mul_inv]
  have haeL : ∀ᵐ ρ : ℝ ∂volume, ρ ≠ L := by rw [ae_iff]; simp
  refine hnorm_int.mono_fun ?_ ?_
  · have hcont : ContinuousOn (fun ρ : ℝ ↦ ((1 - ρ / L : ℝ) : ℂ) ^ b) (Ioo r L) :=
      continuousOn_of_forall_continuousAt fun ρ hρ ↦
        ContinuousAt.comp (g := fun z : ℂ ↦ z ^ b)
          (continuousAt_cpow_const
            (ofReal_mem_slitPlane.mpr (sub_pos.mpr ((div_lt_one hL).mpr hρ.2))))
          (continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const L))).continuousAt
    rw [uIoc_of_le hrL.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae haeL] with ρ hρ hρ_ne
    rw [uIoc_of_le hrL.le] at hρ
    have hpos : 0 < 1 - ρ / L := sub_pos.mpr ((div_lt_one hL).mpr (lt_of_le_of_ne hρ.2 hρ_ne))
    rw [norm_cpow_eq_rpow_re_of_pos hpos, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]

/-- Radial integrability of `rayAlignedCpow c x b` along $[r, \|x - c\|]$ for
$\mathrm{Re}(b) > -1$. -/
theorem intervalIntegrable_rayAlignedCpow_radial {c x b : ℂ} {r : ℝ}
    (hb : -1 < b.re) (hr : 0 < r) (hrL : r < ‖x - c‖) :
    IntervalIntegrable
      (fun ρ : ℝ ↦ rayAlignedCpow c x b (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))
      volume r ‖x - c‖ := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  refine ((intervalIntegrable_cpow_one_sub_div hr hrL hb).const_mul ((x - c) ^ b)).congr
    fun ρ _ ↦ ?_
  rw [rayAlignedCpow_def]; congr 2; push_cast
  field_simp [norm_pos_iff.mp hL, ofReal_ne_zero.mpr hL.ne']; ring

end RayAlignedCpow

/-! ### Finite Hankel-contour Cauchy fractional differintegral -/

section HankelDefAndAlgebra

private lemma sin_pi_mul_sub_nat (ν : ℂ) (n : ℕ) :
    sin ((π : ℂ) * (ν - (n : ℂ))) = (-1 : ℂ) ^ n * sin ((π : ℂ) * ν) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show (π : ℂ) * (ν - ((k + 1 : ℕ) : ℂ)) = (π : ℂ) * (ν - (k : ℂ)) - (π : ℂ) by
      push_cast; ring, sin_sub_pi, ih, pow_succ]; ring

/-- Finite Hankel-contour integral $\int_{\mathcal{H}} (y - x)^{-\nu - 1} f(y)\,\mathrm{d}y$
around $x$ with basepoint $c$ and loop radius $r \in (0, \|x - c\|)$, combining the two radial
cut legs along $[c, x - r u]$ (with $u = (x - c) / \|x - c\|$) and the counterclockwise circular
arc of radius $r$ around $x$. -/
noncomputable def hankelCauchyContourIntegral (ν c x : ℂ) (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  let L : ℝ := ‖x - c‖
  let u : ℂ := (L : ℂ)⁻¹ * (x - c)
  u ^ (-ν) *
    ((-2 * I * sin ((π : ℂ) * ν)) *
        (∫ ρ : ℝ in r..L, (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * u)) +
      I * (r : ℂ) ^ (-ν) *
        (∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (-I * (θ : ℂ) * ν) * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * u)))

lemma hankelCauchyContourIntegral_def (ν c x : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    hankelCauchyContourIntegral ν c x r f =
      (((‖x - c‖ : ℂ)⁻¹ * (x - c)) ^ (-ν)) *
        ((-2 * I * sin ((π : ℂ) * ν)) *
            (∫ ρ : ℝ in r..‖x - c‖,
              (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) +
          I * (r : ℂ) ^ (-ν) *
            (∫ θ : ℝ in (-Real.pi)..Real.pi,
              exp (-I * (θ : ℂ) * ν) *
                f (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))) := rfl

/-- Finite Hankel-contour Cauchy fractional differintegral
$D_{c+}^\nu f(x) = \frac{\Gamma(\nu + 1)}{2\pi i} \int_{\mathcal{H}} (y - x)^{-\nu - 1}
f(y)\,\mathrm{d}y$ with loop radius $r \in (0, \|x - c\|)$. -/
noncomputable def hankelCauchyDifferintegral (ν c x : ℂ) (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (Gamma (ν + 1) / (2 * (π : ℂ) * I)) * hankelCauchyContourIntegral ν c x r f

lemma hankelCauchyDifferintegral_def (ν c x : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    hankelCauchyDifferintegral ν c x r f =
      (Gamma (ν + 1) / (2 * (π : ℂ) * I)) * hankelCauchyContourIntegral ν c x r f := rfl

lemma hankelCauchyDifferintegral_eq (ν c x : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    hankelCauchyDifferintegral ν c x r f =
      (Gamma (ν + 1) / (2 * (π : ℂ) * I)) * (((‖x - c‖ : ℂ)⁻¹ * (x - c)) ^ (-ν)) *
        ((-2 * I * sin ((π : ℂ) * ν)) *
            (∫ ρ : ℝ in r..‖x - c‖,
              (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) +
          I * (r : ℂ) ^ (-ν) *
            (∫ θ : ℝ in (-Real.pi)..Real.pi,
              exp (-I * (θ : ℂ) * ν) *
                f (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))) := by
  rw [hankelCauchyDifferintegral_def, hankelCauchyContourIntegral_def, ← mul_assoc]

@[simp, grind =]
lemma hankelCauchyContourIntegral_zero (ν c x : ℂ) (r : ℝ) :
    hankelCauchyContourIntegral ν c x r 0 = 0 := by simp [hankelCauchyContourIntegral_def]

@[simp, grind =]
lemma hankelCauchyDifferintegral_zero (ν c x : ℂ) (r : ℝ) :
    hankelCauchyDifferintegral ν c x r 0 = 0 := by simp [hankelCauchyDifferintegral_def]

lemma hankelCauchyContourIntegral_const_mul (ν c x a : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    hankelCauchyContourIntegral ν c x r (fun z ↦ a * f z) =
      a * hankelCauchyContourIntegral ν c x r f := by
  rw [hankelCauchyContourIntegral_def, hankelCauchyContourIntegral_def]
  have h1 : (∫ ρ : ℝ in r..‖x - c‖,
        (ρ : ℂ) ^ (-ν - 1) * (a * f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))) =
      a * ∫ ρ : ℝ in r..‖x - c‖,
        (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2 : (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) *
          (a * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))))) =
      a * ∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) *
          f (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Scalar linearity of `hankelCauchyDifferintegral`. -/
lemma hankelCauchyDifferintegral_smul (ν c x a : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    hankelCauchyDifferintegral ν c x r (a • f) = a • hankelCauchyDifferintegral ν c x r f := by
  change hankelCauchyDifferintegral ν c x r (fun z ↦ a * f z) =
    a * hankelCauchyDifferintegral ν c x r f
  rw [hankelCauchyDifferintegral_def, hankelCauchyDifferintegral_def,
    hankelCauchyContourIntegral_const_mul]; ring

/-- Additivity of `hankelCauchyDifferintegral` for functions continuous on $\overline{B}(x, r)$
and radially integrable on $[r, \|x - c\|]$. -/
theorem hankelCauchyDifferintegral_add {ν c x : ℂ} {r : ℝ} {f g : ℂ → ℂ}
    (hr : 0 < r) (hrL : r < ‖x - c‖)
    (hf_ball : ContinuousOn f (closedBall x r)) (hg_ball : ContinuousOn g (closedBall x r))
    (hf_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r ‖x - c‖)
    (hg_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ g (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r ‖x - c‖) :
    hankelCauchyDifferintegral ν c x r (f + g) =
      hankelCauchyDifferintegral ν c x r f + hankelCauchyDifferintegral ν c x r g := by
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans hrL))
  set u : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
  have hrad_f := intervalIntegrable_cpow_mul hr hrL.le (-ν - 1) hf_rad
  have hrad_g := intervalIntegrable_cpow_mul hr hrL.le (-ν - 1) hg_rad
  have harc_int : ∀ h : ℂ → ℂ, ContinuousOn h (closedBall x r) →
      IntervalIntegrable (fun θ : ℝ ↦
        exp (-I * (θ : ℂ) * ν) * h (x + (r : ℂ) * exp (I * (θ : ℂ)) * u))
        volume (-Real.pi) Real.pi := fun h hh ↦
    ContinuousOn.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]) <|
      ((by fun_prop : Continuous fun θ : ℝ ↦ exp (-I * (θ : ℂ) * ν)).continuousOn).mul <|
        hh.comp ((by fun_prop : Continuous fun θ : ℝ ↦
          x + (r : ℂ) * exp (I * (θ : ℂ)) * u).continuousOn)
          fun θ _ ↦ mem_closedBall_arc hxc hr.le θ
  rw [hankelCauchyDifferintegral_def, hankelCauchyDifferintegral_def,
    hankelCauchyDifferintegral_def, hankelCauchyContourIntegral_def,
    hankelCauchyContourIntegral_def, hankelCauchyContourIntegral_def]
  have h1 : (∫ ρ : ℝ in r..‖x - c‖, (ρ : ℂ) ^ (-ν - 1) * (f + g) (x - (ρ : ℂ) * u)) =
      (∫ ρ : ℝ in r..‖x - c‖, (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * u)) +
      (∫ ρ : ℝ in r..‖x - c‖, (ρ : ℂ) ^ (-ν - 1) * g (x - (ρ : ℂ) * u)) := by
    rw [← intervalIntegral.integral_add hrad_f hrad_g]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [mul_add]
  have h2 : (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) * (f + g) (x + (r : ℂ) * exp (I * (θ : ℂ)) * u)) =
      (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * u)) +
      (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) * g (x + (r : ℂ) * exp (I * (θ : ℂ)) * u)) := by
    rw [← intervalIntegral.integral_add (harc_int f hf_ball) (harc_int g hg_ball)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [mul_add]
  dsimp only [u] at h1 h2; rw [h1, h2]; ring

/-- Congruence of `hankelCauchyDifferintegral` for functions agreeing on `[c, x]` and
$\overline{B}(x, r)$. -/
theorem hankelCauchyDifferintegral_congr_on_contour (ν : ℂ) {c x : ℂ} {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hr : 0 < r) (hrL : r < ‖x - c‖)
    (hseg : ∀ z ∈ segment ℝ c x, f₁ z = f₂ z) (hball : ∀ z ∈ closedBall x r, f₁ z = f₂ z) :
    hankelCauchyDifferintegral ν c x r f₁ = hankelCauchyDifferintegral ν c x r f₂ := by
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans hrL))
  rw [hankelCauchyDifferintegral_def, hankelCauchyDifferintegral_def,
    hankelCauchyContourIntegral_def, hankelCauchyContourIntegral_def]
  have h1 : (∫ ρ : ℝ in r..‖x - c‖,
        (ρ : ℂ) ^ (-ν - 1) * f₁ (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) =
      ∫ ρ : ℝ in r..‖x - c‖,
        (ρ : ℂ) ^ (-ν - 1) * f₂ (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) :=
    intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [uIcc_of_le hrL.le] at hρ
      rw [hseg _ (mem_segment_sub_mul_unitDir hxc (hr.le.trans hρ.1) hρ.2)]
  have h2 : (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) *
          f₁ (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) =
      ∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) *
          f₂ (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hball _ (mem_closedBall_arc hxc hr.le θ)]
  rw [h1, h2]

/-- Pole witness: at $\nu = -1 \notin \mathbb{C} \setminus \mathbb{Z}_{< 0}$,
`hankelCauchyDifferintegral (-1) c x r f = 0` identically because `Complex.Gamma 0 = 0`. -/
theorem hankelCauchyDifferintegral_neg_one_eq_zero (c x : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    hankelCauchyDifferintegral (-1) c x r f = 0 := by simp [hankelCauchyDifferintegral_def]

/-- Multiplying the integrand by $(z - x)^n$ shifts the Hankel contour order from $\nu$ to
$\nu - n$. -/
theorem hankelCauchyContourIntegral_mul_sub_pow (ν : ℂ) (n : ℕ) {c x : ℂ} {r : ℝ}
    (hxc : x ≠ c) (hr : 0 < r) (hrL : r ≤ ‖x - c‖) (f : ℂ → ℂ) :
    hankelCauchyContourIntegral ν c x r (fun z ↦ f z * (z - x) ^ n) =
      hankelCauchyContourIntegral (ν - (n : ℂ)) c x r f := by
  set u : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
  have hu_pow : u ^ (-ν) * u ^ n = u ^ (-(ν - (n : ℂ))) := by
    rw [← cpow_natCast u n, ← cpow_add _ _ (unitDir_ne_zero hxc)]; congr 1; ring
  have hr_pow : (r : ℂ) ^ (-ν) * (r : ℂ) ^ n = (r : ℂ) ^ (-(ν - (n : ℂ))) := by
    rw [← cpow_natCast (r : ℂ) n, ← cpow_add _ _ (ofReal_ne_zero.mpr hr.ne')]; congr 1; ring
  set Ir : ℂ := ∫ ρ : ℝ in r..‖x - c‖, (ρ : ℂ) ^ (-(ν - (n : ℂ)) - 1) * f (x - (ρ : ℂ) * u)
  set Ia : ℂ := ∫ θ : ℝ in (-Real.pi)..Real.pi,
    exp (-I * (θ : ℂ) * (ν - (n : ℂ))) * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * u)
  have h1 : (∫ ρ : ℝ in r..‖x - c‖,
        (ρ : ℂ) ^ (-ν - 1) * (f (x - (ρ : ℂ) * u) * ((x - (ρ : ℂ) * u) - x) ^ n)) =
      (-1 : ℂ) ^ n * u ^ n * Ir := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [uIcc_of_le hrL] at hρ
    have hρ_pow : (ρ : ℂ) ^ (-ν - 1) * (ρ : ℂ) ^ n = (ρ : ℂ) ^ (-(ν - (n : ℂ)) - 1) := by
      rw [← cpow_natCast (ρ : ℂ) n, ← cpow_add _ _ (ofReal_ne_zero.mpr (hr.trans_le hρ.1).ne')]
      congr 1; ring
    rw [show (x - (ρ : ℂ) * u) - x = (-1 : ℂ) * (ρ : ℂ) * u by ring, mul_pow, mul_pow]
    linear_combination (-1 : ℂ) ^ n * u ^ n * f (x - (ρ : ℂ) * u) * hρ_pow
  have h2 : (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) *
          (f (x + (r : ℂ) * exp (I * (θ : ℂ)) * u) *
            ((x + (r : ℂ) * exp (I * (θ : ℂ)) * u) - x) ^ n)) =
      (r : ℂ) ^ n * u ^ n * Ia := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp : exp (-I * (θ : ℂ) * ν) * exp ((n : ℂ) * (I * (θ : ℂ))) =
        exp (-I * (θ : ℂ) * (ν - (n : ℂ))) := by rw [← exp_add]; congr 1; ring
    rw [show (x + (r : ℂ) * exp (I * (θ : ℂ)) * u) - x = (r : ℂ) * exp (I * (θ : ℂ)) * u by ring,
      mul_pow, mul_pow, ← exp_nat_mul]
    linear_combination (r : ℂ) ^ n * u ^ n * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * u) * hexp
  rw [hankelCauchyContourIntegral_def, hankelCauchyContourIntegral_def, sin_pi_mul_sub_nat]
  change u ^ (-ν) * ((-2 * I * sin ((π : ℂ) * ν)) * _ + I * (r : ℂ) ^ (-ν) * _) =
    u ^ (-(ν - (n : ℂ))) * ((-2 * I * ((-1 : ℂ) ^ n * sin ((π : ℂ) * ν))) * Ir +
      I * (r : ℂ) ^ (-(ν - (n : ℂ))) * Ia)
  rw [h1, h2]
  linear_combination (-2 * I * ((-1 : ℂ) ^ n * sin ((π : ℂ) * ν)) * Ir +
    I * (r : ℂ) ^ (-ν) * (r : ℂ) ^ n * Ia) * hu_pow + I * u ^ (-(ν - (n : ℂ))) * Ia * hr_pow

/-- Dimensionless scaled form of `hankelCauchyContourIntegral` with ratio
$\lambda = r / \|x - c\| \in (0, 1)$, pulling out $(x - c)^{-\nu}$ explicitly. -/
theorem hankelCauchyContourIntegral_eq_scaled (ν : ℂ) {c x : ℂ} {r : ℝ}
    (hr : 0 < r) (hrL : r < ‖x - c‖) (f : ℂ → ℂ) :
    hankelCauchyContourIntegral ν c x r f =
      (x - c) ^ (-ν) *
        ((-2 * I * sin ((π : ℂ) * ν)) *
            (∫ t : ℝ in (r / ‖x - c‖)..1,
              (t : ℂ) ^ (-ν - 1) * f (c + ((1 - t : ℝ) : ℂ) * (x - c))) +
          I * ((r / ‖x - c‖ : ℝ) : ℂ) ^ (-ν) *
            (∫ θ : ℝ in (-Real.pi)..Real.pi,
              exp (-I * (θ : ℂ) * ν) *
                f (c + (1 + ((r / ‖x - c‖ : ℝ) : ℂ) * exp (I * (θ : ℂ))) * (x - c)))) := by
  set L : ℝ := ‖x - c‖
  have hL : 0 < L := hr.trans hrL
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  have hL_ne : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  set lam : ℝ := r / L
  have hlam : 0 < lam := div_pos hr hL
  rw [hankelCauchyContourIntegral_def, cpow_sub_eq_norm_cpow_mul_unitDir_cpow hxc (-ν)]
  have hrad : (∫ ρ : ℝ in r..L,
        (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((L : ℂ)⁻¹ * (x - c)))) =
      (L : ℂ) ^ (-ν) * ∫ t : ℝ in lam..1,
        (t : ℂ) ^ (-ν - 1) * f (c + ((1 - t : ℝ) : ℂ) * (x - c)) := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_right
      (fun ρ : ℝ ↦ (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((L : ℂ)⁻¹ * (x - c)))) L
      (a := lam) (b := 1)
    rw [div_mul_cancel₀ r hL.ne', one_mul, real_smul] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ((div_le_one hL).mpr hrL.le)] at ht
    have hpt : x - ((t * L : ℝ) : ℂ) * ((L : ℂ)⁻¹ * (x - c)) =
        c + ((1 - t : ℝ) : ℂ) * (x - c) := by push_cast; field_simp [hL_ne]; ring
    have hpow : ((t * L : ℝ) : ℂ) ^ (-ν - 1) = (t : ℂ) ^ (-ν - 1) * (L : ℂ) ^ (-ν - 1) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg (hlam.trans_le ht.1).le hL.le]
    have hLc : (L : ℂ) ^ (-ν - 1) * (L : ℂ) = (L : ℂ) ^ (-ν) := by
      rw [cpow_mul_self hL_ne]; congr 1; ring
    rw [hpt, hpow]
    linear_combination (t : ℂ) ^ (-ν - 1) * f (c + ((1 - t : ℝ) : ℂ) * (x - c)) * hLc
  have harc_eq : (∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * ((L : ℂ)⁻¹ * (x - c)))) =
      ∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) * f (c + (1 + (lam : ℂ) * exp (I * (θ : ℂ))) * (x - c)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      congr 2; dsimp [lam]; push_cast; field_simp [hL_ne]; ring
  have hr_pow : (r : ℂ) ^ (-ν) = (L : ℂ) ^ (-ν) * (lam : ℂ) ^ (-ν) := by
    rw [show (r : ℂ) = ((L * lam : ℝ) : ℂ) by dsimp [lam]; rw [mul_div_cancel₀ r hL.ne'],
      ofReal_mul, mul_cpow_ofReal_nonneg hL.le hlam.le]
  rw [hrad, harc_eq, hr_pow]; ring

end HankelDefAndAlgebra

/-! ### Radius invariance, integer-order reduction, and RL integral equivalence -/

section RadiusInvarianceIntegerAndRL

/-- Contour radius invariance of `hankelCauchyContourIntegral`: independent of
$r \in (0, \|x - c\|)$ for functions holomorphic on $\overline{B}(x, r_2)$ and radially integrable
on $[r_2, \|x - c\|]$. -/
theorem hankelCauchyContourIntegral_radius_invariance
    {ν c x : ℂ} {r₁ r₂ : ℝ} {f : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂L : r₂ < ‖x - c‖)
    (hf_ball : DifferentiableOn ℂ f (closedBall x r₂))
    (hf_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r₂ ‖x - c‖) :
    hankelCauchyContourIntegral ν c x r₁ f = hankelCauchyContourIntegral ν c x r₂ f := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hr₂.trans hr₂L))
  set u : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
  have hu_norm : ‖u‖ = 1 := norm_unitDir hxc
  let G : ℂ → ℂ := fun w ↦ exp (-ν * w) * f (x + exp w * u)
  let z₁ : ℂ := ⟨Real.log r₁, -Real.pi⟩
  let z₂ : ℂ := ⟨Real.log r₂, Real.pi⟩
  have hlog_le : Real.log r₁ ≤ Real.log r₂ := Real.log_le_log hr₁ hr₁₂
  have hmap : ∀ w ∈ (uIcc z₁.re z₂.re) ×ℂ (uIcc z₁.im z₂.im), x + exp w * u ∈ closedBall x r₂ :=
    fun w hw ↦ by
      have hre : w.re ∈ Icc (Real.log r₁) (Real.log r₂) := by
        simpa [z₁, z₂, uIcc_of_le hlog_le] using hw.1
      rw [mem_closedBall, dist_eq_norm, show x + exp w * u - x = exp w * u by ring,
        norm_mul, hu_norm, mul_one, norm_exp]
      exact (Real.exp_le_exp.mpr hre.2).trans_eq (Real.exp_log hr₂)
  have hG_diff : DifferentiableOn ℂ G ((uIcc z₁.re z₂.re) ×ℂ (uIcc z₁.im z₂.im)) :=
    (by fun_prop : Differentiable ℂ fun w : ℂ ↦ exp (-ν * w)).differentiableOn.mul
      (hf_ball.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ x + exp w * u).differentiableOn
        hmap)
  have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn G z₁ z₂ hG_diff
  simp only [z₁, z₂, smul_eq_mul] at hcauchy
  have hsub_horiz :
      (∫ s : ℝ in Real.log r₁..Real.log r₂, G ((s : ℂ) + (-Real.pi : ℝ) * I)) -
      (∫ s : ℝ in Real.log r₁..Real.log r₂, G ((s : ℂ) + (Real.pi : ℝ) * I)) =
        (2 * I * sin ((π : ℂ) * ν)) *
          ∫ ρ : ℝ in r₁..r₂, (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * u) := by
    have hbot : ∀ s : ℝ, G ((s : ℂ) + (-Real.pi : ℝ) * I) =
        exp (I * ((π : ℂ) * ν)) * (exp (-ν * (s : ℂ)) * f (x - exp (s : ℂ) * u)) := fun s ↦ by
      dsimp [G]
      rw [ofReal_neg, show -ν * ((s : ℂ) + -(π : ℂ) * I) = I * ((π : ℂ) * ν) + -ν * (s : ℂ) by ring,
        exp_add, exp_add, show -(π : ℂ) * I = -((π : ℂ) * I) by ring, exp_neg, exp_pi_mul_I]
      ring_nf
    have htop : ∀ s : ℝ, G ((s : ℂ) + (Real.pi : ℝ) * I) =
        exp (-I * ((π : ℂ) * ν)) * (exp (-ν * (s : ℂ)) * f (x - exp (s : ℂ) * u)) := fun s ↦ by
      dsimp [G]
      rw [show -ν * ((s : ℂ) + (π : ℂ) * I) = -I * ((π : ℂ) * ν) + -ν * (s : ℂ) by ring,
        exp_add, exp_add, exp_pi_mul_I]
      ring_nf
    simp_rw [hbot, htop, intervalIntegral.integral_const_mul]
    rw [← sub_mul, exp_sub_exp_neg_eq_two_mul_I_mul_sin]
    congr 1
    have hch := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := Real.log r₁) (b := Real.log r₂) (f := Real.exp) (f' := Real.exp)
      (g := fun ρ : ℝ ↦ (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * u))
      Real.continuous_exp.continuousOn (fun s _ ↦ Real.hasDerivAt_exp s)
      (fun s _ ↦ (Real.exp_pos s).le)
    rw [Real.exp_log hr₁, Real.exp_log hr₂] at hch
    rw [← hch]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [Function.comp_apply, real_smul, ofReal_exp]
    rw [cpow_def_of_ne_zero (exp_ne_zero _), ← ofReal_exp, ← ofReal_log (Real.exp_pos s).le,
      Real.log_exp, ofReal_exp]
    have he : exp (s : ℂ) * exp ((s : ℂ) * (-ν - 1)) = exp (-ν * (s : ℂ)) := by
      rw [← exp_add]; congr 1; ring
    linear_combination -f (x - exp (s : ℂ) * u) * he
  have hvert : ∀ r : ℝ, 0 < r →
      (∫ θ : ℝ in (-Real.pi)..Real.pi, G ((Real.log r : ℂ) + (θ : ℂ) * I)) =
        (r : ℂ) ^ (-ν) * ∫ θ : ℝ in (-Real.pi)..Real.pi,
          exp (-I * (θ : ℂ) * ν) * f (x + (r : ℂ) * exp (I * (θ : ℂ)) * u) := fun r hr ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [G]
    rw [mul_add, exp_add, exp_add, ← ofReal_exp, Real.exp_log hr,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le]
    have h1 : exp (-ν * (Real.log r : ℂ)) = exp ((Real.log r : ℂ) * -ν) := by congr 1; ring
    have h2 : exp (-ν * ((θ : ℂ) * I)) = exp (-I * (θ : ℂ) * ν) := by congr 1; ring
    have h3 : (θ : ℂ) * I = I * (θ : ℂ) := mul_comm _ _
    rw [h1, h2, h3]; ring
  rw [hsub_horiz, hvert r₂ hr₂, hvert r₁ hr₁] at hcauchy
  have hint_12 : IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * u))
      volume r₁ r₂ :=
    ContinuousOn.intervalIntegrable_of_Icc hr₁₂ <|
      (continuousOn_ofReal_cpow hr₁ (-ν - 1)).mul <|
        hf_ball.continuousOn.comp
          ((by fun_prop : Continuous fun ρ : ℝ ↦ x - (ρ : ℂ) * u).continuousOn) fun ρ hρ ↦ by
            rw [mem_closedBall, dist_eq_norm, show x - (ρ : ℂ) * u - x = -((ρ : ℂ) * u) by ring,
              norm_neg, norm_mul, norm_ofReal_nonneg (hr₁.le.trans hρ.1), hu_norm, mul_one]
            exact hρ.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_12
    (intervalIntegrable_cpow_mul hr₂ hr₂L.le (-ν - 1) hf_rad)
  rw [hankelCauchyContourIntegral_def, hankelCauchyContourIntegral_def]
  congr 1; dsimp only [u] at hsplit hcauchy; rw [← hsplit]; linear_combination -hcauchy

/-- Contour radius invariance of `hankelCauchyDifferintegral`. -/
theorem hankelCauchyDifferintegral_radius_invariance
    {ν c x : ℂ} {r₁ r₂ : ℝ} {f : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂L : r₂ < ‖x - c‖)
    (hf_ball : DifferentiableOn ℂ f (closedBall x r₂))
    (hf_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r₂ ‖x - c‖) :
    hankelCauchyDifferintegral ν c x r₁ f = hankelCauchyDifferintegral ν c x r₂ f := by
  rw [hankelCauchyDifferintegral_def, hankelCauchyDifferintegral_def,
    hankelCauchyContourIntegral_radius_invariance hr₁ hr₁₂ hr₂L hf_ball hf_rad]

/-- At nonnegative integer orders $\nu = n \in \mathbb{N}$, `hankelCauchyDifferintegral` reduces
directly to Cauchy's circle integral formula
$\frac{n!}{2\pi i} \oint_{\|z - x\| = r} \frac{f(z)}{(z - x)^{n + 1}}\,\mathrm{d}z$. -/
theorem hankelCauchyDifferintegral_natCast_eq_cauchy_circleIntegral
    (n : ℕ) {c x : ℂ} {r : ℝ} (hxc : x ≠ c) (hr : 0 < r) (f : ℂ → ℂ) :
    hankelCauchyDifferintegral (n : ℂ) c x r f =
      ((n.factorial : ℂ) / (2 * (π : ℂ) * I)) *
        ∮ z in C(x, r), (1 / (z - x) ^ (n + 1)) • f z := by
  have hL : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  set u : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
  set α : ℝ := (x - c).arg
  have hu_eq : u = exp ((α : ℂ) * I) := by
    have harg : u.arg = α := by
      dsimp [u, α]; rw [mul_comm, ← ofReal_inv, arg_mul_real (inv_pos.mpr hL)]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I u]
    rw [norm_unitDir hxc, ofReal_one, one_mul, harg]
  rw [hankelCauchyDifferintegral_def, hankelCauchyContourIntegral_def, Gamma_nat_eq_factorial]
  congr 1
  rw [show sin ((π : ℂ) * (n : ℂ)) = 0 by rw [mul_comm]; exact sin_nat_mul_pi n,
    mul_zero, zero_mul, zero_add]
  let g : ℝ → ℂ := fun φ ↦
    I * (r : ℂ) ^ (-(n : ℂ)) * exp (-I * (φ : ℂ) * (n : ℂ)) * f (x + (r : ℂ) * exp ((φ : ℂ) * I))
  have hper : Function.Periodic g (2 * Real.pi) := fun φ ↦ by
    dsimp [g]
    have h1 : exp (((φ + 2 * Real.pi : ℝ) : ℂ) * I) = exp ((φ : ℂ) * I) := by
      push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    have h2 : exp (-I * ((φ + 2 * Real.pi : ℝ) : ℂ) * (n : ℂ)) =
        exp (-I * (φ : ℂ) * (n : ℂ)) := by
      push_cast
      rw [show -I * ((φ : ℂ) + 2 * (π : ℂ)) * (n : ℂ) =
          -I * (φ : ℂ) * (n : ℂ) + (-(n : ℤ) : ℤ) * (2 * (π : ℂ) * I) by push_cast; ring,
        exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, h2]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi + α) 0
  rw [zero_add, show (-Real.pi + α) + 2 * Real.pi = Real.pi + α by ring] at hshift
  have hcircle : (∮ z in C(x, r), (1 / (z - x) ^ (n + 1)) • f z) =
      ∫ φ : ℝ in (0 : ℝ)..2 * Real.pi, g φ := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp only [g, circleMap, deriv_circleMap, smul_eq_mul, add_sub_cancel_left]
    rw [zero_add, mul_pow, cpow_neg, cpow_natCast, one_div, mul_inv, pow_succ, pow_succ,
      show -I * (φ : ℂ) * (n : ℂ) = -((n : ℂ) * ((φ : ℂ) * I)) by ring, exp_neg, exp_nat_mul]
    field_simp [ofReal_ne_zero.mpr hr.ne', exp_ne_zero ((φ : ℂ) * I)]
  rw [hcircle, ← hshift, ← intervalIntegral.integral_comp_add_right g α,
    ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hu_pow : u ^ (-(n : ℂ)) = exp (-I * (α : ℂ) * (n : ℂ)) := by
    rw [cpow_neg, cpow_natCast, hu_eq, ← exp_nat_mul, ← exp_neg]; congr 1; ring
  have hpt : x + (r : ℂ) * exp (I * (θ : ℂ)) * u =
      x + (r : ℂ) * exp (((θ + α : ℝ) : ℂ) * I) := by
    rw [hu_eq, ofReal_add, add_mul, exp_add, mul_comm I (θ : ℂ)]; ring
  have hexp : exp (-I * (α : ℂ) * (n : ℂ)) * exp (-I * (θ : ℂ) * (n : ℂ)) =
      exp (-I * ((θ + α : ℝ) : ℂ) * (n : ℂ)) := by
    rw [← exp_add, ofReal_add]; congr 1; ring
  dsimp only [g, u] at hu_pow hpt ⊢
  rw [hu_pow, hpt]
  linear_combination I * (r : ℂ) ^ (-(n : ℂ)) * f (x + (r : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) * hexp

/-- At nonnegative integer orders $\nu = n \in \mathbb{N}$, `hankelCauchyDifferintegral` equals
the $n$-th complex derivative `iteratedDeriv n f x` for $f$ holomorphic on $\overline{B}(x, r)$. -/
theorem hankelCauchyDifferintegral_natCast_eq_iteratedDeriv
    (n : ℕ) {c x : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hxc : x ≠ c) (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall x r)) :
    hankelCauchyDifferintegral (n : ℂ) c x r f = iteratedDeriv n f x := by
  rw [hankelCauchyDifferintegral_natCast_eq_cauchy_circleIntegral n hxc hr,
    hf.circleIntegral_one_div_sub_center_pow_smul hr n, smul_eq_mul]
  field_simp [two_pi_I_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Equivalence with the directed-segment Riemann–Liouville fractional integral for
$\mathrm{Re}(\nu) < 0$ (radial parametrization): letting $r \downarrow 0^+$, the circular arc
vanishes and Euler's reflection formula yields $(\Gamma(-\nu))^{-1} u^{-\nu}
\int_0^{\|x - c\|} \rho^{-\nu - 1} f(x - \rho u)\,\mathrm{d}\rho$. -/
theorem hankelCauchyDifferintegral_eq_rl_integral_of_re_lt_zero
    {ν c x : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν) (hν_re : ν.re < 0)
    (hr : 0 < r) (hrL : r < ‖x - c‖)
    (hf_ball : DifferentiableOn ℂ f (closedBall x r))
    (hf_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r ‖x - c‖) :
    hankelCauchyDifferintegral ν c x r f =
      (Gamma (-ν))⁻¹ * (((‖x - c‖ : ℂ)⁻¹ * (x - c)) ^ (-ν)) *
        ∫ ρ : ℝ in (0 : ℝ)..‖x - c‖,
          (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c))) := by
  have hL : 0 < ‖x - c‖ := hr.trans hrL
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  set u : ℂ := (‖x - c‖ : ℂ)⁻¹ * (x - c)
  have hsin_ne : sin ((π : ℂ) * ν) ≠ 0 := by
    intro h0; rw [sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hνk : ν = (k : ℂ) := mul_right_cancel₀ hπ (by rw [mul_comm, hk])
    have hk_lt : k < 0 := by
      have hre := congrArg Complex.re hνk
      simp only [intCast_re] at hre; exact_mod_cast (hre ▸ hν_re : (k : ℝ) < 0)
    refine hν ((-k - 1).toNat) ?_; rw [hνk]
    exact_mod_cast (by omega : (k : ℤ) = -(((-k - 1).toNat + 1 : ℕ) : ℤ))
  have hrefl : (Gamma (ν + 1) / (2 * (π : ℂ) * I)) * (-2 * I * sin ((π : ℂ) * ν)) =
      (Gamma (-ν))⁻¹ := by
    have h1 := Gamma_mul_Gamma_one_sub (-ν)
    rw [sub_neg_eq_add, add_comm 1 ν, mul_neg, sin_neg] at h1
    have hΓ : Gamma (-ν) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [hν_re])
    have hΓ1 : Gamma (ν + 1) = -(π : ℂ) / (Gamma (-ν) * sin ((π : ℂ) * ν)) := by
      apply mul_left_cancel₀ hΓ; rw [h1]; field_simp [hΓ, hsin_ne]
    rw [hΓ1]; field_simp [two_pi_I_ne_zero, hΓ, hsin_ne, I_ne_zero]
  let g : ℝ → ℂ := fun ρ ↦ (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * u)
  have hg_int_0r : IntervalIntegrable g volume 0 r := by
    have hf_cont : ContinuousOn (fun ρ : ℝ ↦ f (x - (ρ : ℂ) * u)) (Icc 0 r) :=
      hf_ball.continuousOn.comp
        ((by fun_prop : Continuous fun ρ : ℝ ↦ x - (ρ : ℂ) * u).continuousOn) fun ρ hρ ↦ by
        rw [mem_closedBall, dist_eq_norm, show x - (ρ : ℂ) * u - x = -((ρ : ℂ) * u) by ring,
          norm_neg, norm_mul, norm_ofReal_nonneg hρ.1, norm_unitDir hxc, mul_one]; exact hρ.2
    have hpow : IntervalIntegrable (fun ρ : ℝ ↦ (ρ : ℂ) ^ (-ν - 1)) volume 0 r := by
      have hre : -1 < (-ν - 1).re := by simp; linarith
      refine (intervalIntegral.intervalIntegrable_rpow' hre (a := 0) (b := r)).mono_fun ?_ ?_
      · have hcont : ContinuousOn (fun ρ : ℝ ↦ (ρ : ℂ) ^ (-ν - 1)) (Ioo 0 r) :=
          continuousOn_of_forall_continuousAt fun _ hρ ↦
            ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-ν - 1))
              (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hρ.1))
              continuous_ofReal.continuousAt
        rw [uIoc_of_le hr.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ρ hρ
        rw [uIoc_of_le hr.le] at hρ
        rw [norm_cpow_eq_rpow_re_of_pos hρ.1, Real.norm_of_nonneg (Real.rpow_nonneg hρ.1.le _)]
    exact (hpow.continuousOn_mul (by rwa [uIcc_of_le hr.le])).congr fun ρ _ ↦ mul_comm _ _
  have hg_int_0L : IntervalIntegrable g volume 0 ‖x - c‖ :=
    hg_int_0r.trans (intervalIntegrable_cpow_mul hr hrL.le (-ν - 1) hf_rad)
  have hrad_tendsto : Tendsto (fun ε : ℝ ↦ ∫ ρ : ℝ in ε..‖x - c‖, g ρ) (𝓝[>] 0)
      (𝓝 (∫ ρ : ℝ in (0 : ℝ)..‖x - c‖, g ρ)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hg_int_0L
      (left_mem_uIcc (a := (0 : ℝ)) (b := ‖x - c‖))
    have hcont0 : ContinuousWithinAt (fun ε : ℝ ↦ ∫ ρ : ℝ in (0 : ℝ)..ε, g ρ)
        (Icc 0 ‖x - c‖) 0 := by
      rw [← uIcc_of_le hL.le]
      exact hcont 0 (left_mem_uIcc (a := (0 : ℝ)) (b := ‖x - c‖))
    have hsub : Tendsto (fun ε : ℝ ↦ (∫ ρ : ℝ in (0 : ℝ)..‖x - c‖, g ρ) -
        (∫ ρ : ℝ in (0 : ℝ)..ε, g ρ)) (𝓝[>] 0) (𝓝 ((∫ ρ : ℝ in (0 : ℝ)..‖x - c‖, g ρ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      rw [← intervalIntegral.integral_same (f := g) (a := (0 : ℝ))]
      exact hcont0.tendsto.mono_left (nhdsWithin_le_iff.mpr <| mem_nhdsWithin.mpr
        ⟨Iio ‖x - c‖, isOpen_Iio, hL, fun ε ⟨h1, h2⟩ ↦ ⟨h2.le, h1.le⟩⟩)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
    have hint1 := hg_int_0L.mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hL.le]; exact ⟨hε.1.le, hε.2.le⟩))
    have hint2 := hg_int_0L.mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le hL.le]; exact ⟨hε.1.le, hε.2.le⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hf_ball.continuousOn
  obtain ⟨M_exp, hM_exp⟩ :=
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      ((by fun_prop : Continuous fun θ : ℝ ↦ exp (-I * (θ : ℂ) * ν)).continuousOn)
  have harc_tendsto : Tendsto (fun ε : ℝ ↦
      I * (ε : ℂ) ^ (-ν) * ∫ θ : ℝ in (-Real.pi)..Real.pi,
        exp (-I * (θ : ℂ) * ν) * f (x + (ε : ℂ) * exp (I * (θ : ℂ)) * u))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow0 :
        Tendsto (fun ε : ℝ ↦ ε ^ (-ν.re) * (M_exp * M * (2 * Real.pi))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ε ^ (-ν.re)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : -ν.re ≠ 0)] using
          (Real.continuousAt_rpow_const 0 (-ν.re) (Or.inr (by linarith))).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using h1.mul_const (M_exp * M * (2 * Real.pi))
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_I, one_mul,
      norm_cpow_eq_rpow_re_of_pos hε.1, neg_re]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.1.le _)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_exp * M)
      (a := -Real.pi) (b := Real.pi)
      (f := fun θ : ℝ ↦ exp (-I * (θ : ℂ) * ν) * f (x + (ε : ℂ) * exp (I * (θ : ℂ)) * u))
      fun θ hθ ↦ by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ; rw [norm_mul]
        exact mul_le_mul (hM_exp θ ⟨hθ.1.le, hθ.2⟩)
          (hM _ ((closedBall_subset_closedBall hε.2.le) (mem_closedBall_arc hxc hε.1.le θ)))
          (norm_nonneg _) ((norm_nonneg _).trans (hM_exp θ ⟨hθ.1.le, hθ.2⟩))
    simpa [abs_of_pos Real.two_pi_pos, show Real.pi - -Real.pi = 2 * Real.pi by ring] using hbound
  have hconst : Tendsto (fun ε : ℝ ↦ hankelCauchyDifferintegral ν c x ε f) (𝓝[>] 0)
      (𝓝 (hankelCauchyDifferintegral ν c x r f)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
      exact (hankelCauchyDifferintegral_radius_invariance hε.1 hε.2.le hrL hf_ball hf_rad).symm
  have hlim : Tendsto (fun ε : ℝ ↦ hankelCauchyDifferintegral ν c x ε f) (𝓝[>] 0)
      (𝓝 ((Gamma (-ν))⁻¹ * u ^ (-ν) * ∫ ρ : ℝ in (0 : ℝ)..‖x - c‖, g ρ)) := by
    have hcomb := ((hrad_tendsto.const_mul (-2 * I * sin ((π : ℂ) * ν))).add harc_tendsto).const_mul
      ((Gamma (ν + 1) / (2 * (π : ℂ) * I)) * u ^ (-ν))
    rw [add_zero, show ((Gamma (ν + 1) / (2 * (π : ℂ) * I)) * u ^ (-ν)) *
        ((-2 * I * sin ((π : ℂ) * ν)) * ∫ ρ : ℝ in (0 : ℝ)..‖x - c‖, g ρ) =
      (Gamma (-ν))⁻¹ * u ^ (-ν) * ∫ ρ : ℝ in (0 : ℝ)..‖x - c‖, g ρ by rw [← hrefl]; ring] at hcomb
    exact hcomb.congr fun ε ↦ (hankelCauchyDifferintegral_eq ν c x ε f).symm
  exact tendsto_nhds_unique hconst hlim

/-- Equivalence with the directed-segment Riemann–Liouville fractional integral on $[0, 1]$ for
$\mathrm{Re}(\nu) < 0$:
$D_{c+}^\nu f(x) = \frac{(x - c)^{-\nu}}{\Gamma(-\nu)} \int_0^1 (1 - t)^{-\nu - 1}
f(c + t(x - c))\,\mathrm{d}t$. -/
theorem hankelCauchyDifferintegral_eq_rl_segment_integral_of_re_lt_zero
    {ν c x : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hν : IsNonNegIntOrder ν) (hν_re : ν.re < 0)
    (hr : 0 < r) (hrL : r < ‖x - c‖)
    (hf_ball : DifferentiableOn ℂ f (closedBall x r))
    (hf_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ f (x - (ρ : ℂ) * ((‖x - c‖ : ℂ)⁻¹ * (x - c)))) volume r ‖x - c‖) :
    hankelCauchyDifferintegral ν c x r f =
      (Gamma (-ν))⁻¹ * (x - c) ^ (-ν) *
        ∫ t : ℝ in (0 : ℝ)..1,
          ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c)) := by
  set L : ℝ := ‖x - c‖
  have hL : 0 < L := hr.trans hrL
  have hxc : x ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hL)
  have hL_ne : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  rw [hankelCauchyDifferintegral_eq_rl_integral_of_re_lt_zero hν hν_re hr hrL hf_ball hf_rad,
    cpow_sub_eq_norm_cpow_mul_unitDir_cpow hxc (-ν)]
  have hch : (∫ ρ : ℝ in (0 : ℝ)..L,
        (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((L : ℂ)⁻¹ * (x - c)))) =
      (L : ℂ) ^ (-ν) * ∫ t : ℝ in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c)) := by
    have hcomp := intervalIntegral.smul_integral_comp_mul_right
      (fun ρ : ℝ ↦ (ρ : ℂ) ^ (-ν - 1) * f (x - (ρ : ℂ) * ((L : ℂ)⁻¹ * (x - c)))) L
      (a := (0 : ℝ)) (b := 1)
    rw [zero_mul, one_mul, real_smul] at hcomp
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ (L : ℂ) * (((s * L : ℝ) : ℂ) ^ (-ν - 1) *
        f (x - ((s * L : ℝ) : ℂ) * ((L : ℂ)⁻¹ * (x - c))))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [sub_self, sub_zero] at hsub
    rw [← hcomp, ← intervalIntegral.integral_const_mul, ← hsub,
      ← intervalIntegral.integral_const_mul]
    have hae1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae1] with t ht_ne ht
    rw [uIoc_of_le zero_le_one] at ht
    have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht_ne)
    have hpt : x - (((1 - t) * L : ℝ) : ℂ) * ((L : ℂ)⁻¹ * (x - c)) = c + (t : ℂ) * (x - c) := by
      push_cast; field_simp [hL_ne]; ring
    have hpow : (((1 - t) * L : ℝ) : ℂ) ^ (-ν - 1) =
        ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * (L : ℂ) ^ (-ν - 1) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg h1t.le hL.le]
    have hLc : (L : ℂ) ^ (-ν - 1) * (L : ℂ) = (L : ℂ) ^ (-ν) := by
      rw [cpow_mul_self hL_ne]; congr 1; ring
    rw [hpt, hpow]
    linear_combination ((1 - t : ℝ) : ℂ) ^ (-ν - 1) * f (c + (t : ℂ) * (x - c)) * hLc
  rw [hch]; ring

end RadiusInvarianceIntegerAndRL

end Complex
