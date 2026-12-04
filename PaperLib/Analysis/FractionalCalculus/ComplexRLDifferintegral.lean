module

public import PaperLib.Analysis.FractionalCalculus.ComplexRLIntegral

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Complex-Order Riemann–Liouville and Caputo Fractional Differintegrals

Develops unified complex-order Riemann–Liouville and Caputo fractional differintegrals on both real
intervals $[c, x] \subset \mathbb{R}$ and directed complex segments $[c, x] \subset \mathbb{C}$
(with branch $\arg(x - c) \in [0, 2\pi)$), together with analytic continuation in the complex order
across $\mathrm{Re}(\nu) = 0$:
1. Unified real-interval Riemann–Liouville differintegrals
   `MeasureTheory.complexRLDifferintegral`: piecewise reduction for $\mathrm{Re}(\nu) < 0$ and
   $\mathrm{Re}(\nu) \ge 0$, $\mathbb{C}$-linearity, congruence on $(c, T)$ and $[c, T]$, reduction
   to `iteratedDeriv n` at $\nu = n \in \mathbb{N}$, and the general power rule for $(y - c)^b$
   ($\mathrm{Re}(b) > -1$).
2. Unified real-interval Caputo derivatives `MeasureTheory.complexCaputoDeriv` and differintegrals
   `MeasureTheory.complexCaputoDifferintegral`, with full `_def`/`_of_re_lt_zero`/`_of_re_nonneg`
   APIs and vanishing on constants.
3. Unified complex-segment Riemann–Liouville differintegrals
   `Complex.complexSegmentRLDifferintegral`, unit-interval ray reduction, $\mathbb{C}$-linearity,
   congruence, ambient complex-derivative identification on holomorphic neighborhoods, real-endpoint
   agreement with `MeasureTheory.complexRLDifferintegral`, and complex-segment Caputo derivatives
   `Complex.complexSegmentCaputoDeriv` and differintegrals
   `Complex.complexSegmentCaputoDifferintegral`.
4. Integration-by-parts expansion and analytic continuation of $\nu \mapsto D_{c+}^\nu f(x)$ across
   $\mathrm{Re}(\nu) = 0$ on $\{\nu \in \mathbb{C} \mid \mathrm{Re}(\nu) < N\}$ for
   $f \in C^N([c, T])$, identity-theorem uniqueness, and separation / non-semigroup witnesses.

## Main declarations

- `MeasureTheory.complexRLDifferintegral`,
  `MeasureTheory.complexRLDifferintegral_linear_combination`,
  `MeasureTheory.complexRLDifferintegral_congr_Ioo`,
  `MeasureTheory.complexRLDifferintegral_natCast`,
  `MeasureTheory.complexRLDifferintegral_sub_cpow`: unified real-interval Riemann–Liouville
  differintegral.
- `MeasureTheory.complexCaputoDeriv`, `MeasureTheory.complexCaputoDifferintegral`: real-interval
  complex-order Caputo derivative and differintegral.
- `Complex.complexSegmentRLDifferintegral`,
  `Complex.complexSegmentRLDifferintegral_eq_cpowArgZeroTwoPi_mul_unit`,
  `Complex.complexSegmentRLDifferintegral_linear_combination`,
  `Complex.complexSegmentRLDifferintegral_congr`,
  `Complex.complexSegmentRLDifferintegral_eq_complexDeriv_of_differentiableOn`,
  `Complex.complexSegmentRLDifferintegral_ofReal_eq_complexRLDifferintegral`: unified
  complex-segment Riemann–Liouville differintegral.
- `Complex.complexSegmentCaputoDeriv`, `Complex.complexSegmentCaputoDifferintegral`: complex-segment
  Caputo derivative and differintegral.
- `MeasureTheory.complexRLIntegral_eq_sub_nat_add_sum`,
  `MeasureTheory.complexRLDifferintegral_eq_sub_nat_add_sum`,
  `MeasureTheory.analyticOnNhd_complexRLDifferintegral_order`,
  `MeasureTheory.eq_complexRLDifferintegral_of_analyticOnNhd_order`: analytic continuation in $\nu$.
- `MeasureTheory.exists_complexRLDifferintegral_ne_complexCaputoDeriv`,
  `MeasureTheory.complexRLDifferintegral_half_comp_half_ne_one`: separation and non-semigroup
  witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

/-! ### Unified Real-Interval Riemann–Liouville and Caputo Differintegrals -/

namespace MeasureTheory

private lemma sub_floor_add_one_re_lt_zero (ν : ℂ) :
    (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)).re < 0 := by
  have h : ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ).re = (⌊ν.re⌋₊ : ℝ) + 1 := by simp
  rw [Complex.sub_re, h]; linarith [Nat.lt_floor_add_one ν.re]

/-- Unified complex-order left-sided Riemann–Liouville differintegral on $\mathbb{R}$:
for $\mathrm{Re}(\nu) < 0$ it is `complexRLIntegral ν c x f`, and for $\mathrm{Re}(\nu) \ge 0$ it
is the $n$-th derivative at $x$ of $y \mapsto D_{c+}^{\nu - n} f(y)$ with
$n = \lfloor\mathrm{Re}(\nu)\rfloor_+ + 1$. -/
noncomputable def complexRLDifferintegral (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) : ℂ :=
  if ν.re < 0 then complexRLIntegral ν c x f
  else iteratedDeriv (⌊ν.re⌋₊ + 1)
    (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) x

/-- Definitional unfolding of `MeasureTheory.complexRLDifferintegral`. -/
lemma complexRLDifferintegral_def (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLDifferintegral ν c x f =
      if ν.re < 0 then complexRLIntegral ν c x f
      else iteratedDeriv (⌊ν.re⌋₊ + 1)
        (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) x := rfl

@[simp, grind =]
theorem complexRLDifferintegral_of_re_lt_zero {ν : ℂ} (hν : ν.re < 0) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLDifferintegral ν c x f = complexRLIntegral ν c x f := by
  rw [complexRLDifferintegral_def, ite_eq_left hν]

@[simp, grind =]
theorem complexRLDifferintegral_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLDifferintegral ν c x f =
      iteratedDeriv (⌊ν.re⌋₊ + 1)
        (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) x := by
  rw [complexRLDifferintegral_def, ite_eq_right (not_lt.mpr hν)]

@[simp, grind =]
theorem complexRLDifferintegral_zero (ν : ℂ) (c x : ℝ) :
    complexRLDifferintegral ν c x 0 = 0 := by
  by_cases hν : ν.re < 0
  · simp [hν]
  · simp [complexRLDifferintegral_of_re_nonneg (not_lt.mp hν)]

/-- Homogeneity of `complexRLDifferintegral` under left complex multiplication. -/
theorem complexRLDifferintegral_const_mul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexRLDifferintegral ν c x (fun y ↦ a * f y) = a * complexRLDifferintegral ν c x f := by
  by_cases hν : ν.re < 0
  · simp [hν, complexRLIntegral_const_mul]
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    rw [complexRLDifferintegral_of_re_nonneg hν0, complexRLDifferintegral_of_re_nonneg hν0]
    have heq : (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y
          (fun u ↦ a * f u)) =
        a • (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) :=
      funext fun y ↦ complexRLIntegral_const_mul _ c y a f
    rw [heq, iteratedDeriv_const_smul_field a, smul_eq_mul]

/-- Homogeneity of `complexRLDifferintegral` under complex scalar multiplication. -/
theorem complexRLDifferintegral_const_smul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexRLDifferintegral ν c x (a • f) = a • complexRLDifferintegral ν c x f :=
  complexRLDifferintegral_const_mul ν c x a f

@[simp, grind =]
theorem complexRLDifferintegral_neg (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexRLDifferintegral ν c x (-f) = -complexRLDifferintegral ν c x f := by
  simpa using complexRLDifferintegral_const_smul ν c x (-1) f

/-- Full $\mathbb{C}$-linearity of `complexRLDifferintegral` on $(c, T)$. -/
theorem complexRLDifferintegral_linear_combination (ν a b : ℂ) {c x T : ℝ} {f g : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (hf : ContinuousOn f (Icc c T)) (hg : ContinuousOn g (Icc c T))
    (hdiff_f : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) x)
    (hdiff_g : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y g) x) :
    complexRLDifferintegral ν c x (fun y ↦ a * f y + b * g y) =
      a * complexRLDifferintegral ν c x f + b * complexRLDifferintegral ν c x g := by
  have haf : ContinuousOn (fun y ↦ a * f y) (Icc c T) := continuousOn_const.mul hf
  have hbg : ContinuousOn (fun y ↦ b * g y) (Icc c T) := continuousOn_const.mul hg
  by_cases hν : ν.re < 0
  · simp_rw [complexRLDifferintegral_of_re_lt_zero hν]
    rw [complexRLIntegral_add (f := fun y ↦ a * f y) (g := fun y ↦ b * g y)
      (intervalIntegrable_cpow_mul_of_continuousOn hν hx.1.le
        (haf.mono (Icc_subset_Icc_right hx.2.le)))
      (intervalIntegrable_cpow_mul_of_continuousOn hν hx.1.le
        (hbg.mono (Icc_subset_Icc_right hx.2.le))),
      complexRLIntegral_const_mul, complexRLIntegral_const_mul]
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    have hsub : (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)).re < 0 := sub_floor_add_one_re_lt_zero ν
    simp_rw [complexRLDifferintegral_of_re_nonneg hν0]
    let F : ℝ → ℂ := fun y ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f
    let G : ℝ → ℂ := fun y ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y g
    have hev : (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y
          (fun u ↦ a * f u + b * g u)) =ᶠ[𝓝 x] (a • F) + (b • G) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [complexRLIntegral_add (f := fun u ↦ a * f u) (g := fun u ↦ b * g u)
        (intervalIntegrable_cpow_mul_of_continuousOn hsub hy.1.le
          (haf.mono (Icc_subset_Icc_right hy.2.le)))
        (intervalIntegrable_cpow_mul_of_continuousOn hsub hy.1.le
          (hbg.mono (Icc_subset_Icc_right hy.2.le))),
        complexRLIntegral_const_mul, complexRLIntegral_const_mul]
      rfl
    have hfa : ContDiffAt ℝ (⌊ν.re⌋₊ + 1) (a • F) x := (hdiff_f hν0).const_smul a
    have hgb : ContDiffAt ℝ (⌊ν.re⌋₊ + 1) (b • G) x := (hdiff_g hν0).const_smul b
    rw [hev.iteratedDeriv_eq, iteratedDeriv_add hfa hgb,
      iteratedDeriv_const_smul_field a, iteratedDeriv_const_smul_field b, smul_eq_mul, smul_eq_mul]

/-- Additivity of `complexRLDifferintegral` on $(c, T)$. -/
theorem complexRLDifferintegral_add {ν : ℂ} {c x T : ℝ} {f g : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (hf : ContinuousOn f (Icc c T)) (hg : ContinuousOn g (Icc c T))
    (hdiff_f : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) x)
    (hdiff_g : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y g) x) :
    complexRLDifferintegral ν c x (fun y ↦ f y + g y) =
      complexRLDifferintegral ν c x f + complexRLDifferintegral ν c x g := by
  simpa using complexRLDifferintegral_linear_combination ν 1 1 hx hf hg hdiff_f hdiff_g

/-- Subtractivity of `complexRLDifferintegral` on $(c, T)$. -/
theorem complexRLDifferintegral_sub {ν : ℂ} {c x T : ℝ} {f g : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (hf : ContinuousOn f (Icc c T)) (hg : ContinuousOn g (Icc c T))
    (hdiff_f : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) x)
    (hdiff_g : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y g) x) :
    complexRLDifferintegral ν c x (fun y ↦ f y - g y) =
      complexRLDifferintegral ν c x f - complexRLDifferintegral ν c x g := by
  simpa [sub_eq_add_neg] using
    complexRLDifferintegral_linear_combination ν 1 (-1) hx hf hg hdiff_f hdiff_g

/-- Congruence of `complexRLDifferintegral ν c x f` on $(c, T)$ for $x \in (c, T)$. -/
theorem complexRLDifferintegral_congr_Ioo {ν : ℂ} {c x T : ℝ} {f g : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (h : EqOn f g (Ioo c T)) :
    complexRLDifferintegral ν c x f = complexRLDifferintegral ν c x g := by
  by_cases hν : ν.re < 0
  · simp_rw [complexRLDifferintegral_of_re_lt_zero hν]
    exact complexRLIntegral_congr_Ioo hx.1.le (h.mono (Ioo_subset_Ioo_right hx.2.le))
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    simp_rw [complexRLDifferintegral_of_re_nonneg hν0]
    have hev : (fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y f) =ᶠ[𝓝 x]
        fun y : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c y g := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact complexRLIntegral_congr_Ioo hy.1.le (h.mono (Ioo_subset_Ioo_right hy.2.le))
    exact hev.iteratedDeriv_eq _

/-- Congruence of `complexRLDifferintegral ν c x f` on $[c, T]$ for $x \in (c, T)$. -/
theorem complexRLDifferintegral_congr_Icc {ν : ℂ} {c x T : ℝ} {f g : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (h : EqOn f g (Icc c T)) :
    complexRLDifferintegral ν c x f = complexRLDifferintegral ν c x g :=
  complexRLDifferintegral_congr_Ioo hx (h.mono Ioo_subset_Icc_self)

/-- At nonnegative integer orders $\nu = n \in \mathbb{N}$, `complexRLDifferintegral n c x f`
reduces to `iteratedDeriv n f x` for $f$ continuous on $[c, T]$ and $x \in (c, T)$. -/
theorem complexRLDifferintegral_natCast (n : ℕ) {c x T : ℝ} {f : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (hf : ContinuousOn f (Icc c T)) :
    complexRLDifferintegral (n : ℂ) c x f = iteratedDeriv n f x := by
  rw [complexRLDifferintegral_of_re_nonneg (by simp : 0 ≤ (n : ℂ).re),
    show ⌊(n : ℂ).re⌋₊ = n by simp,
    show (n : ℂ) - ((n + 1 : ℕ) : ℂ) = -1 by push_cast; ring]
  simp_rw [complexRLIntegral_neg_one]
  rw [iteratedDeriv_succ']
  have hderiv : deriv (fun y : ℝ ↦ ∫ u : ℝ in c..y, f u) =ᶠ[𝓝 x] f := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
      (hf.continuousAt (Icc_mem_nhds hy.1 hy.2))).deriv
  exact hderiv.iteratedDeriv_eq n

private lemma hasDerivAt_ofReal_sub_cpow (z : ℂ) {c x : ℝ} (hcx : c < x) :
    HasDerivAt (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) ^ z) (z * ((x - c : ℝ) : ℂ) ^ (z - 1)) x := by
  have hslit : ((x : ℂ) - (c : ℂ)) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hcx)
  have hd : HasDerivAt (fun w : ℂ ↦ (w - (c : ℂ)) ^ z) (z * ((x : ℂ) - (c : ℂ)) ^ (z - 1))
      (x : ℂ) := by
    simpa only [mul_one] using
      ((hasDerivAt_id' (x : ℂ)).sub_const (c : ℂ)).cpow_const (c := z) hslit
  simpa only [Function.comp_def, Complex.ofReal_sub] using hd.comp_ofReal

private lemma iteratedDeriv_sub_cpow_div_Gamma (k : ℕ) (z : ℂ) {c x : ℝ} (hcx : c < x) :
    iteratedDeriv k (fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ z / Complex.Gamma (z + 1)) x =
      ((x - c : ℝ) : ℂ) ^ (z - (k : ℂ)) / Complex.Gamma (z - (k : ℂ) + 1) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ z / Complex.Gamma (z + 1)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ (z - 1) / Complex.Gamma (z - 1 + 1) := by
      filter_upwards [Ioi_mem_nhds hcx] with y (hy : c < y)
      rw [((hasDerivAt_ofReal_sub_cpow z hy).div_const (Complex.Gamma (z + 1))).deriv,
        sub_add_cancel, div_eq_mul_inv, div_eq_mul_inv,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z]; ring
    rw [hev.iteratedDeriv_eq k, ih (z - 1)]; congr 2 <;> push_cast <;> ring

/-- General power rule for `complexRLDifferintegral`: for any $\nu \in \mathbb{C}$,
$\mathrm{Re}(b) > -1$, and $c < x$,
$D_{c+}^\nu((y \mapsto (y - c)^b))(x) =
\frac{\Gamma(b + 1)}{\Gamma(b - \nu + 1)} (x - c)^{b - \nu}$. -/
theorem complexRLDifferintegral_sub_cpow (ν : ℂ) {b : ℂ} {c x : ℝ}
    (hb : -1 < b.re) (hcx : c < x) :
    complexRLDifferintegral ν c x (fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ b) =
      (Complex.Gamma (b + 1) / Complex.Gamma (b - ν + 1)) * ((x - c : ℝ) : ℂ) ^ (b - ν) := by
  by_cases hν : ν.re < 0
  · rw [complexRLDifferintegral_of_re_lt_zero hν]; exact complexRLIntegral_sub_cpow hν hb hcx
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    set n : ℕ := ⌊ν.re⌋₊ + 1
    rw [complexRLDifferintegral_of_re_nonneg hν0]
    have hev : (fun y : ℝ ↦ complexRLIntegral (ν - (n : ℂ)) c y
          (fun u : ℝ ↦ ((u - c : ℝ) : ℂ) ^ b)) =ᶠ[𝓝 x]
        Complex.Gamma (b + 1) • (fun y : ℝ ↦
          ((y - c : ℝ) : ℂ) ^ (b - (ν - (n : ℂ))) /
            Complex.Gamma (b - (ν - (n : ℂ)) + 1)) := by
      filter_upwards [Ioi_mem_nhds hcx] with y (hy : c < y)
      rw [complexRLIntegral_sub_cpow (sub_floor_add_one_re_lt_zero ν) hb hy,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_smul_field (Complex.Gamma (b + 1)),
      iteratedDeriv_sub_cpow_div_Gamma n (b - (ν - (n : ℂ))) hcx, smul_eq_mul,
      show b - (ν - (n : ℂ)) - (n : ℂ) = b - ν by ring]; ring

/-- Complex-order left-sided Caputo fractional derivative on $\mathbb{R}$:
${}^C D_{c+}^\nu f(x) = D_{c+}^{\nu - n}(f^{(n)})(x)$ with
$n = \lfloor\mathrm{Re}(\nu)\rfloor_+ + 1$. -/
noncomputable def complexCaputoDeriv (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) : ℂ :=
  complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c x (iteratedDeriv (⌊ν.re⌋₊ + 1) f)

/-- Definitional unfolding of `MeasureTheory.complexCaputoDeriv`. -/
lemma complexCaputoDeriv_def (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDeriv ν c x f =
      complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c x
        (iteratedDeriv (⌊ν.re⌋₊ + 1) f) := rfl

@[simp, grind =]
theorem complexCaputoDeriv_self (ν : ℂ) (c : ℝ) (f : ℝ → ℂ) :
    complexCaputoDeriv ν c c f = 0 := by simp [complexCaputoDeriv_def]

@[simp, grind =]
theorem complexCaputoDeriv_zero (ν : ℂ) (c x : ℝ) : complexCaputoDeriv ν c x 0 = 0 := by
  have hd : iteratedDeriv (⌊ν.re⌋₊ + 1) (0 : ℝ → ℂ) = 0 :=
    funext fun y ↦ by change iteratedDeriv _ (fun _ ↦ (0 : ℂ)) y = 0; simp
  rw [complexCaputoDeriv_def, hd, complexRLIntegral_zero]

/-- Homogeneity of `complexCaputoDeriv` under left complex multiplication. -/
theorem complexCaputoDeriv_const_mul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexCaputoDeriv ν c x (fun y ↦ a * f y) = a * complexCaputoDeriv ν c x f := by
  have hd : iteratedDeriv (⌊ν.re⌋₊ + 1) (fun y ↦ a * f y) =
      fun y ↦ a * iteratedDeriv (⌊ν.re⌋₊ + 1) f y := by
    have hmul : (fun y ↦ a * f y) = a • f := funext fun y ↦ (smul_eq_mul a (f y)).symm
    rw [hmul]
    exact funext fun y ↦ by
      simpa only [smul_eq_mul] using
        iteratedDeriv_const_smul_field (n := ⌊ν.re⌋₊ + 1) (x := y) a f
  rw [complexCaputoDeriv_def, complexCaputoDeriv_def, hd, complexRLIntegral_const_mul]

/-- Homogeneity of `complexCaputoDeriv` under complex scalar multiplication. -/
theorem complexCaputoDeriv_const_smul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexCaputoDeriv ν c x (a • f) = a • complexCaputoDeriv ν c x f :=
  complexCaputoDeriv_const_mul ν c x a f

@[simp, grind =]
theorem complexCaputoDeriv_neg (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDeriv ν c x (-f) = -complexCaputoDeriv ν c x f := by
  simpa using complexCaputoDeriv_const_smul ν c x (-1) f

/-- The complex-order Caputo derivative of a constant function vanishes identically. -/
theorem complexCaputoDeriv_const (ν : ℂ) (c x : ℝ) (a : ℂ) :
    complexCaputoDeriv ν c x (fun _ ↦ a) = 0 := by
  have hd : iteratedDeriv (⌊ν.re⌋₊ + 1) (fun _ : ℝ ↦ a) = 0 :=
    funext fun y ↦ by simp [iteratedDeriv_const]
  rw [complexCaputoDeriv_def, hd, complexRLIntegral_zero]

/-- Unified complex-order Caputo fractional differintegral on $\mathbb{R}$, reducing to
`complexRLIntegral` when $\mathrm{Re}(\nu) < 0$ and to `complexCaputoDeriv` when
$\mathrm{Re}(\nu) \ge 0$. -/
noncomputable def complexCaputoDifferintegral (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) : ℂ :=
  if ν.re < 0 then complexRLIntegral ν c x f else complexCaputoDeriv ν c x f

/-- Definitional unfolding of `MeasureTheory.complexCaputoDifferintegral`. -/
lemma complexCaputoDifferintegral_def (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x f =
      if ν.re < 0 then complexRLIntegral ν c x f else complexCaputoDeriv ν c x f := rfl

@[simp, grind =]
theorem complexCaputoDifferintegral_of_re_lt_zero {ν : ℂ} (hν : ν.re < 0) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x f = complexRLIntegral ν c x f := by
  rw [complexCaputoDifferintegral_def, ite_eq_left hν]

@[simp, grind =]
theorem complexCaputoDifferintegral_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x f = complexCaputoDeriv ν c x f := by
  rw [complexCaputoDifferintegral_def, ite_eq_right (not_lt.mpr hν)]

@[simp, grind =]
theorem complexCaputoDifferintegral_self (ν : ℂ) (c : ℝ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c c f = 0 := by
  by_cases hν : ν.re < 0 <;> simp [complexCaputoDifferintegral_def, hν]

@[simp, grind =]
theorem complexCaputoDifferintegral_zero (ν : ℂ) (c x : ℝ) :
    complexCaputoDifferintegral ν c x 0 = 0 := by
  by_cases hν : ν.re < 0 <;> simp [complexCaputoDifferintegral_def, hν]

/-- Homogeneity of `complexCaputoDifferintegral` under left complex multiplication. -/
theorem complexCaputoDifferintegral_const_mul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x (fun y ↦ a * f y) =
      a * complexCaputoDifferintegral ν c x f := by
  by_cases hν : ν.re < 0
  · simp [hν, complexRLIntegral_const_mul]
  · simp [not_lt.mp hν, complexCaputoDeriv_const_mul]

/-- Homogeneity of `complexCaputoDifferintegral` under complex scalar multiplication. -/
theorem complexCaputoDifferintegral_const_smul (ν : ℂ) (c x : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x (a • f) = a • complexCaputoDifferintegral ν c x f :=
  complexCaputoDifferintegral_const_mul ν c x a f

@[simp, grind =]
theorem complexCaputoDifferintegral_neg (ν : ℂ) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x (-f) = -complexCaputoDifferintegral ν c x f := by
  simpa using complexCaputoDifferintegral_const_smul ν c x (-1) f

/-- For $\mathrm{Re}(\nu) < 0$, `complexCaputoDifferintegral` coincides with
`complexRLDifferintegral`. -/
theorem complexCaputoDifferintegral_eq_rl_of_re_lt_zero
    {ν : ℂ} (hν : ν.re < 0) (c x : ℝ) (f : ℝ → ℂ) :
    complexCaputoDifferintegral ν c x f = complexRLDifferintegral ν c x f := by
  rw [complexCaputoDifferintegral_of_re_lt_zero hν, complexRLDifferintegral_of_re_lt_zero hν]

end MeasureTheory

/-! ### Complex-Segment Riemann–Liouville and Caputo Differintegrals -/

namespace Complex

/-- Unified complex-order Riemann–Liouville differintegral along the directed complex segment
$[c, x] \subset \mathbb{C}$ with branch $\arg(x - c) \in [0, 2\pi)$. -/
noncomputable def complexSegmentRLDifferintegral (ν c x : ℂ) (f : ℂ → ℂ) : ℂ :=
  if ν.re < 0 then complexSegmentRLIntegral ν c x f
  else if x = c then 0
  else ((x - c) ^ (⌊ν.re⌋₊ + 1))⁻¹ *
    iteratedDeriv (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) f) 1

/-- Definitional unfolding of `Complex.complexSegmentRLDifferintegral`. -/
lemma complexSegmentRLDifferintegral_def (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x f =
      if ν.re < 0 then complexSegmentRLIntegral ν c x f
      else if x = c then 0
      else ((x - c) ^ (⌊ν.re⌋₊ + 1))⁻¹ *
        iteratedDeriv (⌊ν.re⌋₊ + 1)
          (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
            c (c + (t : ℂ) * (x - c)) f) 1 := rfl

@[simp, grind =]
theorem complexSegmentRLDifferintegral_of_re_lt_zero {ν : ℂ} (hν : ν.re < 0) (c x : ℂ)
    (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x f = complexSegmentRLIntegral ν c x f := by
  rw [complexSegmentRLDifferintegral_def, ite_eq_left hν]

/-- Explicit formula for `complexSegmentRLDifferintegral` when $\mathrm{Re}(\nu) \ge 0$ and
$x \ne c$. -/
theorem complexSegmentRLDifferintegral_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) {c x : ℂ}
    (hxc : x ≠ c) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x f =
      ((x - c) ^ (⌊ν.re⌋₊ + 1))⁻¹ *
        iteratedDeriv (⌊ν.re⌋₊ + 1)
          (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
            c (c + (t : ℂ) * (x - c)) f) 1 := by
  rw [complexSegmentRLDifferintegral_def, ite_eq_right (not_lt.mpr hν), ite_eq_right hxc]

@[simp, grind =]
theorem complexSegmentRLDifferintegral_self (ν c : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c c f = 0 := by
  by_cases hν : ν.re < 0 <;> simp [complexSegmentRLDifferintegral_def, hν]

@[simp, grind =]
theorem complexSegmentRLDifferintegral_zero (ν c x : ℂ) :
    complexSegmentRLDifferintegral ν c x 0 = 0 := by
  by_cases hν : ν.re < 0
  · simp [hν]
  · by_cases hxc : x = c
    · subst hxc; simp
    · simp [complexSegmentRLDifferintegral_of_re_nonneg (not_lt.mp hν) hxc]

/-- Reduction of `complexSegmentRLDifferintegral` to a unit-interval real differintegral when
$x \ne c$. -/
theorem complexSegmentRLDifferintegral_eq_cpowArgZeroTwoPi_mul_unit
    {ν c x : ℂ} (hxc : x ≠ c) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x f =
      cpowArgZeroTwoPi (x - c) (-ν) *
        complexRLDifferintegral ν 0 1 (fun t : ℝ ↦ f (c + (t : ℂ) * (x - c))) := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hxc
  by_cases hν : ν.re < 0
  · rw [complexSegmentRLDifferintegral_of_re_lt_zero hν,
      complexRLDifferintegral_of_re_lt_zero hν,
      complexSegmentRLIntegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    set n : ℕ := ⌊ν.re⌋₊ + 1
    rw [complexSegmentRLDifferintegral_of_re_nonneg hν0 hxc,
      complexRLDifferintegral_of_re_nonneg hν0]
    have hev : (fun t : ℝ ↦ complexSegmentRLIntegral (ν - (n : ℂ)) c
          (c + (t : ℂ) * (x - c)) f) =ᶠ[𝓝 (1 : ℝ)]
        cpowArgZeroTwoPi (x - c) (-(ν - (n : ℂ))) •
          (fun t : ℝ ↦ complexRLIntegral (ν - (n : ℂ)) 0 t
            (fun s : ℝ ↦ f (c + (s : ℂ) * (x - c)))) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact complexSegmentRLIntegral_ray_apply hxc f ht.le
    have hsplit : cpowArgZeroTwoPi (x - c) (-(ν - (n : ℂ))) =
        (x - c) ^ n * cpowArgZeroTwoPi (x - c) (-ν) := by
      rw [show -(ν - (n : ℂ)) = (n : ℂ) + -ν by ring,
        cpowArgZeroTwoPi_add hsub, cpowArgZeroTwoPi_natCast]
    dsimp only [n] at hev hsplit ⊢
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_const_smul_field (cpowArgZeroTwoPi (x - c) (-(ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)))),
      smul_eq_mul, hsplit, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsub), one_mul]

/-- Homogeneity of `complexSegmentRLDifferintegral` under left complex multiplication. -/
theorem complexSegmentRLDifferintegral_const_mul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x (fun z ↦ a * f z) =
      a * complexSegmentRLDifferintegral ν c x f := by
  by_cases hxc : x = c
  · subst hxc; simp
  · simp_rw [complexSegmentRLDifferintegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
    rw [complexRLDifferintegral_const_mul]; ring

/-- Homogeneity of `complexSegmentRLDifferintegral` under complex scalar multiplication. -/
theorem complexSegmentRLDifferintegral_const_smul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x (a • f) =
      a • complexSegmentRLDifferintegral ν c x f :=
  complexSegmentRLDifferintegral_const_mul ν c x a f

@[simp, grind =]
theorem complexSegmentRLDifferintegral_neg (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν c x (-f) = -complexSegmentRLDifferintegral ν c x f := by
  simpa using complexSegmentRLDifferintegral_const_smul ν c x (-1) f

/-- Full $\mathbb{C}$-linearity of `complexSegmentRLDifferintegral`. -/
theorem complexSegmentRLDifferintegral_linear_combination (ν c x a b : ℂ) {T : ℝ} {f g : ℂ → ℂ}
    (hT : 1 < T)
    (hf : ContinuousOn f (segment ℝ c (c + (T : ℂ) * (x - c))))
    (hg : ContinuousOn g (segment ℝ c (c + (T : ℂ) * (x - c))))
    (hdiff_f : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) f) 1)
    (hdiff_g : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) g) 1) :
    complexSegmentRLDifferintegral ν c x (fun z ↦ a * f z + b * g z) =
      a * complexSegmentRLDifferintegral ν c x f +
        b * complexSegmentRLDifferintegral ν c x g := by
  by_cases hxc : x = c
  · subst hxc; simp
  · have hT0 : 0 < T := zero_lt_one.trans hT
    have hmap : ∀ {h : ℂ → ℂ}, ContinuousOn h (segment ℝ c (c + (T : ℂ) * (x - c))) →
        ContinuousOn (fun s : ℝ ↦ h (c + (s : ℂ) * (x - c))) (Icc 0 T) := fun hh ↦
      hh.comp (by fun_prop) fun s hs ↦ by
        rw [segment_eq_image']
        refine ⟨s / T, ⟨div_nonneg hs.1 hT0.le, (div_le_one hT0).mpr hs.2⟩, ?_⟩
        simp only [Complex.real_smul, Complex.ofReal_div, add_sub_cancel_left]
        field_simp [Complex.ofReal_ne_zero.mpr hT0.ne']
    have hcd : ∀ {h : ℂ → ℂ},
        (0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
          (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
            c (c + (t : ℂ) * (x - c)) h) 1) →
        0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
          (fun t : ℝ ↦ complexRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) 0 t
            (fun s : ℝ ↦ h (c + (s : ℂ) * (x - c)))) 1 := fun {h} hd h0 ↦ by
      set C : ℂ := cpowArgZeroTwoPi (x - c) (-(ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)))
      have hC : C ≠ 0 := cpowArgZeroTwoPi_ne_zero (sub_ne_zero.mpr hxc) _
      refine (contDiffAt_const (c := C⁻¹).mul (hd h0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      rw [complexSegmentRLIntegral_ray_apply hxc h ht.le, inv_mul_cancel_left₀ hC]
    simp_rw [complexSegmentRLDifferintegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
    rw [complexRLDifferintegral_linear_combination ν a b ⟨zero_lt_one, hT⟩ (hmap hf) (hmap hg)
      (hcd hdiff_f) (hcd hdiff_g)]; ring

/-- Additivity of `complexSegmentRLDifferintegral`. -/
theorem complexSegmentRLDifferintegral_add {ν c x : ℂ} {T : ℝ} {f g : ℂ → ℂ}
    (hT : 1 < T)
    (hf : ContinuousOn f (segment ℝ c (c + (T : ℂ) * (x - c))))
    (hg : ContinuousOn g (segment ℝ c (c + (T : ℂ) * (x - c))))
    (hdiff_f : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) f) 1)
    (hdiff_g : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) g) 1) :
    complexSegmentRLDifferintegral ν c x (fun z ↦ f z + g z) =
      complexSegmentRLDifferintegral ν c x f + complexSegmentRLDifferintegral ν c x g := by
  simpa using complexSegmentRLDifferintegral_linear_combination ν c x 1 1 hT hf hg hdiff_f hdiff_g

/-- Subtractivity of `complexSegmentRLDifferintegral`. -/
theorem complexSegmentRLDifferintegral_sub {ν c x : ℂ} {T : ℝ} {f g : ℂ → ℂ}
    (hT : 1 < T)
    (hf : ContinuousOn f (segment ℝ c (c + (T : ℂ) * (x - c))))
    (hg : ContinuousOn g (segment ℝ c (c + (T : ℂ) * (x - c))))
    (hdiff_f : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) f) 1)
    (hdiff_g : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1)
      (fun t : ℝ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ))
        c (c + (t : ℂ) * (x - c)) g) 1) :
    complexSegmentRLDifferintegral ν c x (fun z ↦ f z - g z) =
      complexSegmentRLDifferintegral ν c x f - complexSegmentRLDifferintegral ν c x g := by
  simpa [sub_eq_add_neg] using
    complexSegmentRLDifferintegral_linear_combination ν c x 1 (-1) hT hf hg hdiff_f hdiff_g

/-- Congruence of `complexSegmentRLDifferintegral ν c x f` on an extended ray segment
$[c, c + T(x - c)]$ with $T > 1$. -/
theorem complexSegmentRLDifferintegral_congr {ν c x : ℂ} {T : ℝ} {f g : ℂ → ℂ}
    (hT : 1 < T) (h : EqOn f g (segment ℝ c (c + (T : ℂ) * (x - c)))) :
    complexSegmentRLDifferintegral ν c x f = complexSegmentRLDifferintegral ν c x g := by
  by_cases hxc : x = c
  · subst hxc; simp
  · have hT0 : 0 < T := zero_lt_one.trans hT
    simp_rw [complexSegmentRLDifferintegral_eq_cpowArgZeroTwoPi_mul_unit hxc]
    congr 1
    refine complexRLDifferintegral_congr_Icc ⟨zero_lt_one, hT⟩ fun s hs ↦ h ?_
    rw [segment_eq_image']
    refine ⟨s / T, ⟨div_nonneg hs.1 hT0.le, (div_le_one hT0).mpr hs.2⟩, ?_⟩
    simp only [Complex.real_smul, Complex.ofReal_div, add_sub_cancel_left]
    field_simp [Complex.ofReal_ne_zero.mpr hT0.ne']

private lemma iteratedDeriv_comp_ray_of_differentiableOn (n : ℕ) {c x : ℂ} {U : Set ℂ}
    {g : ℂ → ℂ} (hU : IsOpen U) (hxU : x ∈ U) (hg : DifferentiableOn ℂ g U) :
    iteratedDeriv n (fun t : ℝ ↦ g (c + (t : ℂ) * (x - c))) 1 =
      (x - c) ^ n * iteratedDeriv n g x := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hcont : Continuous (fun t : ℝ ↦ c + (t : ℂ) * (x - c)) := by fun_prop
    have h1 : c + ((1 : ℝ) : ℂ) * (x - c) ∈ U := by simpa using hxU
    have hev : deriv (fun t : ℝ ↦ g (c + (t : ℂ) * (x - c))) =ᶠ[𝓝 (1 : ℝ)]
        (x - c) • (fun t : ℝ ↦ deriv g (c + (t : ℂ) * (x - c))) := by
      filter_upwards [(hU.preimage hcont).mem_nhds h1] with t ht
      have hd_line : HasDerivAt (fun w : ℂ ↦ c + w * (x - c)) (x - c) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const (x - c)).const_add c
      have hd := (((hg.differentiableAt (hU.mem_nhds ht)).hasDerivAt.comp (t : ℂ)
        hd_line).comp_ofReal).deriv
      change deriv (fun s : ℝ ↦ g (c + (s : ℂ) * (x - c))) t = _ at hd
      rw [hd, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_smul_field (x - c), smul_eq_mul,
      ih (hg.deriv hU), pow_succ']; ring

/-- When $z \mapsto \mathrm{complexSegmentRLIntegral}\,(\nu - n)\,c\,z\,f$ is holomorphic on an
open neighborhood $U \ni x \ne c$ ($n = \lfloor\mathrm{Re}(\nu)\rfloor_+ + 1$),
`complexSegmentRLDifferintegral ν c x f` equals its ambient $n$-th complex derivative at $x$. -/
theorem complexSegmentRLDifferintegral_eq_complexDeriv_of_differentiableOn
    {ν c x : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hν : 0 ≤ ν.re) (hxc : x ≠ c) (hU : IsOpen U) (hxU : x ∈ U)
    (hhol : DifferentiableOn ℂ
      (fun z : ℂ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c z f) U) :
    complexSegmentRLDifferintegral ν c x f =
      iteratedDeriv (⌊ν.re⌋₊ + 1)
        (fun z : ℂ ↦ complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c z f) x := by
  rw [complexSegmentRLDifferintegral_of_re_nonneg hν hxc,
    iteratedDeriv_comp_ray_of_differentiableOn _ hU hxU hhol,
    inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr hxc))]

private lemma iteratedDeriv_comp_affine_real (n : ℕ) (G : ℝ → ℂ) (c a t₀ : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ G (c + a * t)) t₀ =
      (a : ℂ) ^ n * iteratedDeriv n G (c + a * t₀) := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ ↦ G (c + a * t)) =
        (a : ℂ) • (fun t : ℝ ↦ deriv G (c + a * t)) := by
      ext t
      have h1 : deriv (fun s : ℝ ↦ G (c + a * s)) t =
          deriv (fun s : ℝ ↦ (fun u ↦ G (c + u)) (a * s)) t := rfl
      rw [h1, deriv_comp_mul_left a (fun u ↦ G (c + u)) t, deriv_comp_const_add,
        Complex.real_smul, Pi.smul_apply, smul_eq_mul]
    rw [hderiv, iteratedDeriv_const_smul_field (a : ℂ), smul_eq_mul, ih (deriv G), pow_succ']; ring

/-- Agreement of `complexSegmentRLDifferintegral` with `MeasureTheory.complexRLDifferintegral` on
real endpoints $c < x$. -/
theorem complexSegmentRLDifferintegral_ofReal_eq_complexRLDifferintegral
    {ν : ℂ} {c x : ℝ} (hcx : c < x) (f : ℂ → ℂ) :
    complexSegmentRLDifferintegral ν (c : ℂ) (x : ℂ) f =
      complexRLDifferintegral ν c x (fun y : ℝ ↦ f (y : ℂ)) := by
  by_cases hν : ν.re < 0
  · rw [complexSegmentRLDifferintegral_of_re_lt_zero hν,
      complexRLDifferintegral_of_re_lt_zero hν,
      complexSegmentRLIntegral_ofReal_eq_complexRLIntegral hcx.le]
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    have hxc : (x : ℂ) ≠ (c : ℂ) := Complex.ofReal_injective.ne hcx.ne'
    set n : ℕ := ⌊ν.re⌋₊ + 1
    rw [complexSegmentRLDifferintegral_of_re_nonneg hν0 hxc,
      complexRLDifferintegral_of_re_nonneg hν0]
    let G : ℝ → ℂ := fun y ↦ complexRLIntegral (ν - (n : ℂ)) c y (fun u : ℝ ↦ f (u : ℂ))
    have hev : (fun t : ℝ ↦ complexSegmentRLIntegral (ν - (n : ℂ)) (c : ℂ)
          ((c : ℂ) + (t : ℂ) * ((x : ℂ) - (c : ℂ))) f) =ᶠ[𝓝 (1 : ℝ)]
        fun t : ℝ ↦ G (c + (x - c) * t) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
      have hcast : (c : ℂ) + (t : ℂ) * ((x : ℂ) - (c : ℂ)) =
          ((c + (x - c) * t : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, complexSegmentRLIntegral_ofReal_eq_complexRLIntegral (by nlinarith [hcx, ht])]
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_comp_affine_real n G c (x - c) 1,
      mul_one, add_sub_cancel, ← Complex.ofReal_sub,
      inv_mul_cancel_left₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hcx).ne'))]

/-- Complex-segment Caputo fractional derivative along $[c, x] \subset \mathbb{C}$:
${}^C D_{c+}^\nu f(x) = \mathrm{complexSegmentRLIntegral}\,(\nu - n)\,c\,x\,(f^{(n)})$ with
$n = \lfloor\mathrm{Re}(\nu)\rfloor_+ + 1$. -/
noncomputable def complexSegmentCaputoDeriv (ν c x : ℂ) (f : ℂ → ℂ) : ℂ :=
  complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c x (iteratedDeriv (⌊ν.re⌋₊ + 1) f)

/-- Definitional unfolding of `Complex.complexSegmentCaputoDeriv`. -/
lemma complexSegmentCaputoDeriv_def (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDeriv ν c x f =
      complexSegmentRLIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) c x
        (iteratedDeriv (⌊ν.re⌋₊ + 1) f) := rfl

@[simp, grind =]
theorem complexSegmentCaputoDeriv_self (ν c : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDeriv ν c c f = 0 := by simp [complexSegmentCaputoDeriv_def]

@[simp, grind =]
theorem complexSegmentCaputoDeriv_zero (ν c x : ℂ) : complexSegmentCaputoDeriv ν c x 0 = 0 := by
  have hd : iteratedDeriv (⌊ν.re⌋₊ + 1) (0 : ℂ → ℂ) = 0 :=
    funext fun z ↦ by change iteratedDeriv _ (fun _ ↦ (0 : ℂ)) z = 0; simp
  rw [complexSegmentCaputoDeriv_def, hd, complexSegmentRLIntegral_zero]

/-- Homogeneity of `complexSegmentCaputoDeriv` under left complex multiplication. -/
theorem complexSegmentCaputoDeriv_const_mul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDeriv ν c x (fun z ↦ a * f z) = a * complexSegmentCaputoDeriv ν c x f := by
  have hd : iteratedDeriv (⌊ν.re⌋₊ + 1) (fun z ↦ a * f z) =
      fun z ↦ a * iteratedDeriv (⌊ν.re⌋₊ + 1) f z := by
    have hmul : (fun z ↦ a * f z) = a • f := funext fun z ↦ (smul_eq_mul a (f z)).symm
    rw [hmul]
    exact funext fun z ↦ by
      simpa only [smul_eq_mul] using
        iteratedDeriv_const_smul_field (n := ⌊ν.re⌋₊ + 1) (x := z) a f
  rw [complexSegmentCaputoDeriv_def, complexSegmentCaputoDeriv_def, hd,
    complexSegmentRLIntegral_const_mul]

/-- Homogeneity of `complexSegmentCaputoDeriv` under complex scalar multiplication. -/
theorem complexSegmentCaputoDeriv_const_smul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDeriv ν c x (a • f) = a • complexSegmentCaputoDeriv ν c x f :=
  complexSegmentCaputoDeriv_const_mul ν c x a f

@[simp, grind =]
theorem complexSegmentCaputoDeriv_neg (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDeriv ν c x (-f) = -complexSegmentCaputoDeriv ν c x f := by
  simpa using complexSegmentCaputoDeriv_const_smul ν c x (-1) f

/-- The complex-segment Caputo derivative of a constant function vanishes identically. -/
theorem complexSegmentCaputoDeriv_const (ν c x a : ℂ) :
    complexSegmentCaputoDeriv ν c x (fun _ ↦ a) = 0 := by
  have hd : iteratedDeriv (⌊ν.re⌋₊ + 1) (fun _ : ℂ ↦ a) = 0 :=
    funext fun z ↦ by simp [iteratedDeriv_const]
  rw [complexSegmentCaputoDeriv_def, hd, complexSegmentRLIntegral_zero]

/-- Unified complex-segment Caputo differintegral along $[c, x] \subset \mathbb{C}$, reducing to
`complexSegmentRLIntegral` when $\mathrm{Re}(\nu) < 0$ and to `complexSegmentCaputoDeriv` when
$\mathrm{Re}(\nu) \ge 0$. -/
noncomputable def complexSegmentCaputoDifferintegral (ν c x : ℂ) (f : ℂ → ℂ) : ℂ :=
  if ν.re < 0 then complexSegmentRLIntegral ν c x f else complexSegmentCaputoDeriv ν c x f

/-- Definitional unfolding of `Complex.complexSegmentCaputoDifferintegral`. -/
lemma complexSegmentCaputoDifferintegral_def (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x f =
      if ν.re < 0 then complexSegmentRLIntegral ν c x f else complexSegmentCaputoDeriv ν c x f :=
  rfl

@[simp, grind =]
theorem complexSegmentCaputoDifferintegral_of_re_lt_zero
    {ν : ℂ} (hν : ν.re < 0) (c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x f = complexSegmentRLIntegral ν c x f := by
  rw [complexSegmentCaputoDifferintegral_def, ite_eq_left hν]

@[simp, grind =]
theorem complexSegmentCaputoDifferintegral_of_re_nonneg
    {ν : ℂ} (hν : 0 ≤ ν.re) (c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x f = complexSegmentCaputoDeriv ν c x f := by
  rw [complexSegmentCaputoDifferintegral_def, ite_eq_right (not_lt.mpr hν)]

@[simp, grind =]
theorem complexSegmentCaputoDifferintegral_self (ν c : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c c f = 0 := by
  by_cases hν : ν.re < 0 <;> simp [complexSegmentCaputoDifferintegral_def, hν]

@[simp, grind =]
theorem complexSegmentCaputoDifferintegral_zero (ν c x : ℂ) :
    complexSegmentCaputoDifferintegral ν c x 0 = 0 := by
  by_cases hν : ν.re < 0 <;> simp [complexSegmentCaputoDifferintegral_def, hν]

/-- Homogeneity of `complexSegmentCaputoDifferintegral` under left complex multiplication. -/
theorem complexSegmentCaputoDifferintegral_const_mul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x (fun z ↦ a * f z) =
      a * complexSegmentCaputoDifferintegral ν c x f := by
  by_cases hν : ν.re < 0
  · simp [hν, complexSegmentRLIntegral_const_mul]
  · simp [not_lt.mp hν, complexSegmentCaputoDeriv_const_mul]

/-- Homogeneity of `complexSegmentCaputoDifferintegral` under complex scalar multiplication. -/
theorem complexSegmentCaputoDifferintegral_const_smul (ν c x a : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x (a • f) =
      a • complexSegmentCaputoDifferintegral ν c x f :=
  complexSegmentCaputoDifferintegral_const_mul ν c x a f

@[simp, grind =]
theorem complexSegmentCaputoDifferintegral_neg (ν c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x (-f) =
      -complexSegmentCaputoDifferintegral ν c x f := by
  simpa using complexSegmentCaputoDifferintegral_const_smul ν c x (-1) f

/-- For $\mathrm{Re}(\nu) < 0$, `complexSegmentCaputoDifferintegral` coincides with
`complexSegmentRLDifferintegral`. -/
theorem complexSegmentCaputoDifferintegral_eq_rl_of_re_lt_zero
    {ν : ℂ} (hν : ν.re < 0) (c x : ℂ) (f : ℂ → ℂ) :
    complexSegmentCaputoDifferintegral ν c x f = complexSegmentRLDifferintegral ν c x f := by
  rw [complexSegmentCaputoDifferintegral_of_re_lt_zero hν,
    complexSegmentRLDifferintegral_of_re_lt_zero hν]

end Complex

/-! ### Analyticity in the Complex Order Across $\mathrm{Re}(\nu) = 0$ and Witnesses -/

namespace MeasureTheory

private lemma contDiffOn_iteratedDerivWithin_ftc {N k : ℕ} {c x T : ℝ} {f : ℝ → ℂ}
    (hk : k + 1 ≤ N) (hcx : c ≤ x) (hxT : x ≤ T) (hcT : c < T)
    (hf : ContDiffOn ℝ N f (Icc c T)) :
    iteratedDerivWithin k f (Icc c T) x =
      iteratedDerivWithin k f (Icc c T) c +
        ∫ u : ℝ in c..x, iteratedDerivWithin (k + 1) f (Icc c T) u := by
  have hud : UniqueDiffOn ℝ (Icc c T) := uniqueDiffOn_Icc hcT
  have hcont_k := (hf.continuousOn_iteratedDerivWithin
    (by exact_mod_cast Nat.le_of_succ_le hk) hud).mono (Icc_subset_Icc_right hxT)
  have hcont_k1 := (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hud).mono
    (Icc_subset_Icc_right hxT)
  have hderiv : ∀ u ∈ Ioo c x, HasDerivAt (iteratedDerivWithin k f (Icc c T))
      (iteratedDerivWithin (k + 1) f (Icc c T) u) u := fun u hu ↦ by
    have huT : u ∈ Ioo c T := ⟨hu.1, hu.2.trans_le hxT⟩
    have hdw := (hf.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast hk : (k : WithTop ℕ∞) < (N : WithTop ℕ∞)) hud
      u (Ioo_subset_Icc_self huT)).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at hdw
    exact hdw.hasDerivAt (Icc_mem_nhds huT.1 huT.2)
  linear_combination -(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcx hcont_k hderiv
    (hcont_k1.intervalIntegrable_of_Icc hcx))

/-- Integration-by-parts expansion of `complexRLIntegral` for $f \in C^N([c, T])$ and
$\mathrm{Re}(\alpha) < 0$. -/
theorem complexRLIntegral_eq_sub_nat_add_sum (N : ℕ) {α : ℂ} {c x T : ℝ} {f : ℝ → ℂ}
    (hα : α.re < 0) (hcx : c ≤ x) (hxT : x ≤ T) (hcT : c < T)
    (hf : ContDiffOn ℝ N f (Icc c T)) :
    complexRLIntegral α c x f =
      complexRLIntegral (α - (N : ℂ)) c x (iteratedDerivWithin N f (Icc c T)) +
        ∑ j ∈ Finset.range N,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - α) / Complex.Gamma ((j : ℂ) + 1 - α)) *
            iteratedDerivWithin j f (Icc c T) c := by
  suffices ∀ k ≤ N,
      complexRLIntegral α c x f =
        complexRLIntegral (α - (k : ℂ)) c x (iteratedDerivWithin k f (Icc c T)) +
          ∑ j ∈ Finset.range k,
            (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - α) / Complex.Gamma ((j : ℂ) + 1 - α)) *
              iteratedDerivWithin j f (Icc c T) c from this N le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hαk : (α - (k : ℂ)).re < 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; simp; linarith
    have hcont_k1 := (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hcT)).mono (Icc_subset_Icc_right hxT)
    have hcongr : complexRLIntegral (α - (k : ℂ)) c x (iteratedDerivWithin k f (Icc c T)) =
        complexRLIntegral (α - (k : ℂ)) c x
          (fun y ↦ iteratedDerivWithin k f (Icc c T) c +
            ∫ u : ℝ in c..y, iteratedDerivWithin (k + 1) f (Icc c T) u) :=
      complexRLIntegral_congr_Icc hcx fun y hy ↦
        contDiffOn_iteratedDerivWithin_ftc hk hy.1 (hy.2.trans hxT) hcT hf
    have hcont_int : ContinuousOn
        (fun y ↦ ∫ u : ℝ in c..y, iteratedDerivWithin (k + 1) f (Icc c T) u) (Icc c x) := by
      simpa only [complexRLIntegral_neg_one] using
        continuousOn_complexRLIntegral (ν := -1) (by norm_num) hcont_k1
    rw [ih (Nat.le_of_succ_le hk), hcongr,
      complexRLIntegral_add
        (intervalIntegrable_cpow_mul_of_continuousOn hαk hcx continuousOn_const)
        (intervalIntegrable_cpow_mul_of_continuousOn hαk hcx hcont_int),
      complexRLIntegral_const hαk hcx,
      complexRLIntegral_comp_integral hαk hcx hcont_k1,
      Finset.sum_range_succ, show α - (k : ℂ) - 1 = α - ((k + 1 : ℕ) : ℂ) by push_cast; ring,
      show -(α - (k : ℂ)) = (k : ℂ) - α by ring,
      show 1 - (α - (k : ℂ)) = (k : ℂ) + 1 - α by ring]; ring

private lemma contDiffAt_ofReal_sub_cpow (k : ℕ) (z : ℂ) {c x : ℝ} (hcx : c < x) :
    ContDiffAt ℝ k (fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ z) x := by
  have hslit : ((x - c : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hcx)
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ z) Complex.slitPlane :=
    fun w hw ↦ ((hasDerivAt_id w).cpow_const hw).differentiableAt.differentiableWithinAt
  exact ((hd.analyticOnNhd Complex.isOpen_slitPlane _ hslit).contDiffAt (n := k) |>.restrict_scalars
    ℝ).comp x (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))

private lemma contDiffOn_iteratedDerivWithin_step {k : ℕ} {s : Set ℝ} {f : ℝ → ℂ}
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (iteratedDerivWithin 1 f s) s := by
  rw [iteratedDerivWithin_one]
  exact ((contDiffOn_succ_iff_derivWithin hs).mp (by simpa [Nat.cast_add] using hf)).2.2

private lemma iteratedDerivWithin_iteratedDerivWithin (n k : ℕ) (s : Set ℝ) (f : ℝ → ℂ) :
    iteratedDerivWithin k (iteratedDerivWithin n f s) s = iteratedDerivWithin (n + k) f s := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDerivWithin_succ, ih, ← iteratedDerivWithin_succ, Nat.add_assoc]

private lemma hasDerivAt_complexRLIntegral_of_contDiffOn {α : ℂ} {c x T : ℝ} {f : ℝ → ℂ}
    (hα : α.re < 0) (hx : x ∈ Ioo c T) (hf : ContDiffOn ℝ 1 f (Icc c T)) :
    HasDerivAt (fun y : ℝ ↦ complexRLIntegral α c y f)
      ((((x - c : ℝ) : ℂ) ^ (-α - 1) / Complex.Gamma (-α)) * f c +
        complexRLIntegral α c x (iteratedDerivWithin 1 f (Icc c T))) x := by
  have hcT : c < T := hx.1.trans hx.2
  have hcont1 := hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hcT)
  have hcont_rl := continuousOn_complexRLIntegral hα hcont1
  have hev : (fun y : ℝ ↦ complexRLIntegral α c y f) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (((y - c : ℝ) : ℂ) ^ (-α) / Complex.Gamma (1 - α)) * f c +
        ∫ u : ℝ in c..y, complexRLIntegral α c u (iteratedDerivWithin 1 f (Icc c T)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have h := complexRLIntegral_eq_sub_nat_add_sum 1 hα hy.1.le hy.2.le hcT hf
    simp only [Nat.cast_one, Finset.sum_range_one, Nat.cast_zero, zero_sub, zero_add,
      iteratedDerivWithin_zero] at h
    rw [h, ← integral_complexRLIntegral hα hy.1.le
      (hcont1.mono (Icc_subset_Icc_right hy.2.le)), add_comm]
  have hd_pow : HasDerivAt (fun y : ℝ ↦ (((y - c : ℝ) : ℂ) ^ (-α) / Complex.Gamma (1 - α)) * f c)
      ((((x - c : ℝ) : ℂ) ^ (-α - 1) / Complex.Gamma (-α)) * f c) x := by
    refine (((hasDerivAt_ofReal_sub_cpow (-α) hx.1).div_const _).mul_const (f c)).congr_deriv ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, show 1 - α = -α + 1 by ring,
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-α)]; ring
  have hd_int := intervalIntegral.integral_hasDerivAt_right
    ((hcont_rl.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hcont_rl.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcont_rl.continuousAt (Icc_mem_nhds hx.1 hx.2))
  exact (hd_pow.add hd_int).congr_of_eventuallyEq hev

private lemma contDiffAt_complexRLIntegral_of_contDiffOn (m : ℕ) {α : ℂ} {c x T : ℝ} {f : ℝ → ℂ}
    (hα : α.re < 0) (hx : x ∈ Ioo c T) (hf : ContDiffOn ℝ m f (Icc c T)) :
    ContDiffAt ℝ m (fun y : ℝ ↦ complexRLIntegral α c y f) x := by
  induction m generalizing f x with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨Icc c T, Icc_mem_nhds hx.1 hx.2, continuousOn_complexRLIntegral hα hf.continuousOn⟩
  | succ m ih =>
    have hud : UniqueDiffOn ℝ (Icc c T) := uniqueDiffOn_Icc (hx.1.trans hx.2)
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffAt_succ_iff_hasFDerivAt]
    have hf1 : ContDiffOn ℝ 1 f (Icc c T) := hf.of_le (by exact_mod_cast Nat.succ_pos m)
    refine ⟨fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((((z - c : ℝ) : ℂ) ^ (-α - 1) / Complex.Gamma (-α)) * f c +
          complexRLIntegral α c z (iteratedDerivWithin 1 f (Icc c T))),
      ⟨Ioo c T, Ioo_mem_nhds hx.1 hx.2, fun z hz ↦
        (hasDerivAt_complexRLIntegral_of_contDiffOn hα hz hf1).hasFDerivAt⟩, ?_⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp x
      ((((contDiffAt_ofReal_sub_cpow m (-α - 1) hx.1).div_const _).mul contDiffAt_const).add
        (ih hx (contDiffOn_iteratedDerivWithin_step hud hf)))

private lemma iteratedDeriv_complexRLIntegral_of_contDiffOn (k : ℕ) {α : ℂ} {c x T : ℝ}
    {f : ℝ → ℂ} (hα : α.re < 0) (hx : x ∈ Ioo c T) (hf : ContDiffOn ℝ k f (Icc c T)) :
    iteratedDeriv k (fun y : ℝ ↦ complexRLIntegral α c y f) x =
      complexRLIntegral α c x (iteratedDerivWithin k f (Icc c T)) +
        ∑ j ∈ Finset.range k,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - α - (k : ℂ)) /
            Complex.Gamma ((j : ℂ) + 1 - α - (k : ℂ))) *
            iteratedDerivWithin j f (Icc c T) c := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hud : UniqueDiffOn ℝ (Icc c T) := uniqueDiffOn_Icc (hx.1.trans hx.2)
    have hf1 : ContDiffOn ℝ 1 f (Icc c T) := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hf_d1 := contDiffOn_iteratedDerivWithin_step hud hf
    rw [iteratedDeriv_succ']
    have hev : deriv (fun y : ℝ ↦ complexRLIntegral α c y f) =ᶠ[𝓝 x]
        (f c • fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ (-α - 1) / Complex.Gamma (-α - 1 + 1)) +
          fun y : ℝ ↦ complexRLIntegral α c y (iteratedDerivWithin 1 f (Icc c T)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [(hasDerivAt_complexRLIntegral_of_contDiffOn hα hy hf1).deriv, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, sub_add_cancel, mul_comm (f c)]
    have hcd1 : ContDiffAt ℝ k
        (f c • fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ (-α - 1) / Complex.Gamma (-α - 1 + 1)) x :=
      ((contDiffAt_ofReal_sub_cpow k (-α - 1) hx.1).div_const _).const_smul (f c)
    rw [hev.iteratedDeriv_eq k,
      iteratedDeriv_add hcd1 (contDiffAt_complexRLIntegral_of_contDiffOn k hα hx hf_d1),
      iteratedDeriv_const_smul_field (f c), iteratedDeriv_sub_cpow_div_Gamma k (-α - 1) hx.1,
      ih hf_d1, Finset.sum_range_succ']
    have hshift : ∀ j : ℕ, iteratedDerivWithin j (iteratedDerivWithin 1 f (Icc c T)) (Icc c T) =
        iteratedDerivWithin (j + 1) f (Icc c T) := fun j ↦ by
      rw [iteratedDerivWithin_iteratedDerivWithin, Nat.add_comm]
    simp_rw [hshift, iteratedDerivWithin_zero, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero]
    have hterm0 : f c * (((x - c : ℝ) : ℂ) ^ (-α - 1 - (k : ℂ)) /
          Complex.Gamma (-α - 1 - (k : ℂ) + 1)) =
        (((x - c : ℝ) : ℂ) ^ (0 - α - ((k : ℂ) + 1)) /
          Complex.Gamma (0 + 1 - α - ((k : ℂ) + 1))) * f c := by
      rw [mul_comm (f c)]; congr 2 <;> [congr 1; congr 1] <;> ring
    have hsum : ∑ j ∈ Finset.range k,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - α - (k : ℂ)) /
            Complex.Gamma ((j : ℂ) + 1 - α - (k : ℂ))) *
            iteratedDerivWithin (j + 1) f (Icc c T) c =
        ∑ j ∈ Finset.range k,
          (((x - c : ℝ) : ℂ) ^ (((j : ℂ) + 1) - α - ((k : ℂ) + 1)) /
            Complex.Gamma (((j : ℂ) + 1) + 1 - α - ((k : ℂ) + 1))) *
            iteratedDerivWithin (j + 1) f (Icc c T) c :=
      Finset.sum_congr rfl fun j _ ↦ by congr 2 <;> [congr 1; congr 1] <;> ring
    rw [hterm0, hsum]; ring

/-- Unified integration-by-parts representation of `complexRLDifferintegral` across both
$\mathrm{Re}(\nu) < 0$ and $0 \le \mathrm{Re}(\nu) < N$: for $N \in \mathbb{N}$,
$x \in (c, T)$, and $f \in C^N([c, T])$,
$D_{c+}^\nu f(x) = D_{c+}^{\nu - N}(f^{(N)})(x) +
\sum_{j=0}^{N-1} \frac{(x - c)^{j - \nu}}{\Gamma(j + 1 - \nu)} f^{(j)}(c)$. -/
theorem complexRLDifferintegral_eq_sub_nat_add_sum (N : ℕ) {ν : ℂ} {c x T : ℝ} {f : ℝ → ℂ}
    (hν : ν.re < (N : ℝ)) (hx : x ∈ Ioo c T) (hf : ContDiffOn ℝ N f (Icc c T)) :
    complexRLDifferintegral ν c x f =
      complexRLIntegral (ν - (N : ℂ)) c x (iteratedDerivWithin N f (Icc c T)) +
        ∑ j ∈ Finset.range N,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - ν) / Complex.Gamma ((j : ℂ) + 1 - ν)) *
            iteratedDerivWithin j f (Icc c T) c := by
  have hcT : c < T := hx.1.trans hx.2
  by_cases hν_lt : ν.re < 0
  · rw [complexRLDifferintegral_of_re_lt_zero hν_lt]
    exact complexRLIntegral_eq_sub_nat_add_sum N hν_lt hx.1.le hx.2.le hcT hf
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν_lt
    set n : ℕ := ⌊ν.re⌋₊ + 1
    have hn_le : n ≤ N := by
      have hfl : ⌊ν.re⌋₊ < N := (Nat.floor_lt hν0).mpr hν; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn_le
    have hα : (ν - (n : ℂ)).re < 0 := sub_floor_add_one_re_lt_zero ν
    have hud : UniqueDiffOn ℝ (Icc c T) := uniqueDiffOn_Icc hcT
    have hfn : ContDiffOn ℝ n f (Icc c T) := hf.of_le (by exact_mod_cast Nat.le_add_right n m)
    have hfm : ContDiffOn ℝ m (iteratedDerivWithin n f (Icc c T)) (Icc c T) := by
      have haux : ∀ k : ℕ, ∀ {g : ℝ → ℂ}, ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) g (Icc c T) →
          ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDerivWithin k g (Icc c T)) (Icc c T) := by
        intro k
        induction k with
        | zero => intro g hg; simpa using hg
        | succ k ihk =>
          intro g hg
          have hstep := ihk (contDiffOn_iteratedDerivWithin_step hud
            (by simpa [Nat.succ_add] using hg))
          rwa [iteratedDerivWithin_iteratedDerivWithin, Nat.add_comm] at hstep
      exact haux n hf
    rw [complexRLDifferintegral_of_re_nonneg hν0,
      iteratedDeriv_complexRLIntegral_of_contDiffOn n hα hx hfn,
      complexRLIntegral_eq_sub_nat_add_sum m hα hx.1.le hx.2.le hcT hfm,
      Finset.sum_range_add _ n m]
    simp_rw [iteratedDerivWithin_iteratedDerivWithin,
      show ν - (n : ℂ) - (m : ℂ) = ν - ((n + m : ℕ) : ℂ) by push_cast; ring]
    have hs1 : ∑ j ∈ Finset.range n,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - (ν - (n : ℂ)) - (n : ℂ)) /
            Complex.Gamma ((j : ℂ) + 1 - (ν - (n : ℂ)) - (n : ℂ))) *
            iteratedDerivWithin j f (Icc c T) c =
        ∑ j ∈ Finset.range n,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - ν) / Complex.Gamma ((j : ℂ) + 1 - ν)) *
            iteratedDerivWithin j f (Icc c T) c :=
      Finset.sum_congr rfl fun j _ ↦ by congr 2 <;> [congr 1; congr 1] <;> ring
    have hs2 : ∑ j ∈ Finset.range m,
          (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - (ν - (n : ℂ))) /
            Complex.Gamma ((j : ℂ) + 1 - (ν - (n : ℂ)))) *
            iteratedDerivWithin (n + j) f (Icc c T) c =
        ∑ j ∈ Finset.range m,
          (((x - c : ℝ) : ℂ) ^ (((n + j : ℕ) : ℂ) - ν) /
            Complex.Gamma (((n + j : ℕ) : ℂ) + 1 - ν)) *
            iteratedDerivWithin (n + j) f (Icc c T) c :=
      Finset.sum_congr rfl fun j _ ↦ by congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
    rw [hs1, hs2]; ring

/-- Analyticity of $\nu \mapsto D_{c+}^\nu f(x)$ across $\mathrm{Re}(\nu) = 0$: for
$N \in \mathbb{N}$, $x \in (c, T)$, and $f \in C^N([c, T])$, $\nu \mapsto D_{c+}^\nu f(x)$ is
`AnalyticOnNhd ℂ` on $\{\nu \in \mathbb{C} \mid \mathrm{Re}(\nu) < N\}$. -/
theorem analyticOnNhd_complexRLDifferintegral_order (N : ℕ) {c x T : ℝ} {f : ℝ → ℂ}
    (hx : x ∈ Ioo c T) (hf : ContDiffOn ℝ N f (Icc c T)) :
    AnalyticOnNhd ℂ (fun ν : ℂ ↦ complexRLDifferintegral ν c x f)
      {ν : ℂ | ν.re < (N : ℝ)} := by
  have hcT : c < T := hx.1.trans hx.2
  have hopen : IsOpen {ν : ℂ | ν.re < (N : ℝ)} := isOpen_lt Complex.continuous_re continuous_const
  have hcontN := (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hcT)).mono
    (Icc_subset_Icc_right hx.2.le)
  have h1 : AnalyticOnNhd ℂ
      (fun ν : ℂ ↦ complexRLIntegral (ν - (N : ℂ)) c x (iteratedDerivWithin N f (Icc c T)))
      {ν : ℂ | ν.re < (N : ℝ)} := fun ν (hν : ν.re < (N : ℝ)) ↦ by
    have hmem : ν - (N : ℂ) ∈ {w : ℂ | w.re < 0} := by
      simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.natCast_re]; linarith
    exact AnalyticAt.comp (g := fun w : ℂ ↦ complexRLIntegral w c x
        (iteratedDerivWithin N f (Icc c T))) (f := fun w : ℂ ↦ w - (N : ℂ))
      (analyticOnNhd_complexRLIntegral_order hx.1.le hcontN (ν - (N : ℂ)) hmem)
      (analyticAt_id.sub analyticAt_const)
  have hxc_ne : ((x - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.1).ne'
  have h2 : AnalyticOnNhd ℂ
      (fun ν : ℂ ↦ ∑ j ∈ Finset.range N,
        (((x - c : ℝ) : ℂ) ^ ((j : ℂ) - ν) / Complex.Gamma ((j : ℂ) + 1 - ν)) *
          iteratedDerivWithin j f (Icc c T) c) {ν : ℂ | ν.re < (N : ℝ)} := by
    refine Finset.analyticOnNhd_fun_sum (Finset.range N) fun j _ ↦ ?_
    have hpow : AnalyticOnNhd ℂ (fun ν : ℂ ↦ ((x - c : ℝ) : ℂ) ^ ((j : ℂ) - ν)) Set.univ :=
      (Differentiable.differentiableOn fun ν ↦
        ((hasDerivAt_id ν).const_sub (j : ℂ) |>.const_cpow
          (Or.inl hxc_ne)).differentiableAt).analyticOnNhd isOpen_univ
    have hgam : AnalyticOnNhd ℂ (fun ν : ℂ ↦ (Complex.Gamma ((j : ℂ) + 1 - ν))⁻¹) Set.univ :=
      ((Complex.differentiable_one_div_Gamma.comp
        (differentiable_const _ |>.sub differentiable_id)).differentiableOn).analyticOnNhd
        isOpen_univ
    refine (((hpow.mul hgam).mul analyticOnNhd_const).mono (subset_univ _)).congr hopen
      fun ν _ ↦ by rw [div_eq_mul_inv]
  exact (h1.add h2).congr hopen fun ν hν ↦
    (complexRLDifferintegral_eq_sub_nat_add_sum N hν hx hf).symm

/-- Uniqueness of analytic continuation in $\nu$ across $\mathrm{Re}(\nu) = 0$: any function
analytic on $\{\nu \in \mathbb{C} \mid \mathrm{Re}(\nu) < N\}$ ($N \ge 1$) agreeing with
`complexRLIntegral ν c x f` on $\{\mathrm{Re}(\nu) < 0\}$ coincides with
`complexRLDifferintegral ν c x f` throughout $\{\mathrm{Re}(\nu) < N\}$. -/
theorem eq_complexRLDifferintegral_of_analyticOnNhd_order
    {N : ℕ} (hN : 1 ≤ N) {c x T : ℝ} {f : ℝ → ℂ} {G : ℂ → ℂ}
    (hx : x ∈ Ioo c T) (hf : ContDiffOn ℝ N f (Icc c T))
    (hG : AnalyticOnNhd ℂ G {ν : ℂ | ν.re < (N : ℝ)})
    (h_int : ∀ ν : ℂ, ν.re < 0 → G ν = complexRLIntegral ν c x f) :
    ∀ ν : ℂ, ν.re < (N : ℝ) → G ν = complexRLDifferintegral ν c x f := by
  intro ν hν
  let U : Set ℂ := {w : ℂ | w.re < (N : ℝ)}
  have hconv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hsum ↦ by
    simp only [U, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
    rw [show (a₁ • z₁ + a₂ • z₂).re = a₁ * z₁.re + a₂ * z₂.re by simp]
    rcases ha₁.eq_or_lt with rfl | ha₁_pos
    · rw [show a₂ = 1 by linarith]; linarith
    · nlinarith
  have hmem : (-1 : ℂ) ∈ U := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [U, Set.mem_ofPred_eq, Complex.neg_re, Complex.one_re]; linarith
  have hev : G =ᶠ[𝓝 (-1 : ℂ)] fun w : ℂ ↦ complexRLDifferintegral w c x f := by
    have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hopen.mem_nhds (by norm_num : (-1 : ℂ).re < 0)] with w hw
    rw [h_int w hw, complexRLDifferintegral_of_re_lt_zero hw]
  exact hG.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_complexRLDifferintegral_order N hx hf) hconv.isPreconnected hmem hev hν

/-- Separation witness: for every non-natural $\nu \in \mathbb{C}$ with $\mathrm{Re}(\nu) \ge 0$
and $c < x$, Riemann–Liouville and Caputo derivatives differ on the constant function $f \equiv 1$.
-/
theorem exists_complexRLDifferintegral_ne_complexCaputoDeriv
    {ν : ℂ} (hν : 0 ≤ ν.re) (hnot_nat : ∀ n : ℕ, ν ≠ (n : ℂ)) {c x : ℝ} (hcx : c < x) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
      complexRLDifferintegral ν c x f ≠ complexCaputoDifferintegral ν c x f := by
  refine ⟨fun _ ↦ 1, contDiff_const, ?_⟩
  rw [complexCaputoDifferintegral_of_re_nonneg hν, complexCaputoDeriv_const,
    show (fun _ : ℝ ↦ (1 : ℂ)) = fun y : ℝ ↦ ((y - c : ℝ) : ℂ) ^ (0 : ℂ) from
      funext fun _ ↦ by simp,
    complexRLDifferintegral_sub_cpow ν (by norm_num) hcx]
  simp only [zero_add, Complex.Gamma_one, zero_sub]
  have hxc_ne : ((x - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hcx).ne'
  have hpow_ne : ((x - c : ℝ) : ℂ) ^ (-ν) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hxc_ne]; exact Complex.exp_ne_zero _
  have hgam_ne : Complex.Gamma (-ν + 1) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦
    hnot_nat (m + 1) (by push_cast; linear_combination -hm)
  exact mul_ne_zero (div_ne_zero one_ne_zero hgam_ne) hpow_ne

/-- Non-semigroup witness for fractional derivatives: at $\mu = \nu = 1/2$, $c = 0$, $x = 1$, on
$f(u) = (u - 0)^{-1/2}$, $D_{0+}^{1/2}(D_{0+}^{1/2} f)(1) = 0 \ne -1/2 = D_{0+}^1 f(1)$. -/
theorem complexRLDifferintegral_half_comp_half_ne_one :
    complexRLDifferintegral (1 / 2 : ℂ) 0 1
        (fun y ↦ complexRLDifferintegral (1 / 2 : ℂ) 0 y
          (fun u : ℝ ↦ ((u - 0 : ℝ) : ℂ) ^ (-1 / 2 : ℂ))) ≠
      complexRLDifferintegral ((1 / 2 : ℂ) + (1 / 2 : ℂ)) 0 1
        (fun u : ℝ ↦ ((u - 0 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) := by
  let f : ℝ → ℂ := fun u ↦ ((u - 0 : ℝ) : ℂ) ^ (-1 / 2 : ℂ)
  have hfloor : ⌊(1 / 2 : ℂ).re⌋₊ = 0 := by
    rw [show (1 / 2 : ℂ).re = 1 / 2 by norm_num, Nat.floor_eq_zero]; norm_num
  have hinner : ∀ y : ℝ, 0 < y → complexRLDifferintegral (1 / 2 : ℂ) 0 y f = 0 := fun y hy ↦ by
    rw [complexRLDifferintegral_of_re_nonneg (by norm_num), hfloor]
    have hev : (fun z : ℝ ↦ complexRLIntegral ((1 / 2 : ℂ) - ((0 + 1 : ℕ) : ℂ)) 0 z f) =ᶠ[𝓝 y]
        fun _ ↦ Complex.Gamma (-1 / 2 + 1) / Complex.Gamma (0 + 1) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      rw [show (1 / 2 : ℂ) - ((0 + 1 : ℕ) : ℂ) = -1 / 2 by push_cast; ring,
        complexRLIntegral_sub_cpow (by norm_num) (by norm_num) hz,
        show (-1 / 2 : ℂ) - (-1 / 2 : ℂ) = 0 by ring, Complex.cpow_zero, mul_one]
    rw [hev.iteratedDeriv_eq, zero_add, iteratedDeriv_one, deriv_const]
  have hlhs : complexRLDifferintegral (1 / 2 : ℂ) 0 1
      (fun y ↦ complexRLDifferintegral (1 / 2 : ℂ) 0 y f) = 0 := by
    rw [complexRLDifferintegral_of_re_nonneg (by norm_num), hfloor]
    have hev : (fun z : ℝ ↦ complexRLIntegral ((1 / 2 : ℂ) - ((0 + 1 : ℕ) : ℂ)) 0 z
          (fun y ↦ complexRLDifferintegral (1 / 2 : ℂ) 0 y f)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with z hz
      rw [complexRLIntegral_congr_Ioo hz.le (g := 0) (fun y hy ↦ hinner y hy.1),
        complexRLIntegral_zero]
    rw [hev.iteratedDeriv_eq, zero_add, iteratedDeriv_one, deriv_const]
  have hrhs : complexRLDifferintegral ((1 / 2 : ℂ) + (1 / 2 : ℂ)) 0 1 f = -1 / 2 := by
    rw [show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num,
      complexRLDifferintegral_sub_cpow 1 (by norm_num) zero_lt_one]
    simp only [sub_zero, Complex.ofReal_one, Complex.one_cpow, mul_one]
    have hG_ne : Complex.Gamma (-1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
      have hre := congr_arg Complex.re hm
      have h1 : (-1 / 2 : ℂ).re = -1 / 2 := by norm_num
      have h2 : (-(m : ℂ)).re = -(m : ℝ) := by simp
      rw [h1, h2] at hre
      have hnat : 2 * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
      omega
    rw [show (-1 / 2 : ℂ) - 1 + 1 = -1 / 2 by ring, Complex.Gamma_add_one (-1 / 2) (by norm_num),
      mul_div_cancel_right₀ _ hG_ne]
  rw [hlhs, hrhs]; norm_num

end MeasureTheory
