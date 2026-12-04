module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Whole-Line Weyl–Riemann–Liouville Fractional Differintegrals and Semigroup Law

Develops the whole-line ($c = -\infty$) Weyl–Riemann–Liouville fractional integral,
differintegral, and Caputo derivative on $\mathbb{R}$, together with their basic algebraic and
translation symmetries, exponential eigenfunctions, Schwartz-space regularity and Caputo
coincidence, and whole-line semigroup composition law across complex orders $\nu \in \mathbb{C}$.

## Main declarations

- `MeasureTheory.weylComplexIntegral`, `MeasureTheory.weylComplexDifferintegral`,
  `MeasureTheory.weylComplexCaputoDeriv`, `MeasureTheory.weylComplexCaputoDifferintegral`,
  `MeasureTheory.WeylComplexIntegrableAt`: whole-line complex-order Weyl operators and
  integrability predicate.
- `MeasureTheory.weylComplexIntegral_eq_integral_Iio`,
  `MeasureTheory.weylComplexIntegral_comp_sub`, `MeasureTheory.weylComplexDifferintegral_comp_sub`,
  `MeasureTheory.weylComplexDifferintegral_cexp_mul`,
  `MeasureTheory.not_weylComplexIntegrableAt_const_one`: structural identities and witnesses.
- `SchwartzMap.weylComplexIntegrableAt`, `MeasureTheory.contDiff_weylComplexIntegral_schwartz`,
  `MeasureTheory.weylComplexDifferintegral_eq_caputo_schwartz`,
  `MeasureTheory.weylComplexDifferintegral_eq_caputoDifferintegral_schwartz`: Schwartz regularity
  and Riemann–Liouville/Caputo coincidence.
- `MeasureTheory.weylComplexIntegral_semigroup`,
  `MeasureTheory.weylComplexDifferintegral_comp_of_re_lt_zero`,
  `MeasureTheory.weylComplexDifferintegral_comp_schwartz`: whole-line semigroup composition.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace MeasureTheory

/-! ### Whole-Line Weyl Fractional Integral, Differintegral, and Caputo Operators -/

private lemma sub_floor_add_one_re_lt_zero (ν : ℂ) :
    (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)).re < 0 := by
  rw [Complex.sub_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
  linarith [Nat.lt_floor_add_one ν.re]

/-- Whole-line ($c = -\infty$) Weyl–Riemann–Liouville fractional integral of complex order
$\nu \in \mathbb{C}$:
$(D_+^\nu f)(x) = \Gamma(-\nu)^{-1} \int_0^\infty t^{-\nu - 1} f(x - t)\,\mathrm{d}t$. -/
noncomputable def weylComplexIntegral (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Complex.Gamma (-ν))⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * f (x - t)

lemma weylComplexIntegral_def (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexIntegral ν f x =
      (Complex.Gamma (-ν))⁻¹ * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * f (x - t) :=
  rfl

/-- Change-of-variables equivalence expressing `weylComplexIntegral` over $(-\infty, x)$:
$(D_+^\nu f)(x) = \Gamma(-\nu)^{-1} \int_{-\infty}^x (x - y)^{-\nu - 1} f(y)\,\mathrm{d}y$. -/
theorem weylComplexIntegral_eq_integral_Iio (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexIntegral ν f x =
      (Complex.Gamma (-ν))⁻¹ * ∫ y in Iio x, ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y := by
  rw [weylComplexIntegral_def]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
    ← integral_sub_left_eq_self (μ := volume)
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ (s : ℂ) ^ (-ν - 1) * f (x - s)) t) x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y < x
  · simp [hy, sub_pos.mpr hy]
  · simp [hy, show ¬ 0 < x - y by linarith]

/-- Whole-line ($c = -\infty$) Weyl–Riemann–Liouville fractional differintegral of arbitrary
complex order $\nu \in \mathbb{C}$: equals `weylComplexIntegral ν f x` for $\mathrm{Re}(\nu) < 0$,
and $\frac{\mathrm{d}^n}{\mathrm{d}x^n} (D_+^{\nu - n} f)(x)$ with
$n = \lfloor \mathrm{Re}(\nu) \rfloor_+ + 1$ for $\mathrm{Re}(\nu) \ge 0$. -/
noncomputable def weylComplexDifferintegral (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if ν.re < 0 then weylComplexIntegral ν f x
  else iteratedDeriv (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f) x

lemma weylComplexDifferintegral_def (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexDifferintegral ν f x =
      if ν.re < 0 then weylComplexIntegral ν f x
      else iteratedDeriv (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f) x :=
  rfl

@[simp, grind =]
lemma weylComplexDifferintegral_of_re_lt_zero {ν : ℂ} (hν : ν.re < 0) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexDifferintegral ν f x = weylComplexIntegral ν f x :=
  ite_eq_left hν

lemma weylComplexDifferintegral_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexDifferintegral ν f x =
      iteratedDeriv (⌊ν.re⌋₊ + 1) (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f) x :=
  ite_eq_right (not_lt.mpr hν)

/-- Whole-line ($c = -\infty$) Weyl–Caputo fractional derivative
$({}^C D_+^\nu f)(x) = (D_+^{\nu - n} f^{(n)})(x)$ with
$n = \lfloor \mathrm{Re}(\nu) \rfloor_+ + 1$. -/
noncomputable def weylComplexCaputoDeriv (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (iteratedDeriv (⌊ν.re⌋₊ + 1) f) x

lemma weylComplexCaputoDeriv_def (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexCaputoDeriv ν f x =
      weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (iteratedDeriv (⌊ν.re⌋₊ + 1) f) x :=
  rfl

/-- Unified whole-line ($c = -\infty$) Weyl–Caputo fractional differintegral: equals
`weylComplexIntegral ν f x` for $\mathrm{Re}(\nu) < 0$ and `weylComplexCaputoDeriv ν f x` for
$\mathrm{Re}(\nu) \ge 0$. -/
noncomputable def weylComplexCaputoDifferintegral (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if ν.re < 0 then weylComplexIntegral ν f x else weylComplexCaputoDeriv ν f x

lemma weylComplexCaputoDifferintegral_def (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexCaputoDifferintegral ν f x =
      if ν.re < 0 then weylComplexIntegral ν f x else weylComplexCaputoDeriv ν f x :=
  rfl

@[simp, grind =]
lemma weylComplexCaputoDifferintegral_of_re_lt_zero {ν : ℂ} (hν : ν.re < 0) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexCaputoDifferintegral ν f x = weylComplexIntegral ν f x :=
  ite_eq_left hν

lemma weylComplexCaputoDifferintegral_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexCaputoDifferintegral ν f x = weylComplexCaputoDeriv ν f x :=
  ite_eq_right (not_lt.mpr hν)

/-- Local integrability condition for the whole-line Weyl kernel at $x \in \mathbb{R}$:
integrability of $t \mapsto t^{-\nu - 1} f(x - t)$ on $(0, \infty)$ for $\mathrm{Re}(\nu) < 0$,
and of the shifted kernel with order $\nu - (\lfloor\mathrm{Re}(\nu)\rfloor_+ + 1)$ for
$\mathrm{Re}(\nu) \ge 0$. -/
def WeylComplexIntegrableAt (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) : Prop :=
  if ν.re < 0 then
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t)) (Ioi (0 : ℝ)) volume
  else
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-(ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) - 1) * f (x - t))
      (Ioi (0 : ℝ)) volume

lemma weylComplexIntegrableAt_def (ν : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    WeylComplexIntegrableAt ν f x ↔
      if ν.re < 0 then
        IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t)) (Ioi (0 : ℝ)) volume
      else
        IntegrableOn
          (fun t : ℝ ↦ (t : ℂ) ^ (-(ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) - 1) * f (x - t))
          (Ioi (0 : ℝ)) volume :=
  Iff.rfl

@[simp, grind =]
lemma weylComplexIntegrableAt_iff_of_re_lt_zero {ν : ℂ} (hν : ν.re < 0) (f : ℝ → ℂ) (x : ℝ) :
    WeylComplexIntegrableAt ν f x ↔
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t)) (Ioi (0 : ℝ)) volume := by
  rw [weylComplexIntegrableAt_def, ite_eq_left hν]

lemma weylComplexIntegrableAt_iff_of_re_nonneg {ν : ℂ} (hν : 0 ≤ ν.re) (f : ℝ → ℂ) (x : ℝ) :
    WeylComplexIntegrableAt ν f x ↔
      WeylComplexIntegrableAt (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f x := by
  rw [weylComplexIntegrableAt_def, ite_eq_right (not_lt.mpr hν),
    weylComplexIntegrableAt_iff_of_re_lt_zero (sub_floor_add_one_re_lt_zero ν)]

/-- Left-tail characterization of `WeylComplexIntegrableAt` when $\mathrm{Re}(\nu) < 0$:
integrability of $y \mapsto (x - y)^{-\nu - 1} f(y)$ on $(-\infty, x)$. -/
theorem weylComplexIntegrableAt_iff_integrableOn_Iio {ν : ℂ} (hν : ν.re < 0) (f : ℝ → ℂ)
    (x : ℝ) :
    WeylComplexIntegrableAt ν f x ↔
      IntegrableOn (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y) (Iio x) volume := by
  rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν, ← integrable_indicator_iff measurableSet_Ioi,
    ← integrable_indicator_iff measurableSet_Iio]
  have heq : (fun y : ℝ ↦
        (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t)) (x - y)) =
      (Iio x).indicator (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (-ν - 1) * f y) := by
    ext y
    by_cases hy : y < x
    · simp [hy, sub_pos.mpr hy]
    · simp [hy, show ¬ 0 < x - y by linarith]
  rw [← heq]
  exact ⟨fun h ↦ h.comp_sub_left x, fun h ↦ by simpa [sub_sub_cancel] using h.comp_sub_left x⟩

/-- Closure of `WeylComplexIntegrableAt` under left scalar multiplication. -/
lemma WeylComplexIntegrableAt.const_mul {ν : ℂ} {f : ℝ → ℂ} {x : ℝ}
    (hf : WeylComplexIntegrableAt ν f x) (c : ℂ) :
    WeylComplexIntegrableAt ν (fun y ↦ c * f y) x := by
  by_cases hν : ν.re < 0
  · rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν] at hf ⊢
    exact IntegrableOn.congr_fun (hf.const_mul c) (fun _ _ ↦ by ring) measurableSet_Ioi
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    rw [weylComplexIntegrableAt_iff_of_re_nonneg hν0,
      weylComplexIntegrableAt_iff_of_re_lt_zero (sub_floor_add_one_re_lt_zero ν)] at hf ⊢
    exact IntegrableOn.congr_fun (hf.const_mul c) (fun _ _ ↦ by ring) measurableSet_Ioi

/-! ### Linearity, Translation Invariance, and Exponential / Constant Witnesses -/

@[simp, grind =]
theorem weylComplexIntegral_zero (ν : ℂ) (x : ℝ) :
    weylComplexIntegral ν (fun _ ↦ (0 : ℂ)) x = 0 := by
  simp [weylComplexIntegral_def]

@[simp]
theorem weylComplexIntegral_smul (ν c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexIntegral ν (fun y ↦ c * f y) x = c * weylComplexIntegral ν f x := by
  rw [weylComplexIntegral_def, weylComplexIntegral_def,
    show (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * (c * f (x - t))) =
      fun t : ℝ ↦ c * ((t : ℂ) ^ (-ν - 1) * f (x - t)) by ext t; ring,
    integral_const_mul]
  ring

/-- Additivity of `weylComplexIntegral` under pointwise Weyl integrability. -/
theorem weylComplexIntegral_add {ν : ℂ} (hν : ν.re < 0) {f g : ℝ → ℂ} {x : ℝ}
    (hf : WeylComplexIntegrableAt ν f x) (hg : WeylComplexIntegrableAt ν g x) :
    weylComplexIntegral ν (fun y ↦ f y + g y) x =
      weylComplexIntegral ν f x + weylComplexIntegral ν g x := by
  rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν] at hf hg
  rw [weylComplexIntegral_def, weylComplexIntegral_def, weylComplexIntegral_def, ← mul_add,
    show (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * (f (x - t) + g (x - t))) =
      fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * f (x - t) + (t : ℂ) ^ (-ν - 1) * g (x - t) by ext t; ring,
    integral_add hf hg]

/-- Linearity of `weylComplexIntegral` for linear combinations $a f + b g$. -/
theorem weylComplexIntegral_linear_combination {ν : ℂ} (hν : ν.re < 0) (a b : ℂ) {f g : ℝ → ℂ}
    {x : ℝ} (hf : WeylComplexIntegrableAt ν f x) (hg : WeylComplexIntegrableAt ν g x) :
    weylComplexIntegral ν (fun y ↦ a * f y + b * g y) x =
      a * weylComplexIntegral ν f x + b * weylComplexIntegral ν g x := by
  rw [weylComplexIntegral_add hν (hf.const_mul a) (hg.const_mul b),
    weylComplexIntegral_smul, weylComplexIntegral_smul]

@[simp, grind =]
theorem weylComplexDifferintegral_zero (ν : ℂ) (x : ℝ) :
    weylComplexDifferintegral ν (fun _ ↦ (0 : ℂ)) x = 0 := by
  by_cases hν : ν.re < 0
  · rw [weylComplexDifferintegral_of_re_lt_zero hν, weylComplexIntegral_zero]
  · rw [weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      show weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (fun _ ↦ (0 : ℂ)) = fun _ ↦ 0 from
        funext fun y ↦ weylComplexIntegral_zero _ y,
      iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero _)]

@[simp]
theorem weylComplexDifferintegral_smul (ν c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylComplexDifferintegral ν (fun y ↦ c * f y) x = c * weylComplexDifferintegral ν f x := by
  by_cases hν : ν.re < 0
  · rw [weylComplexDifferintegral_of_re_lt_zero hν, weylComplexDifferintegral_of_re_lt_zero hν,
      weylComplexIntegral_smul]
  · rw [weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      show weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ c * f y) =
        fun y ↦ c * weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f y from
        funext fun y ↦ weylComplexIntegral_smul _ c f y,
      iteratedDeriv_const_mul_field]

/-- Additivity of `weylComplexDifferintegral` across all $\nu \in \mathbb{C}$. -/
theorem weylComplexDifferintegral_add {ν : ℂ} {f g : ℝ → ℂ} {x : ℝ}
    (hf_int : ∀ᶠ y in 𝓝 x, WeylComplexIntegrableAt ν f y)
    (hg_int : ∀ᶠ y in 𝓝 x, WeylComplexIntegrableAt ν g y)
    (hf_cd : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1 : ℕ)
      (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f) x)
    (hg_cd : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1 : ℕ)
      (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) g) x) :
    weylComplexDifferintegral ν (fun y ↦ f y + g y) x =
      weylComplexDifferintegral ν f x + weylComplexDifferintegral ν g x := by
  by_cases hν : ν.re < 0
  · rw [weylComplexDifferintegral_of_re_lt_zero hν, weylComplexDifferintegral_of_re_lt_zero hν,
      weylComplexDifferintegral_of_re_lt_zero hν]
    exact weylComplexIntegral_add hν hf_int.self_of_nhds hg_int.self_of_nhds
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    set n : ℕ := ⌊ν.re⌋₊ + 1
    rw [weylComplexDifferintegral_of_re_nonneg hν0, weylComplexDifferintegral_of_re_nonneg hν0,
      weylComplexDifferintegral_of_re_nonneg hν0]
    have hev : weylComplexIntegral (ν - (n : ℂ)) (fun y ↦ f y + g y) =ᶠ[𝓝 x]
        fun y ↦ weylComplexIntegral (ν - (n : ℂ)) f y + weylComplexIntegral (ν - (n : ℂ)) g y := by
      filter_upwards [hf_int, hg_int] with y hfy hgy
      exact weylComplexIntegral_add (sub_floor_add_one_re_lt_zero ν)
        ((weylComplexIntegrableAt_iff_of_re_nonneg hν0 f y).mp hfy)
        ((weylComplexIntegrableAt_iff_of_re_nonneg hν0 g y).mp hgy)
    rw [hev.iteratedDeriv_eq]
    exact iteratedDeriv_fun_add (hf_cd hν0) (hg_cd hν0)

/-- Linearity of `weylComplexDifferintegral` for linear combinations $a f + b g$. -/
theorem weylComplexDifferintegral_linear_combination {ν : ℂ} (a b : ℂ) {f g : ℝ → ℂ} {x : ℝ}
    (hf_int : ∀ᶠ y in 𝓝 x, WeylComplexIntegrableAt ν f y)
    (hg_int : ∀ᶠ y in 𝓝 x, WeylComplexIntegrableAt ν g y)
    (hf_cd : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1 : ℕ)
      (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f) x)
    (hg_cd : 0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1 : ℕ)
      (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) g) x) :
    weylComplexDifferintegral ν (fun y ↦ a * f y + b * g y) x =
      a * weylComplexDifferintegral ν f x + b * weylComplexDifferintegral ν g x := by
  have hsmul_cd : ∀ (c : ℂ) {h : ℝ → ℂ},
      (0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1 : ℕ)
        (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) h) x) →
      (0 ≤ ν.re → ContDiffAt ℝ (⌊ν.re⌋₊ + 1 : ℕ)
        (weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (fun z ↦ c * h z)) x) := by
    intro c h hh h0
    rw [show weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (fun z ↦ c * h z) =
      fun z ↦ c * weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) h z from
      funext fun z ↦ weylComplexIntegral_smul _ c h z]
    exact contDiffAt_const.mul (hh h0)
  rw [weylComplexDifferintegral_add (hf_int.mono fun _ h ↦ h.const_mul a)
      (hg_int.mono fun _ h ↦ h.const_mul b) (hsmul_cd a hf_cd) (hsmul_cd b hg_cd),
    weylComplexDifferintegral_smul, weylComplexDifferintegral_smul]

/-- Translation invariance of `weylComplexIntegral`:
$(D_+^\nu (f(\cdot - a)))(x) = (D_+^\nu f)(x - a)$. -/
@[simp]
theorem weylComplexIntegral_comp_sub (ν : ℂ) (f : ℝ → ℂ) (a x : ℝ) :
    weylComplexIntegral ν (fun y ↦ f (y - a)) x = weylComplexIntegral ν f (x - a) := by
  rw [weylComplexIntegral_def, weylComplexIntegral_def]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; congr 2; ring

/-- Translation invariance of `weylComplexDifferintegral`:
$(D_+^\nu (f(\cdot - a)))(x) = (D_+^\nu f)(x - a)$. -/
@[simp]
theorem weylComplexDifferintegral_comp_sub (ν : ℂ) (f : ℝ → ℂ) (a x : ℝ) :
    weylComplexDifferintegral ν (fun y ↦ f (y - a)) x = weylComplexDifferintegral ν f (x - a) := by
  by_cases hν : ν.re < 0
  · rw [weylComplexDifferintegral_of_re_lt_zero hν, weylComplexDifferintegral_of_re_lt_zero hν,
      weylComplexIntegral_comp_sub]
  · rw [weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      show weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) (fun y ↦ f (y - a)) =
        fun y ↦ weylComplexIntegral (ν - ((⌊ν.re⌋₊ + 1 : ℕ) : ℂ)) f (y - a) from
        funext fun y ↦ weylComplexIntegral_comp_sub _ f a y,
      iteratedDeriv_comp_sub_const]

/-- Positive witness: for $\mathrm{Re}(c) > 0$, $y \mapsto \mathrm{e}^{cy}$ satisfies
`WeylComplexIntegrableAt ν` at every $x \in \mathbb{R}$ and every order $\nu \in \mathbb{C}$. -/
theorem weylComplexIntegrableAt_cexp_mul (ν : ℂ) {c : ℂ} (hc : 0 < c.re) (x : ℝ) :
    WeylComplexIntegrableAt ν (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) x := by
  have haux : ∀ {α : ℂ}, α.re < 0 →
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-α - 1) * Complex.exp (c * ((x - t : ℝ) : ℂ)))
        (Ioi (0 : ℝ)) volume := fun {α} hα ↦ by
    refine IntegrableOn.congr_fun
      ((Complex.integrableOn_cexp_neg_mul_cpow_Ioi (μ := -α) (by simp [hα]) hc).const_mul
        (Complex.exp (c * (x : ℂ)))) (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_mul]
    ring
  by_cases hν : ν.re < 0
  · rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν]; exact haux hν
  · rw [weylComplexIntegrableAt_iff_of_re_nonneg (not_lt.mp hν),
      weylComplexIntegrableAt_iff_of_re_lt_zero (sub_floor_add_one_re_lt_zero ν)]
    exact haux (sub_floor_add_one_re_lt_zero ν)

/-- Exponential eigenfunction identity for `weylComplexIntegral`: for $\mathrm{Re}(\nu) < 0$ and
$\mathrm{Re}(c) > 0$, $D_+^\nu(\mathrm{e}^{c \cdot})(x) = c^\nu \mathrm{e}^{cx}$. -/
theorem weylComplexIntegral_cexp_mul {ν c : ℂ} (hν : ν.re < 0) (hc : 0 < c.re) (x : ℝ) :
    weylComplexIntegral ν (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) x =
      c ^ ν * Complex.exp (c * (x : ℂ)) := by
  have hmu : 0 < (-ν).re := by simp [hν]
  have hΓ : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hmu
  rw [weylComplexIntegral_def,
    show (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (c * ((x - t : ℝ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp (c * (x : ℂ)) * (Complex.exp (-c * (t : ℂ)) * (t : ℂ) ^ (-ν - 1)) by
      ext t; rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg, neg_mul]; ring,
    integral_const_mul, Complex.integral_cexp_neg_mul_cpow_Ioi hmu hc, neg_neg]
  field_simp [hΓ]

/-- Exponential eigenfunction identity for `weylComplexDifferintegral` across **all**
$\nu \in \mathbb{C}$: for $\mathrm{Re}(c) > 0$,
$D_+^\nu(\mathrm{e}^{c \cdot})(x) = c^\nu \mathrm{e}^{cx}$. -/
theorem weylComplexDifferintegral_cexp_mul (ν : ℂ) {c : ℂ} (hc : 0 < c.re) (x : ℝ) :
    weylComplexDifferintegral ν (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) x =
      c ^ ν * Complex.exp (c * (x : ℂ)) := by
  by_cases hν : ν.re < 0
  · rw [weylComplexDifferintegral_of_re_lt_zero hν]; exact weylComplexIntegral_cexp_mul hν hc x
  · set n : ℕ := ⌊ν.re⌋₊ + 1
    rw [weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      show weylComplexIntegral (ν - (n : ℂ)) (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) =
        fun y : ℝ ↦ c ^ (ν - (n : ℂ)) * Complex.exp (c * (y : ℂ)) from
        funext fun y ↦ weylComplexIntegral_cexp_mul (sub_floor_add_one_re_lt_zero ν) hc y,
      iteratedDeriv_const_mul_field]
    have hiter : ∀ (k : ℕ) (y : ℝ),
        iteratedDeriv k (fun z : ℝ ↦ Complex.exp (c * (z : ℂ))) y =
          c ^ k * Complex.exp (c * (y : ℂ)) := by
      intro k; induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y; rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field]
        have hd : HasDerivAt (fun z : ℝ ↦ Complex.exp (c * (z : ℂ)))
            (c * Complex.exp (c * (y : ℂ))) y := by
          simpa [mul_comm] using
            ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c).cexp
        rw [hd.deriv, pow_succ]; ring
    rw [hiter n x, ← mul_assoc, mul_comm (c ^ (ν - (n : ℂ))) (c ^ n), ← Complex.cpow_natCast c n,
      ← Complex.cpow_add _ _ (fun h ↦ by simp [h] at hc), add_sub_cancel]

/-- Negative witness: the constant function $1$ fails `WeylComplexIntegrableAt ν` at every
$x \in \mathbb{R}$ whenever $\mathrm{Re}(\nu) < 0$. -/
theorem not_weylComplexIntegrableAt_const_one {ν : ℂ} (hν : ν.re < 0) (x : ℝ) :
    ¬ WeylComplexIntegrableAt ν (fun _ ↦ (1 : ℂ)) x := by
  rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν]
  intro hint
  have hnorm : IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1)) (Ioi (1 : ℝ)) volume := by
    refine IntegrableOn.congr_fun ((hint.mono_set (Ioi_subset_Ioi zero_le_one)).norm)
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (mem_Ioi.mp ht))]; simp
  linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hnorm]

/-! ### Schwartz Decay, Smoothness, and Caputo Coincidence -/

private lemma rpow_le_poly_of_one_lt {t x p : ℝ} {k : ℕ} (ht : 1 < t) (hpk : p ≤ (k : ℝ)) :
    t ^ p ≤ (1 + ‖x‖) ^ k * (1 + ‖x - t‖) ^ k := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htk : t ^ p ≤ t ^ k := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht.le hpk
  have htri : t ≤ (1 + ‖x‖) * (1 + ‖x - t‖) := by
    have hxt : t - ‖x‖ ≤ ‖x - t‖ := by
      have h := norm_sub_norm_le t x; rwa [Real.norm_of_nonneg ht0.le, norm_sub_rev] at h
    nlinarith [norm_nonneg x, norm_nonneg (x - t)]
  exact htk.trans (by rw [← mul_pow]; exact pow_le_pow_left₀ ht0.le htri k)

private lemma integrable_one_add_norm_pow_mul_schwartz (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ k * ‖φ x‖) volume := by
  let S : ℝ := 2 ^ (k + 2) *
    ((Finset.Iic (k + 2, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hdom : Integrable (fun x : ℝ ↦ S * (1 + ‖x‖) ^ (-2 : ℝ)) volume :=
    (integrable_one_add_norm (by simp : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul S
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ (1 + ‖x‖) ^ k * ‖φ x‖) volume :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 + ‖x‖) ^ k).mul
      φ.continuous.norm).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hpos.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hpos 2)]
  have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 2, 0))
    le_rfl le_rfl φ x
  simp only [norm_iteratedFDeriv_zero] at hdec
  calc (1 + ‖x‖) ^ k * ‖φ x‖ * (1 + ‖x‖) ^ 2
      = (1 + ‖x‖) ^ (k + 2) * ‖φ x‖ := by rw [pow_add]; ring
    _ ≤ S := hdec

private lemma schwartz_weyl_tail_bound {ν : ℂ} (hν : ν.re < 0) (φ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1) * ‖φ (x - t)‖) (Ioi (0 : ℝ)) volume ∧
      (∫ t in Ioi (0 : ℝ), t ^ (-ν.re - 1) * ‖φ (x - t)‖) ≤
        C * (1 + ‖x‖) ^ ⌈max 0 (-ν.re - 1)⌉₊ := by
  let k : ℕ := ⌈max 0 (-ν.re - 1)⌉₊
  have hk_ge : -ν.re - 1 ≤ (k : ℝ) := (le_max_right 0 (-ν.re - 1)).trans (Nat.le_ceil _)
  have hI01 : IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1)) (Ioc (0 : ℝ) 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  let I₁ : ℝ := ∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1)
  let M_wt : ℝ := ∫ u : ℝ, (1 + ‖u‖) ^ k * ‖φ u‖
  have hS0I1_nn : 0 ≤ S₀ * I₁ :=
    mul_nonneg (apply_nonneg _ _)
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _)
  refine ⟨S₀ * I₁ + M_wt, add_nonneg hS0I1_nn (integral_nonneg fun _ ↦ by positivity), fun x ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-ν.re - 1) * ‖φ (x - t)‖) volume :=
    ((measurable_id.pow_const (-ν.re - 1)).mul
      (φ.continuous.norm.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  have h01_le : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖φ (x - t)‖ ≤ S₀ * t ^ (-ν.re - 1) :=
    fun t ht ↦ by
      rw [mul_comm S₀]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ (x - t))
        (Real.rpow_nonneg ht.1.le _)
  have h1_le : ∀ t ∈ Ioi (1 : ℝ),
      t ^ (-ν.re - 1) * ‖φ (x - t)‖ ≤ (1 + ‖x‖) ^ k * ((1 + ‖x - t‖) ^ k * ‖φ (x - t)‖) :=
    fun t (ht : 1 < t) ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rpow_le_poly_of_one_lt ht hk_ge) (norm_nonneg _)
  have h01 : IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1) * ‖φ (x - t)‖) (Ioc (0 : ℝ) 1) volume :=
    (hI01.const_mul S₀).mono' hm.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))]
      exact h01_le t ht)
  have hwt_int : Integrable (fun t : ℝ ↦ (1 + ‖x - t‖) ^ k * ‖φ (x - t)‖) volume :=
    (integrable_one_add_norm_pow_mul_schwartz k φ).comp_sub_left x
  have h1inf : IntegrableOn (fun t : ℝ ↦ t ^ (-ν.re - 1) * ‖φ (x - t)‖) (Ioi (1 : ℝ)) volume :=
    (hwt_int.const_mul ((1 + ‖x‖) ^ k)).integrableOn.mono' hm.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
        (norm_nonneg _))]
      exact h1_le t ht)
  refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h01.union h1inf, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (s := Ioc (0 : ℝ) 1) (t := Ioi (1 : ℝ))
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2) measurableSet_Ioi h01 h1inf]
  have hb01 : (∫ t in Ioc (0 : ℝ) 1, t ^ (-ν.re - 1) * ‖φ (x - t)‖) ≤ S₀ * I₁ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on h01 (hI01.const_mul S₀) measurableSet_Ioc h01_le
  have hb1 : (∫ t in Ioi (1 : ℝ), t ^ (-ν.re - 1) * ‖φ (x - t)‖) ≤ (1 + ‖x‖) ^ k * M_wt := by
    have hdom_eq : (∫ t : ℝ, (1 + ‖x‖) ^ k * ((1 + ‖x - t‖) ^ k * ‖φ (x - t)‖)) =
        (1 + ‖x‖) ^ k * M_wt := by
      rw [integral_const_mul]
      exact congrArg _ (integral_sub_left_eq_self (fun u : ℝ ↦ (1 + ‖u‖) ^ k * ‖φ u‖) volume x)
    rw [← hdom_eq]
    exact (setIntegral_mono_on h1inf (hwt_int.const_mul _).integrableOn measurableSet_Ioi
      h1_le).trans (setIntegral_le_integral (hwt_int.const_mul _)
        (Eventually.of_forall fun _ ↦ by positivity))
  have h1le : (1 : ℝ) ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  nlinarith

/-- Every Schwartz function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ satisfies
`WeylComplexIntegrableAt ν φ x` for all $\nu \in \mathbb{C}$ and $x \in \mathbb{R}$. -/
theorem _root_.SchwartzMap.weylComplexIntegrableAt (ν : ℂ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    WeylComplexIntegrableAt ν φ x := by
  have haux : ∀ {α : ℂ}, α.re < 0 →
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-α - 1) * φ (x - t)) (Ioi (0 : ℝ)) volume := by
    intro α hα
    obtain ⟨_, _, hbd⟩ := schwartz_weyl_tail_bound hα φ
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-α - 1) * φ (x - t))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((Complex.measurable_ofReal.pow_const (-α - 1)).mul
        (φ.continuous.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
    refine (hbd x).1.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  by_cases hν : ν.re < 0
  · rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν]; exact haux hν
  · rw [weylComplexIntegrableAt_iff_of_re_nonneg (not_lt.mp hν),
      weylComplexIntegrableAt_iff_of_re_lt_zero (sub_floor_add_one_re_lt_zero ν)]
    exact haux (sub_floor_add_one_re_lt_zero ν)

/-- Differentiation under the integral sign for `weylComplexIntegral` on Schwartz functions:
for $\mathrm{Re}(\nu) < 0$ and $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$\frac{\mathrm{d}}{\mathrm{d}x} (D_+^\nu \varphi)(x) = (D_+^\nu \varphi')(x)$. -/
theorem hasDerivAt_weylComplexIntegral_schwartz {ν : ℂ} (hν : ν.re < 0) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (weylComplexIntegral ν φ) (weylComplexIntegral ν (deriv (φ : ℝ → ℂ)) x) x := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ φ
  let k : ℕ := ⌈max 0 (-ν.re - 1)⌉₊
  have hk_ge : -ν.re - 1 ≤ (k : ℝ) := (le_max_right 0 (-ν.re - 1)).trans (Nat.le_ceil _)
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  let S₁ : ℝ := 2 ^ (k + 2) *
    ((Finset.Iic (k + 2, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) ψ
  let B : ℝ → ℝ := fun t ↦
    if t ≤ 1 then S₀ * t ^ (-ν.re - 1) else S₁ * (2 + ‖x‖) ^ (k + 2) * t ^ (-2 : ℝ)
  have hB_int : IntegrableOn B (Ioi (0 : ℝ)) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hI01 : IntegrableOn (fun t : ℝ ↦ S₀ * t ^ (-ν.re - 1)) (Ioc (0 : ℝ) 1) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul
          S₀
      exact hI01.congr_fun (fun t ht ↦ by simp [B, ht.2]) measurableSet_Ioc
    · exact IntegrableOn.congr_fun
        (((integrableOn_Ioi_rpow_iff zero_lt_one).mpr
          (by norm_num : (-2 : ℝ) < -1)).const_mul (S₁ * (2 + ‖x‖) ^ (k + 2)))
        (fun t ht ↦ by simp [B, not_le.mpr (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hderiv_int : HasDerivAt
      (fun y : ℝ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * φ (y - t))
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ν - 1) * deriv (φ : ℝ → ℂ) (x - t)) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (y t : ℝ) ↦ (t : ℂ) ^ (-ν - 1) * φ (y - t))
      (F' := fun (y t : ℝ) ↦ (t : ℂ) ^ (-ν - 1) * deriv (φ : ℝ → ℂ) (y - t))
      (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one) ?_
      ((weylComplexIntegrableAt_iff_of_re_lt_zero hν φ x).mp (φ.weylComplexIntegrableAt ν x))
      (((Complex.measurable_ofReal.pow_const (-ν - 1)).mul
        (ψ.continuous.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
      ?_ hB_int ?_).2
    · exact Eventually.of_forall fun y ↦
        (((Complex.measurable_ofReal.pow_const (-ν - 1)).mul
          (φ.continuous.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        show (-ν - 1).re = -ν.re - 1 by simp]
      change t ^ (-ν.re - 1) * ‖ψ (y - t)‖ ≤ B t
      by_cases ht1 : t ≤ 1
      · simp only [B, ite_eq_left ht1]; rw [mul_comm S₀]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ (y - t))
          (Real.rpow_nonneg ht.le _)
      · have hgt1 : 1 < t := not_le.mp ht1
        simp only [B, ite_eq_right ht1]
        have hyx : 1 + ‖y‖ ≤ 2 + ‖x‖ := by
          have hdist : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
          have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
          linarith
        have hpoly := (rpow_le_poly_of_one_lt (x := y) (p := -ν.re - 1 + 2) (k := k + 2) hgt1
          (by push_cast; linarith)).trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hyx (k + 2)) (by positivity))
        have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 2, 0))
          le_rfl le_rfl ψ (y - t)
        simp only [norm_iteratedFDeriv_zero] at hdec
        rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht 2)]
        calc t ^ (-ν.re - 1) * ‖ψ (y - t)‖ * t ^ (2 : ℝ)
            = t ^ (-ν.re - 1 + 2) * ‖ψ (y - t)‖ := by rw [Real.rpow_add ht]; ring
          _ ≤ ((2 + ‖x‖) ^ (k + 2) * (1 + ‖y - t‖) ^ (k + 2)) * ‖ψ (y - t)‖ :=
              mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
          _ = (2 + ‖x‖) ^ (k + 2) * ((1 + ‖y - t‖) ^ (k + 2) * ‖ψ (y - t)‖) := by ring
          _ ≤ (2 + ‖x‖) ^ (k + 2) * S₁ := mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = S₁ * (2 + ‖x‖) ^ (k + 2) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ y _
      have hd_φ : HasDerivAt (fun z : ℝ ↦ (φ : ℝ → ℂ) (z - t)) (deriv (φ : ℝ → ℂ) (y - t)) y := by
        simpa [Function.comp_def] using
          (φ.hasDerivAt (y - t)).scomp y ((hasDerivAt_id y).sub_const t)
      exact hd_φ.const_mul ((t : ℂ) ^ (-ν - 1))
  exact hderiv_int.const_mul (Complex.Gamma (-ν))⁻¹

/-- Iterated derivatives commute with `weylComplexIntegral` on Schwartz functions. -/
theorem iteratedDeriv_weylComplexIntegral_schwartz {ν : ℂ} (hν : ν.re < 0) (n : ℕ)
    (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    iteratedDeriv n (weylComplexIntegral ν φ) x =
      weylComplexIntegral ν (iteratedDeriv n (φ : ℝ → ℂ)) x := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    have hd : deriv (weylComplexIntegral ν φ) =
        weylComplexIntegral ν (SchwartzMap.derivCLM ℝ ℂ φ) :=
      funext fun y ↦ (hasDerivAt_weylComplexIntegral_schwartz hν φ y).deriv
    rw [iteratedDeriv_succ', hd, ih (SchwartzMap.derivCLM ℝ ℂ φ)]
    congr 1; ext y; exact congrFun (iteratedDeriv_succ' (n := n) (f := (φ : ℝ → ℂ))).symm y

/-- Smoothness of `weylComplexIntegral ν φ` on $\mathbb{R}$ for every $\mathrm{Re}(\nu) < 0$ and
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem contDiff_weylComplexIntegral_schwartz {ν : ℂ} (hν : ν.re < 0) (φ : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (weylComplexIntegral ν φ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing φ with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun x ↦
      (hasDerivAt_weylComplexIntegral_schwartz hν φ x).differentiableAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_weylComplexIntegral_schwartz hν φ x).differentiableAt,
      by simp, ?_⟩
    have hd : deriv (weylComplexIntegral ν φ) =
        weylComplexIntegral ν (SchwartzMap.derivCLM ℝ ℂ φ) :=
      funext fun y ↦ (hasDerivAt_weylComplexIntegral_schwartz hν φ y).deriv
    rw [hd]
    exact ih (SchwartzMap.derivCLM ℝ ℂ φ)

/-- Whole-line coincidence of `weylComplexDifferintegral` and `weylComplexCaputoDifferintegral` on
Schwartz functions for all $\nu \in \mathbb{C}$. -/
theorem weylComplexDifferintegral_eq_caputoDifferintegral_schwartz (ν : ℂ) (φ : 𝓢(ℝ, ℂ))
    (x : ℝ) :
    weylComplexDifferintegral ν φ x = weylComplexCaputoDifferintegral ν φ x := by
  by_cases hν : ν.re < 0
  · rw [weylComplexDifferintegral_of_re_lt_zero hν,
      weylComplexCaputoDifferintegral_of_re_lt_zero hν]
  · rw [weylComplexDifferintegral_of_re_nonneg (not_lt.mp hν),
      weylComplexCaputoDifferintegral_of_re_nonneg (not_lt.mp hν), weylComplexCaputoDeriv_def]
    exact iteratedDeriv_weylComplexIntegral_schwartz (sub_floor_add_one_re_lt_zero ν)
      (⌊ν.re⌋₊ + 1) φ x

/-! ### Whole-Line Semigroup Composition -/

private lemma integral_Ioo_cpow_mul_sub_cpow {μ ν : ℂ} (hμ : μ.re < 0) (hν : ν.re < 0) {u : ℝ}
    (hu : 0 < u) :
    (∫ t in Ioo (0 : ℝ) u, (t : ℂ) ^ (-ν - 1) * ((u - t : ℝ) : ℂ) ^ (-μ - 1)) =
      (u : ℂ) ^ (-(μ + ν) - 1) *
        (Complex.Gamma (-ν) * Complex.Gamma (-μ) / Complex.Gamma (-(μ + ν))) := by
  have h1 := Complex.betaIntegral_scaled (-ν) (-μ) hu
  rw [Complex.betaIntegral_eq_Gamma_mul_div (-ν) (-μ) (by simp [hν]) (by simp [hμ]),
    intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo,
    show -ν + -μ = -(μ + ν) by ring] at h1
  simpa only [Complex.ofReal_sub] using h1

private lemma lintegral_Ioo_rpow_mul_sub_rpow {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (t ^ (a - 1) * (u - t) ^ (b - 1))) =
      ENNReal.ofReal (u ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  have hint_r : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (u - t) ^ (b - 1))
      (Ioo (0 : ℝ) u) volume := by
    have hsplit : Ioo (0 : ℝ) u ⊆ Ioc (0 : ℝ) (u / 2) ∪ Ico (u / 2) u := fun t ht ↦ by
      rcases le_or_gt t (u / 2) with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h.le, ht.2⟩
    refine (IntegrableOn.union ?_ ?_).mono_set hsplit
    · have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioc (0 : ℝ) (u / 2)) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hu)).mpr (by linarith)
      have hc : ContinuousOn (fun t : ℝ ↦ (u - t) ^ (b - 1)) (Icc (0 : ℝ) (u / 2)) :=
        continuousOn_of_forall_continuousAt fun t ht ↦
          (Real.continuousAt_rpow_const (u - t) (b - 1) (Or.inl (by linarith [ht.2]))).comp
            (by fun_prop : ContinuousAt (u - ·) t)
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hu).le] at h1 ⊢
      exact h1.mul_continuousOn (by rwa [uIcc_of_le (half_pos hu).le])
    · have h2 : IntegrableOn (fun t : ℝ ↦ (u - t) ^ (b - 1)) (Ioo (u / 2) u) volume := by
        have h0 : IntegrableOn (fun s : ℝ ↦ s ^ (b - 1)) (Ioo (0 : ℝ) (u / 2)) volume :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hu)).mpr (by linarith)
        rw [← integrable_indicator_iff measurableSet_Ioo] at h0 ⊢
        refine (h0.comp_sub_left u).congr (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Ioo (u / 2) u
        · simp [ht, show u - t ∈ Ioo (0 : ℝ) (u / 2) from ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩]
        · simp [ht, show u - t ∉ Ioo (0 : ℝ) (u / 2) from
            fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩]
      have hc : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1)) (Icc (u / 2) u) :=
        continuousOn_of_forall_continuousAt fun t ht ↦
          Real.continuousAt_rpow_const t (a - 1) (Or.inl (by linarith [ht.1]))
      rw [integrableOn_Ico_iff_integrableOn_Ioo, ← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : u / 2 ≤ u)]
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : u / 2 ≤ u)] at h2
      exact h2.continuousOn_mul (by rwa [uIcc_of_le (by linarith : u / 2 ≤ u)])
  have hval : (∫ t in Ioo (0 : ℝ) u, t ^ (a - 1) * (u - t) ^ (b - 1)) =
      u ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
    apply Complex.ofReal_injective
    have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    change Complex.ofRealCLM _ = _
    rw [hcomm]
    have hsc := integral_Ioo_cpow_mul_sub_cpow (μ := -(b : ℂ)) (ν := -(a : ℂ))
      (by simp [hb]) (by simp [ha]) hu
    rw [neg_neg, neg_neg, show -(-(b : ℂ) + -(a : ℂ)) = ((a + b : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hsc
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.le, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, ← hsc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    change ((t ^ (a - 1) * (u - t) ^ (b - 1) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_pos.mpr ht.2).le]
    push_cast; rfl
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_r]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)

/-- Whole-line ($c = -\infty$) Weyl fractional integral semigroup law and integrability: for
$\mathrm{Re}(\mu) < 0$, $\mathrm{Re}(\nu) < 0$, measurable $f : \mathbb{R} \to \mathbb{C}$, and
`WeylComplexIntegrableAt (μ + ν) f x`, we have
`WeylComplexIntegrableAt ν (weylComplexIntegral μ f) x` and
$D_+^\nu(D_+^\mu f)(x) = D_+^{\mu + \nu} f(x)$. -/
theorem weylComplexIntegral_semigroup_and_integrable {μ ν : ℂ} (hμ : μ.re < 0) (hν : ν.re < 0)
    {f : ℝ → ℂ} (hf : Measurable f) {x : ℝ} (hint : WeylComplexIntegrableAt (μ + ν) f x) :
    WeylComplexIntegrableAt ν (weylComplexIntegral μ f) x ∧
      weylComplexIntegral ν (weylComplexIntegral μ f) x = weylComplexIntegral (μ + ν) f x := by
  have hμν : (μ + ν).re < 0 := by simp; linarith
  have hΓμ : Complex.Gamma (-μ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hμ])
  have hΓν : Complex.Gamma (-ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hν])
  have hint_u : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-(μ + ν) - 1) * f (x - u))
      (Ioi (0 : ℝ)) volume := (weylComplexIntegrableAt_iff_of_re_lt_zero hμν f x).mp hint
  let G : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ (-ν - 1) * ((p.2 : ℂ) ^ (-μ - 1) * f (x - p.1 - p.2))
  let H : ℝ × ℝ → ℂ := fun p ↦
    (Ioo (0 : ℝ) p.2).indicator
      (fun t ↦ (t : ℂ) ^ (-ν - 1) * (((p.2 - t : ℝ) : ℂ) ^ (-μ - 1) * f (x - p.2))) p.1
  let ρ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hG_meas : Measurable G :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const (-ν - 1)).mul
      (((Complex.measurable_ofReal.comp measurable_snd).pow_const (-μ - 1)).mul
        (hf.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))
  have hH_meas : Measurable H := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hbase : Measurable (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) ^ (-ν - 1) * (((p.2 - p.1 : ℝ) : ℂ) ^ (-μ - 1) * f (x - p.2))) :=
      ((Complex.measurable_ofReal.comp measurable_fst).pow_const (-ν - 1)).mul
        (((Complex.measurable_ofReal.comp (measurable_snd.sub measurable_fst)).pow_const
          (-μ - 1)).mul (hf.comp (measurable_const.sub measurable_snd)))
    have heq : H = {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) p.2}.indicator (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) ^ (-ν - 1) * (((p.2 - p.1 : ℝ) : ℂ) ^ (-μ - 1) * f (x - p.2))) := by
      ext p
      by_cases hp : p.1 ∈ Ioo (0 : ℝ) p.2
      · simp only [H, indicator_of_mem hp, indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 ∈ Ioo 0 q.2}
          from hp)]
      · simp only [H, indicator_of_notMem hp,
          indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 ∈ Ioo 0 q.2} from hp)]
    rw [heq]; exact hbase.indicator hset
  have hH_fin : ∫⁻ p : ℝ × ℝ, ‖H p‖ₑ ∂(ρ.prod ρ) < ⊤ := by
    rw [lintegral_prod_symm _ hH_meas.eNorm.aemeasurable]
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ t in Ioi (0 : ℝ), ‖H (t, u)‖ₑ) =
          ENNReal.ofReal (Real.Gamma (-ν.re) * Real.Gamma (-μ.re) / Real.Gamma (-(μ + ν).re)) *
            ‖(u : ℂ) ^ (-(μ + ν) - 1) * f (x - u)‖ₑ := fun u (hu : 0 < u) ↦ by
      have hcongr : (∫⁻ t in Ioi (0 : ℝ), ‖H (t, u)‖ₑ) =
          ∫⁻ t in Ioo (0 : ℝ) u,
            ENNReal.ofReal (t ^ (-ν.re - 1) * (u - t) ^ (-μ.re - 1)) * ‖f (x - u)‖ₑ := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t ↦ ?_
        by_cases htu : t ∈ Ioo (0 : ℝ) u
        · have ht0 : 0 < t := htu.1
          have hut : 0 < u - t := sub_pos.mpr htu.2
          simp only [H, htu, ht0, mem_Ioi, indicator_of_mem, ← ofReal_norm,
            norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
            Complex.norm_cpow_eq_rpow_re_of_pos hut, Complex.sub_re, Complex.neg_re,
            Complex.one_re, ← mul_assoc]
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht0.le _)
            (Real.rpow_nonneg hut.le _))]
        · by_cases ht0 : 0 < t <;> simp [H, htu, ht0]
      rw [hcongr, lintegral_mul_const _ (by measurability),
        lintegral_Ioo_rpow_mul_sub_rpow (by linarith : 0 < -ν.re) (by linarith : 0 < -μ.re) hu,
        show -ν.re + -μ.re = -(μ + ν).re by simp, mul_comm (u ^ _),
        ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
          (Real.Gamma_pos_of_pos (by simp; linarith)).le), mul_assoc]
      congr 1
      rw [← ofReal_norm, ← ofReal_norm, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hu, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
      simp [Complex.sub_re, Complex.neg_re]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul _ (by measurability)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_u.2
  have hshift_pt : ∀ {t s : ℝ}, 0 < t →
      (Ioi (0 : ℝ)).indicator (fun w ↦ G (t, w)) s =
        (Ioi (0 : ℝ)).indicator (fun w ↦ H (t, w)) (t + s) := fun {t s} ht ↦ by
    by_cases hs : 0 < s
    · simp [G, H, hs, add_pos ht hs, show t ∈ Ioo (0 : ℝ) (t + s) from ⟨ht, by linarith⟩, sub_sub]
    · by_cases hts : 0 < t + s <;>
        simp [H, hs, hts, show t ∉ Ioo (0 : ℝ) (t + s) from fun h ↦ hs (by linarith [h.2])]
  have hG_int : Integrable G (ρ.prod ρ) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hG_meas.eNorm.aemeasurable]
    have hslice : ∀ t ∈ Ioi (0 : ℝ),
        (∫⁻ s in Ioi (0 : ℝ), ‖G (t, s)‖ₑ) = ∫⁻ u in Ioi (0 : ℝ), ‖H (t, u)‖ₑ := fun t ht ↦ by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self (μ := volume)
          (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun w ↦ ‖H (t, w)‖ₑ) u) t]
      refine lintegral_congr fun s ↦ ?_
      have := congrArg (‖·‖ₑ) (hshift_pt (s := s) ht)
      by_cases hs : 0 < s <;> by_cases hts : 0 < t + s <;> simp_all
    rw [setLIntegral_congr_fun measurableSet_Ioi hslice,
      ← lintegral_prod _ hH_meas.eNorm.aemeasurable]
    exact hH_fin
  have hH_int : Integrable H (ρ.prod ρ) := ⟨hH_meas.aestronglyMeasurable, hH_fin⟩
  have hinner_eq : ∀ t ∈ Ioi (0 : ℝ),
      (∫ s in Ioi (0 : ℝ), G (t, s)) = ∫ u in Ioi (0 : ℝ), H (t, u) := fun t ht ↦ by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (μ := volume)
        (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun w ↦ H (t, w)) u) t]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ hshift_pt ht)
  refine ⟨?_, ?_⟩
  · rw [weylComplexIntegrableAt_iff_of_re_lt_zero hν]
    refine IntegrableOn.congr_fun (hG_int.integral_prod_left.const_mul (Complex.Gamma (-μ))⁻¹)
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [G]; rw [weylComplexIntegral_def, integral_const_mul]; ring
  · have hlhs : weylComplexIntegral ν (weylComplexIntegral μ f) x =
        (Complex.Gamma (-ν))⁻¹ * (Complex.Gamma (-μ))⁻¹ *
          ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (t, s) := by
      rw [weylComplexIntegral_def, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [G]; rw [weylComplexIntegral_def, integral_const_mul]; ring
    rw [hlhs, setIntegral_congr_fun measurableSet_Ioi hinner_eq,
      ← integral_prod H hH_int, integral_prod_symm H hH_int]
    have hswap_u : ∀ u ∈ Ioi (0 : ℝ),
        (∫ t in Ioi (0 : ℝ), H (t, u)) =
          (Complex.Gamma (-ν) * Complex.Gamma (-μ) / Complex.Gamma (-(μ + ν))) *
            ((u : ℂ) ^ (-(μ + ν) - 1) * f (x - u)) := fun u (hu : 0 < u) ↦ by
      have hcongr : (∫ t in Ioi (0 : ℝ), H (t, u)) =
          (∫ t in Ioo (0 : ℝ) u, (t : ℂ) ^ (-ν - 1) * ((u - t : ℝ) : ℂ) ^ (-μ - 1)) *
            f (x - u) := by
        rw [← integral_mul_const, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases htu : t ∈ Ioo (0 : ℝ) u
        · simp [H, htu, htu.1, mul_assoc]
        · by_cases ht0 : 0 < t <;> simp [H, htu, ht0]
      rw [hcongr, integral_Ioo_cpow_mul_sub_cpow hμ hν hu]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hswap_u, integral_const_mul,
      weylComplexIntegral_def]
    field_simp [hΓμ, hΓν]

/-- Whole-line ($c = -\infty$) fractional integral semigroup law: for $\mathrm{Re}(\mu) < 0$,
$\mathrm{Re}(\nu) < 0$, measurable $f : \mathbb{R} \to \mathbb{C}$, and
`WeylComplexIntegrableAt (μ + ν) f x`,
$D_+^\nu(D_+^\mu f)(x) = D_+^{\mu + \nu} f(x)$. -/
theorem weylComplexIntegral_semigroup {μ ν : ℂ} (hμ : μ.re < 0) (hν : ν.re < 0) {f : ℝ → ℂ}
    (hf : Measurable f) {x : ℝ} (hint : WeylComplexIntegrableAt (μ + ν) f x) :
    weylComplexIntegral ν (weylComplexIntegral μ f) x = weylComplexIntegral (μ + ν) f x :=
  (weylComplexIntegral_semigroup_and_integrable hμ hν hf hint).2

private lemma weylComplexIntegral_sub_one_sub {α : ℂ} (hα : α.re < 0) {f : ℝ → ℂ}
    (hf : Measurable f) {a y : ℝ} (hay : a ≤ y)
    (hwa : WeylComplexIntegrableAt (α - 1) f a) (hwy : WeylComplexIntegrableAt (α - 1) f y) :
    weylComplexIntegral (α - 1) f y - weylComplexIntegral (α - 1) f a =
      ∫ u in a..y, weylComplexIntegral α f u := by
  have hexp : α - 1 = α + (-1 : ℂ) := by ring
  have h1 : (-1 : ℂ).re < 0 := by norm_num
  have hsemi_a := weylComplexIntegral_semigroup hα h1 hf (hexp ▸ hwa)
  have hsemi_y := weylComplexIntegral_semigroup_and_integrable hα h1 hf (hexp ▸ hwy)
  rw [← hexp] at hsemi_a hsemi_y
  rw [← hsemi_a, ← hsemi_y.2, weylComplexIntegral_eq_integral_Iio,
    weylComplexIntegral_eq_integral_Iio]
  have hΓ1 : (Complex.Gamma (-(-1 : ℂ)))⁻¹ = 1 := by simp [Complex.Gamma_one]
  have hp0 : -(-1 : ℂ) - 1 = 0 := by ring
  simp only [hΓ1, hp0, Complex.cpow_zero, one_mul]
  have hint_y : IntegrableOn (weylComplexIntegral α f) (Iio y) volume :=
    ((weylComplexIntegrableAt_iff_integrableOn_Iio h1 _ y).mp hsemi_y.1).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Iio
  have hunion : Iio y = Iio a ∪ Ico a y := (Iio_union_Ico_eq_Iio hay).symm
  rw [hunion, setIntegral_union (s := Iio a) (t := Ico a y)
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1) measurableSet_Ico
      (hint_y.mono_set (Iio_subset_Iio hay)) (hint_y.mono_set Ico_subset_Iio_self),
    add_sub_cancel_left, intervalIntegral.integral_of_le hay, integral_Ioc_eq_integral_Ioo,
    integral_Ico_eq_integral_Ioo]

private lemma weylComplexIntegral_sub_one_deriv_schwartz {α : ℂ} (hα : α.re < 0) (φ : 𝓢(ℝ, ℂ))
    (x : ℝ) :
    weylComplexIntegral (α - 1) (deriv (φ : ℝ → ℂ)) x = weylComplexIntegral α φ x := by
  rw [← (hasDerivAt_weylComplexIntegral_schwartz (by simp; linarith) φ x).deriv]
  have hprim : weylComplexIntegral (α - 1) φ =ᶠ[𝓝 x]
      fun y ↦ weylComplexIntegral (α - 1) φ (x - 1) +
        ∫ u in (x - 1)..y, weylComplexIntegral α φ u := by
    filter_upwards [Ioi_mem_nhds (by linarith : x - 1 < x)] with y (hy : x - 1 < y)
    have hsub := weylComplexIntegral_sub_one_sub hα φ.continuous.measurable hy.le
      (φ.weylComplexIntegrableAt (α - 1) (x - 1)) (φ.weylComplexIntegrableAt (α - 1) y)
    linear_combination hsub
  have hc : Continuous (weylComplexIntegral α φ) :=
    (contDiff_weylComplexIntegral_schwartz hα φ).continuous
  have hd : HasDerivAt (fun y ↦ weylComplexIntegral (α - 1) φ (x - 1) +
      ∫ u in (x - 1)..y, weylComplexIntegral α φ u) (weylComplexIntegral α φ x) x := by
    have h := (hasDerivAt_const x (weylComplexIntegral (α - 1) φ (x - 1))).add
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (x - 1) x)
        (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt)
    rwa [zero_add] at h
  exact (hd.congr_of_eventuallyEq hprim).deriv

/-- Whole-line coincidence of `weylComplexDifferintegral` and `weylComplexCaputoDeriv` on Schwartz
functions $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ across **all** complex orders
$\nu \in \mathbb{C}$: $(D_+^\nu \varphi)(x) = ({}^C D_+^\nu \varphi)(x)$. -/
theorem weylComplexDifferintegral_eq_caputo_schwartz (ν : ℂ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    weylComplexDifferintegral ν φ x = weylComplexCaputoDeriv ν φ x := by
  by_cases hν : ν.re < 0
  · have hfl : ⌊ν.re⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [weylComplexDifferintegral_of_re_lt_zero hν, weylComplexCaputoDeriv_def, hfl, zero_add,
      Nat.cast_one, iteratedDeriv_one, weylComplexIntegral_sub_one_deriv_schwartz hν φ x]
  · rw [weylComplexDifferintegral_eq_caputoDifferintegral_schwartz,
      weylComplexCaputoDifferintegral_of_re_nonneg (not_lt.mp hν)]

private lemma iteratedDeriv_weylComplexIntegral_sub_nat_of_continuousOn (d k : ℕ) {α : ℂ}
    (hα : α.re < 0) {a b x : ℝ} {f : ℝ → ℂ} (hx : x ∈ Ioo a b) (hf : Measurable f)
    (hint : ∀ j ≤ d, ∀ y ∈ Ioo a b, WeylComplexIntegrableAt (α - (j : ℂ)) f y)
    (hcont : ∀ j < d, ContinuousOn (weylComplexIntegral (α - (j : ℂ)) f) (Ioo a b)) :
    iteratedDeriv (k + d) (weylComplexIntegral (α - (d : ℂ)) f) x =
      iteratedDeriv k (weylComplexIntegral α f) x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hαd : (α - (d : ℂ)).re < 0 := by
      have hnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; simp; linarith
    have hexp : α - ((d + 1 : ℕ) : ℂ) = (α - (d : ℂ)) - 1 := by push_cast; ring
    have hc_d := hcont d (Nat.lt_succ_self d)
    set a' : ℝ := (a + x) / 2
    have haa' : a < a' := by dsimp [a']; linarith [hx.1]
    have ha'x : a' < x := by dsimp [a']; linarith [hx.1]
    have hderiv : deriv (weylComplexIntegral (α - ((d + 1 : ℕ) : ℂ)) f) =ᶠ[𝓝 x]
        weylComplexIntegral (α - (d : ℂ)) f := by
      filter_upwards [Ioo_mem_nhds ha'x hx.2] with y hy
      have hprim : weylComplexIntegral (α - ((d + 1 : ℕ) : ℂ)) f =ᶠ[𝓝 y]
          fun z ↦ weylComplexIntegral (α - ((d + 1 : ℕ) : ℂ)) f a' +
            ∫ u in a'..z, weylComplexIntegral (α - (d : ℂ)) f u := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
        have hsub := weylComplexIntegral_sub_one_sub hαd hf hz.1.le
          (hexp ▸ hint (d + 1) le_rfl a' ⟨haa', ha'x.trans hx.2⟩)
          (hexp ▸ hint (d + 1) le_rfl z ⟨haa'.trans hz.1, hz.2⟩)
        rw [← hexp] at hsub
        linear_combination hsub
      have hint_a'y : IntervalIntegrable (weylComplexIntegral (α - (d : ℂ)) f) volume a' y :=
        (hc_d.mono (fun u (hu : u ∈ Icc a' y) ↦
          ⟨haa'.trans_le hu.1, hu.2.trans_lt hy.2⟩)).intervalIntegrable_of_Icc hy.1.le
      have hsm : StronglyMeasurableAtFilter (weylComplexIntegral (α - (d : ℂ)) f) (𝓝 y) volume :=
        ⟨Ioo a b, Ioo_mem_nhds (haa'.trans hy.1) hy.2,
          hc_d.aestronglyMeasurable measurableSet_Ioo⟩
      have hd := (hasDerivAt_const y (weylComplexIntegral (α - ((d + 1 : ℕ) : ℂ)) f a')).add
        (intervalIntegral.integral_hasDerivAt_right hint_a'y hsm
          (hc_d.continuousAt (Ioo_mem_nhds (haa'.trans hy.1) hy.2)))
      rw [zero_add] at hd
      exact (hd.congr_of_eventuallyEq hprim).deriv
    rw [show k + (d + 1) = (k + d) + 1 by omega, iteratedDeriv_succ', hderiv.iteratedDeriv_eq]
    exact ih (fun j hj ↦ hint j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hcont j (Nat.lt_succ_of_lt hj))

/-- Whole-line ($c = -\infty$) fractional differintegral composition across **all** complex orders
$\nu \in \mathbb{C}$ when $\mathrm{Re}(\mu) < 0$: for measurable $f : \mathbb{R} \to \mathbb{C}$
with local Weyl integrability and continuity of the intermediate shifted Weyl integrals on an open
interval $(a, b)$ containing $x$, $D_+^\nu(D_+^\mu f)(x) = D_+^{\mu + \nu} f(x)$. -/
theorem weylComplexDifferintegral_comp_of_re_lt_zero {μ ν : ℂ} {a b x : ℝ} {f : ℝ → ℂ}
    (hμ : μ.re < 0) (hx : x ∈ Ioo a b) (hf : Measurable f)
    (hf_int : ∀ k ≤ ⌊ν.re⌋₊ + 1, (μ + ν - (k : ℂ)).re < 0 →
      ∀ y ∈ Ioo a b, WeylComplexIntegrableAt (μ + ν - (k : ℂ)) f y)
    (hf_cont : ∀ k ≤ ⌊ν.re⌋₊ + 1, (μ + ν - (k : ℂ)).re < 0 →
      ContinuousOn (weylComplexIntegral (μ + ν - (k : ℂ)) f) (Ioo a b)) :
    weylComplexDifferintegral ν (weylComplexDifferintegral μ f) x =
      weylComplexDifferintegral (μ + ν) f x := by
  have hinner : weylComplexDifferintegral μ f = weylComplexIntegral μ f :=
    funext (weylComplexDifferintegral_of_re_lt_zero hμ f)
  rw [hinner]
  by_cases hν : ν.re < 0
  · have hμν : (μ + ν).re < 0 := by simp; linarith
    rw [weylComplexDifferintegral_of_re_lt_zero hν, weylComplexDifferintegral_of_re_lt_zero hμν]
    exact weylComplexIntegral_semigroup hμ hν hf
      (by simpa using hf_int 0 (Nat.zero_le _) (by simpa using hμν) x hx)
  · have hν0 : 0 ≤ ν.re := not_lt.mp hν
    set m : ℕ := ⌊ν.re⌋₊ + 1
    have hνm : (ν - (m : ℂ)).re < 0 := sub_floor_add_one_re_lt_zero ν
    have hμνm : (μ + ν - (m : ℂ)).re < 0 := by simp at hνm ⊢; linarith
    have hev : weylComplexIntegral (ν - (m : ℂ)) (weylComplexIntegral μ f) =ᶠ[𝓝 x]
        weylComplexIntegral (μ + ν - (m : ℂ)) f := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hexp : μ + (ν - (m : ℂ)) = μ + ν - (m : ℂ) := by ring
      rw [weylComplexIntegral_semigroup hμ hνm hf (hexp.symm ▸ hf_int m le_rfl hμνm y hy), hexp]
    rw [weylComplexDifferintegral_of_re_nonneg hν0, hev.iteratedDeriv_eq]
    by_cases hμν : (μ + ν).re < 0
    · rw [weylComplexDifferintegral_of_re_lt_zero hμν]
      have hiter := iteratedDeriv_weylComplexIntegral_sub_nat_of_continuousOn m 0 hμν hx hf
        (fun j hj ↦ hf_int j hj (by
          have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; simp at hμν ⊢; linarith))
        (fun j hj ↦ hf_cont j hj.le (by
          have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; simp at hμν ⊢; linarith))
      simpa using hiter
    · have hμν0 : 0 ≤ (μ + ν).re := not_lt.mp hμν
      rw [weylComplexDifferintegral_of_re_nonneg hμν0]
      set p : ℕ := ⌊(μ + ν).re⌋₊ + 1
      have hp_le : p ≤ m := Nat.add_le_add_right (Nat.floor_mono (by simp; linarith)) 1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp_le
      have hα : (μ + ν - (p : ℂ)).re < 0 := sub_floor_add_one_re_lt_zero (μ + ν)
      have hexp : μ + ν - (m : ℂ) = (μ + ν - (p : ℂ)) - (d : ℂ) := by rw [hd]; push_cast; ring
      rw [hexp, show ⌊ν.re⌋₊ + 1 = p + d from hd]
      refine iteratedDeriv_weylComplexIntegral_sub_nat_of_continuousOn d p hα hx hf
        (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hsub : μ + ν - (p : ℂ) - (j : ℂ) = μ + ν - ((p + j : ℕ) : ℂ) := by push_cast; ring
        rw [hsub]
        exact hf_int (p + j) (by omega) (by rw [← hsub]; simp at hα ⊢; linarith)
      · have hsub : μ + ν - (p : ℂ) - (j : ℂ) = μ + ν - ((p + j : ℕ) : ℂ) := by push_cast; ring
        rw [hsub]
        exact hf_cont (p + j) (by omega) (by rw [← hsub]; simp at hα ⊢; linarith)

/-- Whole-line fractional differintegral composition on Schwartz functions: for $\mathrm{Re}(\mu)
< 0$, any $\nu \in \mathbb{C}$, $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, and
$x \in \mathbb{R}$, $D_+^\nu(D_+^\mu \varphi)(x) = D_+^{\mu + \nu} \varphi(x)$. -/
theorem weylComplexDifferintegral_comp_schwartz {μ : ℂ} (hμ : μ.re < 0) (ν : ℂ) (φ : 𝓢(ℝ, ℂ))
    (x : ℝ) :
    weylComplexDifferintegral ν (weylComplexDifferintegral μ φ) x =
      weylComplexDifferintegral (μ + ν) φ x :=
  weylComplexDifferintegral_comp_of_re_lt_zero (a := x - 1) (b := x + 1) hμ
    ⟨by linarith, by linarith⟩ φ.continuous.measurable
    (fun _ _ _ y _ ↦ φ.weylComplexIntegrableAt _ y)
    (fun _ _ hlt ↦ (contDiff_weylComplexIntegral_schwartz hlt φ).continuous.continuousOn)

end MeasureTheory
