module

public import Mathlib.MeasureTheory.Integral.ExpDecay
public import TauCeti.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Improper Interval Integrals, Olivier's Antitone Tail Theorem, and Exponential Attenuation

This module develops two-variable Cauchy and dyadic window tail criteria for convergent improper
Bochner interval integrals on half-lines $[a, \infty)$, equivalence between Lebesgue integrability
(`IntegrableOn`) on $[a, \infty)$ and convergence of finite-horizon interval integrals for
non-negative functions, the continuous analogue of Olivier's theorem for antitone functions on
$[a, \infty)$ (with automatic local integrability and automatic non-negativity), inverse-power
non-vacuity and sharpness witnesses on $[1, \infty)$, and cumulative exponential attenuation factors
`expAttenuation` ($\exp(-\int_0^t \rho(s)\,\mathrm{d}s)$) including their algebraic calculus,
pointwise differentiation, tail majorization, improper integral convergence, and tail-integral
differentiation via `MeasureTheory.IntegrableOn.hasStrictDerivAt_integral_Ioi`.

## Main declarations

- `tendsto_intervalIntegral_prod_atTop_zero`, `tendsto_intervalIntegral_half_self_atTop_zero`:
  two-variable Cauchy tail criterion and dyadic window tail for convergent improper Bochner
  interval integrals on $[a, \infty)$.
- `tendsto_intervalIntegral_Ici_atTop`, `integrableOn_Ici_of_nonneg_of_tendsto_intervalIntegral`,
  `integral_Ici_eq_of_nonneg_of_tendsto_intervalIntegral`,
  `integrableOn_Ici_iff_exists_tendsto_intervalIntegral`: equivalence between Lebesgue
  integrability on $[a, \infty)$ and finite-horizon interval-integral convergence for non-negative
  functions.
- `AntitoneOn.intervalIntegrable_of_Ici`, `AntitoneOn.nonneg_of_tendsto_intervalIntegral`,
  `AntitoneOn.integrableOn_Ici_of_tendsto_intervalIntegral`,
  `AntitoneOn.integral_Ici_eq_of_tendsto_intervalIntegral`,
  `AntitoneOn.tendsto_zero_of_tendsto_intervalIntegral`,
  `AntitoneOn.half_mul_le_intervalIntegral`, `AntitoneOn.sub_mul_le_intervalIntegral`,
  `AntitoneOn.tendsto_mul_self_zero_of_exists_tendsto_intervalIntegral`,
  `AntitoneOn.tendsto_sub_mul_zero_of_exists_tendsto_intervalIntegral`,
  `AntitoneOn.nonneg_of_integrableOn_Ici`, `AntitoneOn.tendsto_zero_of_integrableOn_Ici`,
  `AntitoneOn.tendsto_mul_self_zero_of_integrableOn_Ici`,
  `AntitoneOn.tendsto_sub_mul_zero_of_integrableOn_Ici`: Olivier's antitone improper integral tail
  theorem on $[a, \infty)$.
- `exists_antitoneOn_integrableOn_not_ae_zero`,
  `exists_antitoneOn_tendsto_zero_not_tendsto_mul_self_zero`: inverse-power ($x^{-2}$ and $x^{-1}$)
  non-vacuity and sharpness witnesses on $[1, \infty)$.
- `expAttenuation`: cumulative exponential attenuation factor
  $\exp(-\int_0^t \rho(s)\,\mathrm{d}s)$, with evaluation, congruence, splitting, differentiation,
  exponential tail majorization, improper integral convergence, and tail-integral differentiation
  (`hasStrictDerivAt_integral_Ioi_expAttenuation`, `hasDerivAt_integral_Ioi_expAttenuation`).
-/

public section

section ImproperCauchyCriteria

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-variable Cauchy tail criterion for a convergent improper Bochner interval integral: if
$f : \mathbb{R} \to E$ is interval-integrable on $[a, t]$ for every $t \ge a$ and
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to $I \in E$ as $t \to \infty$, then
$\int_u^v f(s)\,\mathrm{d}s \to 0$ as $(u, v) \to (\infty, \infty)$. -/
theorem tendsto_intervalIntegral_prod_atTop_zero {f : ℝ → E} {a : ℝ} {I : E}
    (hf_int : ∀ t ≥ a, IntervalIntegrable f volume a t)
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ s in p.1..p.2, f s) (atTop ×ˢ atTop) (𝓝 0) := by
  have hdiff : Tendsto (fun p : ℝ × ℝ ↦ (∫ s in a..p.2, f s) - ∫ s in a..p.1, f s)
      (atTop ×ˢ atTop) (𝓝 (I - I)) :=
    (hlim.comp tendsto_snd).sub (hlim.comp tendsto_fst)
  rw [sub_self] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [(eventually_ge_atTop a).prod_mk (eventually_ge_atTop a)] with p hp
  have hu : IntervalIntegrable f volume a p.1 := hf_int p.1 hp.1
  have hv : IntervalIntegrable f volume a p.2 := hf_int p.2 hp.2
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals hu (hu.symm.trans hv)]

/-- Dyadic window tail criterion for a convergent improper Bochner interval integral: if
$f : \mathbb{R} \to E$ is interval-integrable on $[a, t]$ for every $t \ge a$ and
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to $I \in E$ as $t \to \infty$, then
$\int_{x/2}^x f(s)\,\mathrm{d}s \to 0$ as $x \to \infty$. -/
theorem tendsto_intervalIntegral_half_self_atTop_zero {f : ℝ → E} {a : ℝ} {I : E}
    (hf_int : ∀ t ≥ a, IntervalIntegrable f volume a t)
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    Tendsto (fun x : ℝ ↦ ∫ s in (x / 2)..x, f s) atTop (𝓝 0) :=
  (tendsto_intervalIntegral_prod_atTop_zero hf_int hlim).comp
    ((tendsto_id.atTop_div_const two_pos).prodMk tendsto_id)

/-- If $f : \mathbb{R} \to E$ is Bochner integrable on $[a, \infty)$, then the finite-horizon
interval integrals $\int_a^t f(s)\,\mathrm{d}s$ converge to $\int_{[a, \infty)} f(s)\,\mathrm{d}s$
as $t \to \infty$. -/
theorem tendsto_intervalIntegral_Ici_atTop {f : ℝ → E} {a : ℝ}
    (hf : IntegrableOn f (Ici a) volume) :
    Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 (∫ s in Ici a, f s)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi a ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf)
    tendsto_id

end ImproperCauchyCriteria

section NonnegImproperIntegrals

open Filter MeasureTheory Set
open scoped Topology

/-- If $f : \mathbb{R} \to \mathbb{R}$ is almost everywhere non-negative on $(a, \infty)$,
interval-integrable on $a..t$ for every $t \ge a$, and $\int_a^t f(s)\,\mathrm{d}s \to I$ as
$t \to \infty$, then $f$ is Lebesgue integrable on $[a, \infty)$. -/
theorem integrableOn_Ici_of_nonneg_of_tendsto_intervalIntegral {f : ℝ → ℝ} {a I : ℝ}
    (hf_int : ∀ t ≥ a, IntervalIntegrable f volume a t)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Ioi a), 0 ≤ f x)
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    IntegrableOn f (Ici a) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h_loc : ∀ t : ℝ, IntegrableOn f (Ioc a (max a t)) volume := fun t ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left a t)).mp
      (hf_int (max a t) (le_max_left a t))
  have h_max_top : Tendsto (fun t : ℝ ↦ max a t) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_max_right a t) tendsto_id
  have h_norm : Tendsto (fun t : ℝ ↦ ∫ s in a..(max a t), ‖f s‖) atTop (𝓝 I) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [max_eq_right ht, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hf_nonneg] with s hs
    exact (Real.norm_of_nonneg hs).symm ▸ rfl
  exact integrableOn_Ioi_of_intervalIntegral_norm_tendsto I a h_loc h_max_top h_norm

/-- If $f : \mathbb{R} \to \mathbb{R}$ is almost everywhere non-negative on $(a, \infty)$,
interval-integrable on $a..t$ for every $t \ge a$, and $\int_a^t f(s)\,\mathrm{d}s \to I$ as
$t \to \infty$, then $\int_{[a, \infty)} f(s)\,\mathrm{d}s = I$. -/
theorem integral_Ici_eq_of_nonneg_of_tendsto_intervalIntegral {f : ℝ → ℝ} {a I : ℝ}
    (hf_int : ∀ t ≥ a, IntervalIntegrable f volume a t)
    (hf_nonneg : ∀ᵐ x ∂volume.restrict (Ioi a), 0 ≤ f x)
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    ∫ s in Ici a, f s = I :=
  tendsto_nhds_unique
    (tendsto_intervalIntegral_Ici_atTop
      (integrableOn_Ici_of_nonneg_of_tendsto_intervalIntegral hf_int hf_nonneg hlim))
    hlim

/-- For $f : \mathbb{R} \to \mathbb{R}$ interval-integrable on $a..t$ for all $t \ge a$ and
non-negative on $[a, \infty)$, Lebesgue integrability on $[a, \infty)$ holds if and only if
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to a finite limit as $t \to \infty$. -/
theorem integrableOn_Ici_iff_exists_tendsto_intervalIntegral {f : ℝ → ℝ} {a : ℝ}
    (hf_int : ∀ t ≥ a, IntervalIntegrable f volume a t)
    (hf_nonneg : ∀ x ∈ Ici a, 0 ≤ f x) :
    IntegrableOn f (Ici a) volume ↔ ∃ I : ℝ, Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I) := by
  refine ⟨fun h ↦ ⟨∫ s in Ici a, f s, tendsto_intervalIntegral_Ici_atTop h⟩, ?_⟩
  rintro ⟨I, hI⟩
  refine integrableOn_Ici_of_nonneg_of_tendsto_intervalIntegral hf_int ?_ hI
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hf_nonneg x (le_of_lt hx)

end NonnegImproperIntegrals

section OlivierAntitoneTail

open Filter MeasureTheory Set
open scoped Topology

/-- An antitone function $f : \mathbb{R} \to \mathbb{R}$ on $[a, \infty)$ is interval-integrable
between any $u \ge a$ and $v \ge a$. -/
theorem _root_.AntitoneOn.intervalIntegrable_of_Ici {f : ℝ → ℝ} {a u v : ℝ}
    (hf : AntitoneOn f (Ici a)) (hu : a ≤ u) (hv : a ≤ v) :
    IntervalIntegrable f volume u v :=
  (hf.mono fun _ (hx : _ ∈ uIcc u v) ↦ le_trans (le_min hu hv) hx.1).intervalIntegrable

/-- If $f : \mathbb{R} \to \mathbb{R}$ is antitone on $[a, \infty)$ and
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to $I \in \mathbb{R}$ as $t \to \infty$, then
$f(x) \ge 0$ for every $x \in [a, \infty)$. -/
theorem _root_.AntitoneOn.nonneg_of_tendsto_intervalIntegral {f : ℝ → ℝ} {a I : ℝ}
    (hf : AntitoneOn f (Ici a))
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    ∀ x ∈ Ici a, 0 ≤ f x := by
  intro x₀ hx₀
  by_contra hneg
  push Not at hneg
  have h_le : ∀ᶠ t in atTop,
      ∫ s in a..t, f s ≤ (∫ s in a..x₀, f s) + (t - x₀) * f x₀ := by
    filter_upwards [eventually_ge_atTop x₀] with t ht
    have hint1 : IntervalIntegrable f volume a x₀ := hf.intervalIntegrable_of_Ici le_rfl hx₀
    have hint2 : IntervalIntegrable f volume x₀ t :=
      hf.intervalIntegrable_of_Ici hx₀ (hx₀.trans ht)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hmono : ∫ s in x₀..t, f s ≤ ∫ _ in x₀..t, f x₀ :=
      intervalIntegral.integral_mono_on ht hint2 intervalIntegrable_const fun s hs ↦
        hf hx₀ (hx₀.trans hs.1) hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact add_le_add_right hmono _
  have h_bot : Tendsto (fun t : ℝ ↦ (∫ s in a..x₀, f s) + (t - x₀) * f x₀) atTop atBot :=
    tendsto_const_nhds.add_atBot
      ((tendsto_atTop_add_const_right atTop (-x₀) tendsto_id).atTop_mul_const_of_neg hneg)
  have h_int_bot : Tendsto (fun t : ℝ ↦ ∫ s in a..t, f s) atTop atBot :=
    tendsto_atBot_mono' atTop h_le h_bot
  obtain ⟨t, ht1, ht2⟩ := ((h_int_bot.eventually (eventually_lt_atBot (I - 1))).and
    (hlim.eventually (lt_mem_nhds (by linarith : I - 1 < I)))).exists
  linarith

/-- If $f : \mathbb{R} \to \mathbb{R}$ is antitone on $[a, \infty)$ and
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to $I \in \mathbb{R}$ as $t \to \infty$, then $f$
is Lebesgue integrable on $[a, \infty)$. -/
theorem _root_.AntitoneOn.integrableOn_Ici_of_tendsto_intervalIntegral {f : ℝ → ℝ} {a I : ℝ}
    (hf : AntitoneOn f (Ici a))
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    IntegrableOn f (Ici a) volume := by
  refine integrableOn_Ici_of_nonneg_of_tendsto_intervalIntegral
    (fun t ht ↦ hf.intervalIntegrable_of_Ici le_rfl ht) ?_ hlim
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hf.nonneg_of_tendsto_intervalIntegral hlim x hx.le

/-- If $f : \mathbb{R} \to \mathbb{R}$ is antitone on $[a, \infty)$ and
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to $I \in \mathbb{R}$ as $t \to \infty$, then
$\int_{[a, \infty)} f(s)\,\mathrm{d}s = I$. -/
theorem _root_.AntitoneOn.integral_Ici_eq_of_tendsto_intervalIntegral {f : ℝ → ℝ} {a I : ℝ}
    (hf : AntitoneOn f (Ici a))
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    ∫ s in Ici a, f s = I :=
  tendsto_nhds_unique
    (tendsto_intervalIntegral_Ici_atTop (hf.integrableOn_Ici_of_tendsto_intervalIntegral hlim))
    hlim

/-- If $f : \mathbb{R} \to \mathbb{R}$ is antitone on $[a, \infty)$ and
$t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges to $I \in \mathbb{R}$ as $t \to \infty$, then
$\lim_{x \to \infty} f(x) = 0$. -/
theorem _root_.AntitoneOn.tendsto_zero_of_tendsto_intervalIntegral {f : ℝ → ℝ} {a I : ℝ}
    (hf : AntitoneOn f (Ici a))
    (hlim : Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    Tendsto f atTop (𝓝 0) := by
  have h_nonneg : ∀ x ∈ Ici a, 0 ≤ f x := hf.nonneg_of_tendsto_intervalIntegral hlim
  have h_tail : Tendsto (fun x : ℝ ↦ ∫ s in (x - 1)..x, f s) atTop (𝓝 0) :=
    (tendsto_intervalIntegral_prod_atTop_zero
      (fun t ht ↦ hf.intervalIntegrable_of_Ici le_rfl ht) hlim).comp
      ((tendsto_atTop_add_const_right atTop (-1) tendsto_id).prodMk tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tail ?_ ?_
  · filter_upwards [eventually_ge_atTop a] with x hx using h_nonneg x hx
  · filter_upwards [eventually_ge_atTop (a + 1)] with x hx
    have hx1 : a ≤ x - 1 := by linarith
    have hxa : a ≤ x := by linarith
    have hmono : ∫ _ in (x - 1)..x, f x ≤ ∫ s in (x - 1)..x, f s :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hf.intervalIntegrable_of_Ici hx1 hxa) fun s hs ↦ hf (hx1.trans hs.1) hxa hs.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono

/-- Dyadic lower bound for an antitone function on $[a, \infty)$: for every $x \ge \max(2a, 0)$,
$(x / 2) f(x) \le \int_{x/2}^x f(s)\,\mathrm{d}s$. -/
theorem _root_.AntitoneOn.half_mul_le_intervalIntegral {f : ℝ → ℝ} {a x : ℝ}
    (hf : AntitoneOn f (Ici a)) (hx : max (2 * a) 0 ≤ x) :
    (x / 2) * f x ≤ ∫ s in (x / 2)..x, f s := by
  have hx0 : 0 ≤ x := (le_max_right _ _).trans hx
  have h2a : 2 * a ≤ x := (le_max_left _ _).trans hx
  have h_half_le : x / 2 ≤ x := half_le_self hx0
  have ha_half : a ≤ x / 2 := by linarith
  have ha_x : a ≤ x := ha_half.trans h_half_le
  have hmono : ∫ _ in (x / 2)..x, f x ≤ ∫ s in (x / 2)..x, f s :=
    intervalIntegral.integral_mono_on h_half_le intervalIntegrable_const
      (hf.intervalIntegrable_of_Ici ha_half ha_x) fun s hs ↦ hf (ha_half.trans hs.1) ha_x hs.2
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_half] at hmono

/-- Lower bound for an antitone function on $[a, \infty)$: for every $x \ge a$,
$(x - a) f(x) \le \int_a^x f(s)\,\mathrm{d}s$. -/
theorem _root_.AntitoneOn.sub_mul_le_intervalIntegral {f : ℝ → ℝ} {a x : ℝ}
    (hf : AntitoneOn f (Ici a)) (hx : a ≤ x) :
    (x - a) * f x ≤ ∫ s in a..x, f s := by
  have hmono : ∫ _ in a..x, f x ≤ ∫ s in a..x, f s :=
    intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (hf.intervalIntegrable_of_Ici le_rfl hx) fun s hs ↦ hf hs.1 hx hs.2
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono

/-- **Olivier's tail theorem** for improper interval integrals: if $f : \mathbb{R} \to \mathbb{R}$
is antitone on $[a, \infty)$ and $t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges as
$t \to \infty$, then $\lim_{x \to \infty} x f(x) = 0$. -/
theorem _root_.AntitoneOn.tendsto_mul_self_zero_of_exists_tendsto_intervalIntegral
    {f : ℝ → ℝ} {a : ℝ} (hf : AntitoneOn f (Ici a))
    (hconv : ∃ I : ℝ, Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    Tendsto (fun x ↦ x * f x) atTop (𝓝 0) := by
  rcases hconv with ⟨I, hlim⟩
  have h_nonneg : ∀ x ∈ Ici a, 0 ≤ f x := hf.nonneg_of_tendsto_intervalIntegral hlim
  have h_dyadic : Tendsto (fun x : ℝ ↦ ∫ s in (x / 2)..x, f s) atTop (𝓝 0) :=
    tendsto_intervalIntegral_half_self_atTop_zero
      (fun t ht ↦ hf.intervalIntegrable_of_Ici le_rfl ht) hlim
  have h_half : Tendsto (fun x : ℝ ↦ (x / 2) * f x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dyadic ?_ ?_
    · filter_upwards [eventually_ge_atTop (max a 0)] with x hx
      exact mul_nonneg (div_nonneg ((le_max_right _ _).trans hx) zero_le_two)
        (h_nonneg x ((le_max_left _ _).trans hx))
    · filter_upwards [eventually_ge_atTop (max (2 * a) 0)] with x hx
      exact hf.half_mul_le_intervalIntegral hx
  have h2 := h_half.const_mul 2
  rw [mul_zero] at h2
  exact h2.congr fun x ↦ by ring

/-- Shifted Olivier tail theorem for improper interval integrals: if $f : \mathbb{R} \to \mathbb{R}$
is antitone on $[a, \infty)$ and $t \mapsto \int_a^t f(s)\,\mathrm{d}s$ converges as
$t \to \infty$, then $\lim_{x \to \infty} (x - a) f(x) = 0$. -/
theorem _root_.AntitoneOn.tendsto_sub_mul_zero_of_exists_tendsto_intervalIntegral
    {f : ℝ → ℝ} {a : ℝ} (hf : AntitoneOn f (Ici a))
    (hconv : ∃ I : ℝ, Tendsto (fun t ↦ ∫ s in a..t, f s) atTop (𝓝 I)) :
    Tendsto (fun x ↦ (x - a) * f x) atTop (𝓝 0) := by
  rcases hconv with ⟨I, hlim⟩
  have h1 := hf.tendsto_mul_self_zero_of_exists_tendsto_intervalIntegral ⟨I, hlim⟩
  have h2 := (hf.tendsto_zero_of_tendsto_intervalIntegral hlim).const_mul a
  rw [mul_zero] at h2
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub.congr fun x ↦ by ring

/-- If $f : \mathbb{R} \to \mathbb{R}$ is antitone and Lebesgue integrable on $[a, \infty)$, then
$f(x) \ge 0$ for every $x \in [a, \infty)$. -/
theorem _root_.AntitoneOn.nonneg_of_integrableOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : AntitoneOn f (Ici a)) (hint : IntegrableOn f (Ici a) volume) :
    ∀ x ∈ Ici a, 0 ≤ f x :=
  hf.nonneg_of_tendsto_intervalIntegral (tendsto_intervalIntegral_Ici_atTop hint)

/-- If $f : \mathbb{R} \to \mathbb{R}$ is antitone and Lebesgue integrable on $[a, \infty)$, then
$\lim_{x \to \infty} f(x) = 0$. -/
theorem _root_.AntitoneOn.tendsto_zero_of_integrableOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : AntitoneOn f (Ici a)) (hint : IntegrableOn f (Ici a) volume) :
    Tendsto f atTop (𝓝 0) :=
  hf.tendsto_zero_of_tendsto_intervalIntegral (tendsto_intervalIntegral_Ici_atTop hint)

/-- **Olivier's tail theorem** for Lebesgue integrable antitone functions: if
$f : \mathbb{R} \to \mathbb{R}$ is antitone and Lebesgue integrable on $[a, \infty)$, then
$\lim_{x \to \infty} x f(x) = 0$. -/
theorem _root_.AntitoneOn.tendsto_mul_self_zero_of_integrableOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : AntitoneOn f (Ici a)) (hint : IntegrableOn f (Ici a) volume) :
    Tendsto (fun x ↦ x * f x) atTop (𝓝 0) :=
  hf.tendsto_mul_self_zero_of_exists_tendsto_intervalIntegral
    ⟨∫ s in Ici a, f s, tendsto_intervalIntegral_Ici_atTop hint⟩

/-- Shifted Olivier tail theorem for Lebesgue integrable antitone functions: if
$f : \mathbb{R} \to \mathbb{R}$ is antitone and Lebesgue integrable on $[a, \infty)$, then
$\lim_{x \to \infty} (x - a) f(x) = 0$. -/
theorem _root_.AntitoneOn.tendsto_sub_mul_zero_of_integrableOn_Ici {f : ℝ → ℝ} {a : ℝ}
    (hf : AntitoneOn f (Ici a)) (hint : IntegrableOn f (Ici a) volume) :
    Tendsto (fun x ↦ (x - a) * f x) atTop (𝓝 0) :=
  hf.tendsto_sub_mul_zero_of_exists_tendsto_intervalIntegral
    ⟨∫ s in Ici a, f s, tendsto_intervalIntegral_Ici_atTop hint⟩

end OlivierAntitoneTail

section OlivierPowerSharpness

open Filter MeasureTheory Set
open scoped Topology

private lemma antitoneOn_inv_sq_Ici_one : AntitoneOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ici 1) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  exact inv_anti₀ (sq_pos_of_pos hx0) (pow_le_pow_left₀ hx0.le hxy 2)

/-- The inverse-square function $x \mapsto (x^2)^{-1}$ is Lebesgue integrable on $[1, \infty)$. -/
theorem integrableOn_inv_sq_Ici_one :
    IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ici 1) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  have hneg : (-2 : ℝ) = -(2 : ℝ) := by norm_num
  dsimp only
  rw [hneg, Real.rpow_neg hx0, Real.rpow_two]

private lemma not_ae_eq_zero_inv_sq_Ici_one :
    ¬ ((fun x : ℝ ↦ (x ^ 2)⁻¹) =ᵐ[volume.restrict (Ici 1)] 0) := by
  intro h
  have hvol : volume.restrict (Ici (1 : ℝ)) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ici]; exact ENNReal.top_ne_zero
  have : (ae (volume.restrict (Ici (1 : ℝ)))).NeBot :=
    ae_neBot.mpr (Measure.measure_univ_ne_zero.mp hvol)
  obtain ⟨x, hx0, hx1⟩ := (h.and (ae_restrict_mem measurableSet_Ici)).exists
  exact inv_ne_zero (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hx1).ne') hx0

/-- Instantiation of Olivier's antitone tail theorem on $x \mapsto (x^2)^{-1}$ over $[1, \infty)$:
$\lim_{x \to \infty} x (x^2)^{-1} = 0$. -/
theorem tendsto_mul_inv_sq_atTop_zero :
    Tendsto (fun x : ℝ ↦ x * (x ^ 2)⁻¹) atTop (𝓝 0) :=
  antitoneOn_inv_sq_Ici_one.tendsto_mul_self_zero_of_integrableOn_Ici integrableOn_inv_sq_Ici_one

/-- Non-vacuity witness on $[1, \infty)$ for Olivier's antitone tail theorem: there exists an
antitone, Lebesgue integrable function on $[1, \infty)$ that is not almost everywhere zero on
$[1, \infty)$. -/
theorem exists_antitoneOn_integrableOn_not_ae_zero :
    ∃ f : ℝ → ℝ, AntitoneOn f (Ici 1) ∧ IntegrableOn f (Ici 1) volume ∧
      ¬ (f =ᵐ[volume.restrict (Ici 1)] 0) :=
  ⟨fun x ↦ (x ^ 2)⁻¹, antitoneOn_inv_sq_Ici_one, integrableOn_inv_sq_Ici_one,
    not_ae_eq_zero_inv_sq_Ici_one⟩

/-- The reciprocal function $x \mapsto x^{-1}$ is not Lebesgue integrable on $[1, \infty)$. -/
theorem not_integrableOn_inv_Ici_one :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ici 1) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  intro h
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (le_rfl : (-1 : ℝ) ≤ -1) ?_
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg_one]

/-- Sharpness witness on $[1, \infty)$ for Olivier's antitone tail theorem: there exists a
strictly positive antitone function $g : \mathbb{R} \to \mathbb{R}$ on $[1, \infty)$ with
$\lim_{x \to \infty} g(x) = 0$ that is not Lebesgue integrable on $[1, \infty)$ and satisfies
$x g(x) = 1$ on $[1, \infty)$, so $x g(x)$ does not converge to $0$ as $x \to \infty$. -/
theorem exists_antitoneOn_tendsto_zero_not_tendsto_mul_self_zero :
    ∃ g : ℝ → ℝ, AntitoneOn g (Ici 1) ∧ (∀ x ∈ Ici 1, 0 < g x) ∧
      Tendsto g atTop (𝓝 0) ∧ ¬ IntegrableOn g (Ici 1) volume ∧
      (∀ x ∈ Ici 1, x * g x = 1) ∧ ¬ Tendsto (fun x ↦ x * g x) atTop (𝓝 0) := by
  refine ⟨fun x ↦ x⁻¹, fun _ hx _ _ hxy ↦ inv_anti₀ (lt_of_lt_of_le zero_lt_one hx) hxy,
    fun _ hx ↦ inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx), tendsto_inv_atTop_zero,
    not_integrableOn_inv_Ici_one,
    fun _ hx ↦ mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one hx).ne', ?_⟩
  intro h0
  have h1 : Tendsto (fun x : ℝ ↦ x * x⁻¹) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
      (mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one hx).ne').symm)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end OlivierPowerSharpness

section ExponentialAttenuationBasic

open Filter MeasureTheory Set
open scoped Topology

/-- Cumulative exponential attenuation factor starting at $0$ associated with a rate function
$\rho : \mathbb{R} \to \mathbb{R}$, defined by
$\mathrm{expAttenuation}(\rho, t) := \exp(-\int_0^t \rho(s)\,\mathrm{d}s)$. -/
@[expose]
noncomputable def expAttenuation (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (- ∫ s in (0 : ℝ)..t, ρ s)

/-- Definitional formula for `expAttenuation`. -/
theorem expAttenuation_def (ρ : ℝ → ℝ) (t : ℝ) :
    expAttenuation ρ t = Real.exp (- ∫ s in (0 : ℝ)..t, ρ s) := rfl

/-- At $t = 0$, `expAttenuation` equals $1$ for every rate function $\rho$. -/
@[simp, grind =]
theorem expAttenuation_zero (ρ : ℝ → ℝ) : expAttenuation ρ 0 = 1 := by
  simp [expAttenuation]

/-- Strict positivity $0 < \mathrm{expAttenuation}(\rho, t)$ for all $\rho$ and $t$. -/
theorem expAttenuation_pos (ρ : ℝ → ℝ) (t : ℝ) : 0 < expAttenuation ρ t :=
  Real.exp_pos _

/-- Non-negativity $0 \le \mathrm{expAttenuation}(\rho, t)$ for all $\rho$ and $t$. -/
theorem expAttenuation_nonneg (ρ : ℝ → ℝ) (t : ℝ) : 0 ≤ expAttenuation ρ t :=
  (expAttenuation_pos ρ t).le

/-- Non-vanishing $\mathrm{expAttenuation}(\rho, t) \ne 0$ for all $\rho$ and $t$. -/
@[simp]
theorem expAttenuation_ne_zero (ρ : ℝ → ℝ) (t : ℝ) : expAttenuation ρ t ≠ 0 :=
  (expAttenuation_pos ρ t).ne'

/-- For the zero rate function $0 : \mathbb{R} \to \mathbb{R}$,
$\mathrm{expAttenuation}(0, t) = 1$. -/
@[simp, grind =]
theorem expAttenuation_zero_left (t : ℝ) : expAttenuation 0 t = 1 := by
  simp [expAttenuation]

/-- For a constant rate $s \mapsto c$, $\mathrm{expAttenuation}(s \mapsto c, t) = e^{-c t}$. -/
@[simp]
theorem expAttenuation_const (c t : ℝ) :
    expAttenuation (fun _ ↦ c) t = Real.exp (-c * t) := by
  simp only [expAttenuation, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring_nf

/-- Evaluation of `expAttenuation` on `Function.const ℝ c`. -/
@[simp, grind =]
theorem expAttenuation_function_const (c t : ℝ) :
    expAttenuation (Function.const ℝ c) t = Real.exp (-c * t) :=
  expAttenuation_const c t

/-- For the identically zero rate $s \mapsto 0$, $\mathrm{expAttenuation}(s \mapsto 0, t) = 1$. -/
@[grind =]
theorem expAttenuation_zero_rate (t : ℝ) : expAttenuation (fun _ ↦ 0) t = 1 := by
  simp

/-- Congruence of `expAttenuation` when $\rho_1, \rho_2$ agree on $[\min(0, t), \max(0, t)]$. -/
theorem expAttenuation_congr {ρ₁ ρ₂ : ℝ → ℝ} {t : ℝ} (h : EqOn ρ₁ ρ₂ (uIcc 0 t)) :
    expAttenuation ρ₁ t = expAttenuation ρ₂ t := by
  rw [expAttenuation_def, expAttenuation_def, intervalIntegral.integral_congr h]

/-- Multiplicative adjacent-interval splitting: if $\rho$ is interval-integrable on $0..u$ and
$u..t$, then
$\mathrm{expAttenuation}(\rho, t) = \mathrm{expAttenuation}(\rho, u)
\exp(-\int_u^t \rho(s)\,\mathrm{d}s)$. -/
theorem expAttenuation_eq_mul_exp {ρ : ℝ → ℝ} {u t : ℝ}
    (h0u : IntervalIntegrable ρ volume 0 u) (hut : IntervalIntegrable ρ volume u t) :
    expAttenuation ρ t = expAttenuation ρ u * Real.exp (- ∫ s in u..t, ρ s) := by
  rw [expAttenuation_def, expAttenuation_def, ← Real.exp_add,
    ← intervalIntegral.integral_add_adjacent_intervals h0u hut, neg_add]

/-- Rate-addition identity: if $\rho_1$ and $\rho_2$ are interval-integrable on $0..t$, then
$\mathrm{expAttenuation}(\rho_1 + \rho_2, t) =
\mathrm{expAttenuation}(\rho_1, t)\,\mathrm{expAttenuation}(\rho_2, t)$. -/
theorem expAttenuation_add {ρ₁ ρ₂ : ℝ → ℝ} {t : ℝ}
    (hρ₁ : IntervalIntegrable ρ₁ volume 0 t) (hρ₂ : IntervalIntegrable ρ₂ volume 0 t) :
    expAttenuation (ρ₁ + ρ₂) t = expAttenuation ρ₁ t * expAttenuation ρ₂ t := by
  rw [expAttenuation_def, expAttenuation_def, expAttenuation_def, ← Real.exp_add]
  have hsum : (∫ s in (0 : ℝ)..t, (ρ₁ + ρ₂) s) =
      (∫ s in (0 : ℝ)..t, ρ₁ s) + ∫ s in (0 : ℝ)..t, ρ₂ s :=
    intervalIntegral.integral_add hρ₁ hρ₂
  rw [hsum, neg_add]

/-- Rate-negation inversion identity: for every $\rho$ and $t$,
$\mathrm{expAttenuation}(-\rho, t) = (\mathrm{expAttenuation}(\rho, t))^{-1}$. -/
theorem expAttenuation_neg (ρ : ℝ → ℝ) (t : ℝ) :
    expAttenuation (-ρ) t = (expAttenuation ρ t)⁻¹ := by
  rw [expAttenuation_def, expAttenuation_def, ← Real.exp_neg]
  congr 1
  simp [intervalIntegral.integral_neg]

/-- Rate-subtraction quotient identity: if $\rho_1$ and $\rho_2$ are interval-integrable on $0..t$,
then $\mathrm{expAttenuation}(\rho_1 - \rho_2, t) =
\mathrm{expAttenuation}(\rho_1, t) / \mathrm{expAttenuation}(\rho_2, t)$. -/
theorem expAttenuation_sub {ρ₁ ρ₂ : ℝ → ℝ} {t : ℝ}
    (hρ₁ : IntervalIntegrable ρ₁ volume 0 t) (hρ₂ : IntervalIntegrable ρ₂ volume 0 t) :
    expAttenuation (ρ₁ - ρ₂) t = expAttenuation ρ₁ t / expAttenuation ρ₂ t := by
  rw [sub_eq_add_neg, expAttenuation_add hρ₁ hρ₂.neg, expAttenuation_neg, div_eq_mul_inv]

/-- Rate antitonicity of `expAttenuation`: if $0 \le t$, $\rho_1, \rho_2$ are interval-integrable
on $[0, t]$, and $\rho_1 \le \rho_2$ on $[0, t]$, then
$\mathrm{expAttenuation}(\rho_2, t) \le \mathrm{expAttenuation}(\rho_1, t)$. -/
theorem expAttenuation_le_expAttenuation {ρ₁ ρ₂ : ℝ → ℝ} {t : ℝ}
    (hρ₁ : IntervalIntegrable ρ₁ volume 0 t) (hρ₂ : IntervalIntegrable ρ₂ volume 0 t)
    (ht : 0 ≤ t) (hle : ∀ s ∈ Icc 0 t, ρ₁ s ≤ ρ₂ s) :
    expAttenuation ρ₂ t ≤ expAttenuation ρ₁ t := by
  rw [expAttenuation_def, expAttenuation_def, Real.exp_le_exp, neg_le_neg_iff]
  exact intervalIntegral.integral_mono_on ht hρ₁ hρ₂ hle

/-- For a constant positive rate $c > 0$, $t \mapsto \mathrm{expAttenuation}(s \mapsto c, t)$ is
Lebesgue integrable on $[0, \infty)$. -/
theorem integrableOn_expAttenuation_const_Ici {c : ℝ} (hc : 0 < c) :
    IntegrableOn (expAttenuation (fun _ ↦ c)) (Ici 0) volume := by
  have h_eq : expAttenuation (fun _ ↦ c) = fun t ↦ Real.exp (-c * t) :=
    funext (expAttenuation_const c)
  rw [h_eq, integrableOn_Ici_iff_integrableOn_Ioi]
  exact exp_neg_integrableOn_Ioi 0 hc

/-- Closed-form improper integral on $[0, \infty)$ for constant positive rate $c > 0$:
$\int_{[0, \infty)} \mathrm{expAttenuation}(s \mapsto c, t)\,\mathrm{d}t = c^{-1}$. -/
theorem integral_Ici_expAttenuation_const {c : ℝ} (hc : 0 < c) :
    ∫ t in Ici (0 : ℝ), expAttenuation (fun _ ↦ c) t = c⁻¹ := by
  have h_eq : expAttenuation (fun _ ↦ c) = fun t ↦ Real.exp (-c * t) :=
    funext (expAttenuation_const c)
  rw [h_eq, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hc.ne']

/-- Time antitonicity of `expAttenuation` on $[0, \infty)$ when $\rho$ is locally
interval-integrable on $[0, \infty)$ and non-negative on $[0, \infty)$. -/
theorem antitoneOn_expAttenuation {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ρ s) :
    AntitoneOn (expAttenuation ρ) (Ici 0) := by
  intro u hu v hv huv
  have hint_u : IntervalIntegrable ρ volume 0 u := hρ_int u hu
  have hint_uv : IntervalIntegrable ρ volume u v := hint_u.symm.trans (hρ_int v hv)
  rw [expAttenuation_eq_mul_exp hint_u hint_uv]
  have h_uv_nonneg : 0 ≤ ∫ s in u..v, ρ s :=
    intervalIntegral.integral_nonneg huv fun s hs ↦ hρ_nonneg s (hu.trans hs.1)
  exact mul_le_of_le_one_right (expAttenuation_nonneg ρ u)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_uv_nonneg))

/-- Upper bound $\mathrm{expAttenuation}(\rho, t) \le 1$ for $t \ge 0$ when $\rho \ge 0$ on
$[0, \infty)$ is locally interval-integrable. -/
theorem expAttenuation_le_one {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ ρ s) {t : ℝ} (ht : 0 ≤ t) :
    expAttenuation ρ t ≤ 1 := by
  rw [← expAttenuation_zero ρ]
  exact antitoneOn_expAttenuation hρ_int hρ_nonneg self_mem_Ici ht ht

/-- Pointwise derivative of `expAttenuation`: if $\rho$ is interval-integrable on $0..t$, strongly
measurable at $t$, and continuous at $t$, then `expAttenuation ρ` has derivative
$-\rho(t)\,\mathrm{expAttenuation}(\rho, t)$ at $t$. -/
theorem hasDerivAt_expAttenuation {ρ : ℝ → ℝ} {t : ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 t)
    (hρ_meas : StronglyMeasurableAtFilter ρ (𝓝 t) volume)
    (hρ_cont : ContinuousAt ρ t) :
    HasDerivAt (expAttenuation ρ) (-ρ t * expAttenuation ρ t) t :=
  (HasDerivAt.exp (intervalIntegral.integral_hasDerivAt_right hρ_int hρ_meas hρ_cont).neg)
    |>.congr_deriv (mul_comm _ _)

/-- Pointwise derivative of `expAttenuation` for a globally continuous rate $\rho$. -/
theorem hasDerivAt_expAttenuation_of_continuous {ρ : ℝ → ℝ} (hρ : Continuous ρ) (t : ℝ) :
    HasDerivAt (expAttenuation ρ) (-ρ t * expAttenuation ρ t) t :=
  hasDerivAt_expAttenuation (hρ.intervalIntegrable 0 t)
    hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt

/-- Continuity of `expAttenuation ρ` on $[0, \infty)$ when $\rho$ is locally interval-integrable
on $[0, \infty)$. -/
theorem continuousOn_expAttenuation_Ici {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T) :
    ContinuousOn (expAttenuation ρ) (Ici 0) := by
  intro t ht
  have hM : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
  have hprim : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, ρ s) (uIcc 0 (t + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' (hρ_int (t + 1) hM) left_mem_uIcc
  rw [uIcc_of_le hM] at hprim
  have hexp : ContinuousOn (expAttenuation ρ) (Icc 0 (t + 1)) :=
    Real.continuous_exp.comp_continuousOn hprim.neg
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hexp t ⟨ht, by linarith [mem_Ici.mp ht]⟩).mono_of_mem_nhdsWithin hnhds

end ExponentialAttenuationBasic

section ExponentialAttenuationConvergence

open Filter MeasureTheory Set
open scoped Topology

/-- Exponential tail majorization: if $\rho$ is locally interval-integrable on $[0, \infty)$ and
$\rho(s) \ge c$ for all $s \ge T_0 \ge 0$, then
$\mathrm{expAttenuation}(\rho, t) \le \mathrm{expAttenuation}(\rho, T_0) e^{-c(t - T_0)}$ for all
$t \ge T_0$. -/
theorem expAttenuation_le_mul_exp {ρ : ℝ → ℝ} {c T₀ t : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hT₀ : 0 ≤ T₀) (h_ge : ∀ s ≥ T₀, c ≤ ρ s) (ht : T₀ ≤ t) :
    expAttenuation ρ t ≤ expAttenuation ρ T₀ * Real.exp (-c * (t - T₀)) := by
  have hint0 : IntervalIntegrable ρ volume 0 T₀ := hρ_int T₀ hT₀
  have hint_tail : IntervalIntegrable ρ volume T₀ t := hint0.symm.trans (hρ_int t (hT₀.trans ht))
  have hmono : ∫ _ in T₀..t, c ≤ ∫ s in T₀..t, ρ s :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const hint_tail fun s hs ↦ h_ge s hs.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [expAttenuation_eq_mul_exp hint0 hint_tail]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (expAttenuation_nonneg ρ T₀)

private lemma exists_threshold_of_eventually_ge {ρ : ℝ → ℝ} {c : ℝ}
    (h_ev : ∀ᶠ s in atTop, c ≤ ρ s) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ s ≥ T₀, c ≤ ρ s := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h_ev
  exact ⟨max M 0, le_max_right M 0, fun s hs ↦ hM s ((le_max_left M 0).trans hs)⟩

/-- Pointwise decay $\lim_{t \to \infty} \mathrm{expAttenuation}(\rho, t) = 0$ when $\rho$ is
locally interval-integrable on $[0, \infty)$ and eventually bounded below by $c > 0$. -/
theorem tendsto_expAttenuation_atTop_zero {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_tail : ∃ c > 0, ∀ᶠ s in atTop, c ≤ ρ s) :
    Tendsto (expAttenuation ρ) atTop (𝓝 0) := by
  rcases hρ_tail with ⟨c, hc, h_ev⟩
  obtain ⟨T₀, hT₀, h_ge⟩ := exists_threshold_of_eventually_ge h_ev
  have h_upper : Tendsto (fun t : ℝ ↦ (expAttenuation ρ T₀ * Real.exp (c * T₀)) *
      Real.exp (-c * t)) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    simpa only [mul_zero] using hexp0.const_mul (expAttenuation ρ T₀ * Real.exp (c * T₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall (expAttenuation_nonneg ρ)) ?_
  filter_upwards [eventually_ge_atTop T₀] with t ht
  refine (expAttenuation_le_mul_exp hρ_int hT₀ h_ge ht).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Linear-weighted decay $\lim_{t \to \infty} t\,\mathrm{expAttenuation}(\rho, t) = 0$ when $\rho$
is locally interval-integrable on $[0, \infty)$ and eventually bounded below by $c > 0$. -/
theorem tendsto_mul_expAttenuation_atTop_zero {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_tail : ∃ c > 0, ∀ᶠ s in atTop, c ≤ ρ s) :
    Tendsto (fun t ↦ t * expAttenuation ρ t) atTop (𝓝 0) := by
  rcases hρ_tail with ⟨c, hc, h_ev⟩
  obtain ⟨T₀, hT₀, h_ge⟩ := exists_threshold_of_eventually_ge h_ev
  have h_upper : Tendsto (fun t : ℝ ↦ (expAttenuation ρ T₀ * Real.exp (c * T₀)) *
      (t ^ (1 : ℝ) * Real.exp (-c * t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).const_mul
        (expAttenuation ρ T₀ * Real.exp (c * T₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht (expAttenuation_nonneg ρ t)
  · filter_upwards [eventually_ge_atTop T₀] with t ht
    calc t * expAttenuation ρ t
        ≤ t * (expAttenuation ρ T₀ * Real.exp (-c * (t - T₀))) :=
          mul_le_mul_of_nonneg_left (expAttenuation_le_mul_exp hρ_int hT₀ h_ge ht) (hT₀.trans ht)
      _ = (expAttenuation ρ T₀ * Real.exp (c * T₀)) * (t ^ (1 : ℝ) * Real.exp (-c * t)) := by
          rw [Real.rpow_one]
          have hexp_split : Real.exp (-c * (t - T₀)) = Real.exp (c * T₀) * Real.exp (-c * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]; ring

/-- Exact exponential-remainder window-plus-tail upper bound on
$\int_0^T \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t$ when $\rho(s) \ge c > 0$ for all
$s \ge T_0 \ge 0$ and $T \ge T_0$. -/
theorem intervalIntegral_expAttenuation_le_add_mul_one_sub_exp {ρ : ℝ → ℝ} {c T₀ T : ℝ}
    (hρ_int : ∀ u ≥ 0, IntervalIntegrable ρ volume 0 u)
    (hc : 0 < c) (hT₀ : 0 ≤ T₀) (h_ge : ∀ s ≥ T₀, c ≤ ρ s) (hT : T₀ ≤ T) :
    ∫ t in (0 : ℝ)..T, expAttenuation ρ t ≤
      (∫ t in (0 : ℝ)..T₀, expAttenuation ρ t) +
        (expAttenuation ρ T₀ / c) * (1 - Real.exp (-c * (T - T₀))) := by
  have hcont : ContinuousOn (expAttenuation ρ) (Ici 0) := continuousOn_expAttenuation_Ici hρ_int
  have hint_0T₀ : IntervalIntegrable (expAttenuation ρ) volume 0 T₀ :=
    (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT₀
  have hint_T₀T : IntervalIntegrable (expAttenuation ρ) volume T₀ T :=
    (hcont.mono fun _ (hx : _ ∈ Icc T₀ T) ↦ hT₀.trans hx.1).intervalIntegrable_of_Icc hT
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0T₀ hint_T₀T]
  have h_maj_int : IntervalIntegrable (fun t ↦ expAttenuation ρ T₀ * Real.exp (-c * (t - T₀)))
      volume T₀ T := (by fun_prop : Continuous _).intervalIntegrable T₀ T
  have h_tail_le : ∫ t in T₀..T, expAttenuation ρ t ≤
      ∫ t in T₀..T, expAttenuation ρ T₀ * Real.exp (-c * (t - T₀)) :=
    intervalIntegral.integral_mono_on hT hint_T₀T h_maj_int
      fun t ht ↦ expAttenuation_le_mul_exp hρ_int hT₀ h_ge ht.1
  have h_eval : ∫ t in T₀..T, expAttenuation ρ T₀ * Real.exp (-c * (t - T₀)) =
      (expAttenuation ρ T₀ / c) * (1 - Real.exp (-c * (T - T₀))) := by
    have hderiv : ∀ t ∈ uIcc T₀ T, HasDerivAt
        (fun u ↦ -(expAttenuation ρ T₀ / c) * Real.exp (-c * (u - T₀)))
        (expAttenuation ρ T₀ * Real.exp (-c * (t - T₀))) t := by
      intro t _
      have hd1 : HasDerivAt (fun u ↦ -c * (u - T₀)) (-c) t := by
        simpa using ((hasDerivAt_id t).sub_const T₀).const_mul (-c)
      exact ((HasDerivAt.exp hd1).const_mul (-(expAttenuation ρ T₀ / c))).congr_deriv
        (by field_simp [hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h_maj_int]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  linarith

/-- Uniform finite-horizon window-plus-tail upper bound on
$\int_0^T \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t$ when $\rho(s) \ge c > 0$ for all
$s \ge T_0 \ge 0$ and $T \ge T_0$. -/
theorem intervalIntegral_expAttenuation_le {ρ : ℝ → ℝ} {c T₀ T : ℝ}
    (hρ_int : ∀ u ≥ 0, IntervalIntegrable ρ volume 0 u)
    (hc : 0 < c) (hT₀ : 0 ≤ T₀) (h_ge : ∀ s ≥ T₀, c ≤ ρ s) (hT : T₀ ≤ T) :
    ∫ t in (0 : ℝ)..T, expAttenuation ρ t ≤
      (∫ t in (0 : ℝ)..T₀, expAttenuation ρ t) + expAttenuation ρ T₀ / c := by
  refine (intervalIntegral_expAttenuation_le_add_mul_one_sub_exp hρ_int hc hT₀ h_ge hT).trans ?_
  have hpos1 : 0 ≤ expAttenuation ρ T₀ / c := div_nonneg (expAttenuation_nonneg ρ T₀) hc.le
  nlinarith [(Real.exp_pos (-c * (T - T₀))).le]

/-- Lebesgue integrability of `expAttenuation ρ` on $[0, \infty)$ when $\rho$ is locally
interval-integrable on $[0, \infty)$ and eventually bounded below by $c > 0$. -/
theorem integrableOn_expAttenuation_Ici {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_tail : ∃ c > 0, ∀ᶠ s in atTop, c ≤ ρ s) :
    IntegrableOn (expAttenuation ρ) (Ici 0) volume := by
  rcases hρ_tail with ⟨c, hc, h_ev⟩
  obtain ⟨T₀, hT₀, h_ge⟩ := exists_threshold_of_eventually_ge h_ev
  have hcont : ContinuousOn (expAttenuation ρ) (Ici 0) := continuousOn_expAttenuation_Ici hρ_int
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((∫ t in (0 : ℝ)..T₀, expAttenuation ρ t) + expAttenuation ρ T₀ / c) 0
    (fun T : ℝ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left 0 T)).mp
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_max_left 0 T)))
    (tendsto_atTop_mono (fun T : ℝ ↦ le_max_right 0 T) tendsto_id) ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT
  rw [max_eq_right (hT₀.trans hT), intervalIntegral.integral_congr
    fun t _ ↦ Real.norm_of_nonneg (expAttenuation_nonneg ρ t)]
  exact intervalIntegral_expAttenuation_le hρ_int hc hT₀ h_ge hT

/-- Convergence of $\int_0^T \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t \to
\int_{[0, \infty)} \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t$ as $T \to \infty$ when $\rho$ is
locally interval-integrable on $[0, \infty)$ and eventually bounded below by $c > 0$. -/
theorem tendsto_intervalIntegral_expAttenuation_atTop {ρ : ℝ → ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_tail : ∃ c > 0, ∀ᶠ s in atTop, c ≤ ρ s) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, expAttenuation ρ t) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), expAttenuation ρ t)) :=
  tendsto_intervalIntegral_Ici_atTop (integrableOn_expAttenuation_Ici hρ_int hρ_tail)

/-- Explicit window-plus-tail upper bound on
$\int_{[0, \infty)} \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t$ when $\rho(s) \ge c > 0$ for all
$s \ge T_0 \ge 0$. -/
theorem integral_Ici_expAttenuation_le {ρ : ℝ → ℝ} {c T₀ : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hc : 0 < c) (hT₀ : 0 ≤ T₀) (h_ge : ∀ s ≥ T₀, c ≤ ρ s) :
    ∫ t in Ici (0 : ℝ), expAttenuation ρ t ≤
      (∫ t in (0 : ℝ)..T₀, expAttenuation ρ t) + expAttenuation ρ T₀ / c :=
  le_of_tendsto (tendsto_intervalIntegral_expAttenuation_atTop hρ_int
    ⟨c, hc, (eventually_ge_atTop T₀).mono h_ge⟩)
    ((eventually_ge_atTop T₀).mono fun _ hT ↦
      intervalIntegral_expAttenuation_le hρ_int hc hT₀ h_ge hT)

/-- Strict derivative of the improper tail integral
$u \mapsto \int_{(u, \infty)} \mathrm{expAttenuation}(\rho, s)\,\mathrm{d}s$ at $t > 0$, bridging
`expAttenuation` with `MeasureTheory.IntegrableOn.hasStrictDerivAt_integral_Ioi`. -/
theorem hasStrictDerivAt_integral_Ioi_expAttenuation {ρ : ℝ → ℝ} {t : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_tail : ∃ c > 0, ∀ᶠ s in atTop, c ≤ ρ s) (ht : 0 < t) :
    HasStrictDerivAt (fun u ↦ ∫ s in Ioi u, expAttenuation ρ s) (-expAttenuation ρ t) t :=
  (((integrableOn_Ici_iff_integrableOn_Ioi).mp
    (integrableOn_expAttenuation_Ici hρ_int hρ_tail)).hasStrictDerivAt_integral_Ioi
    ((continuousOn_expAttenuation_Ici hρ_int).continuousAt (Ici_mem_nhds ht)) ht)

/-- Pointwise derivative of the improper tail integral
$u \mapsto \int_{(u, \infty)} \mathrm{expAttenuation}(\rho, s)\,\mathrm{d}s$ at $t > 0$. -/
theorem hasDerivAt_integral_Ioi_expAttenuation {ρ : ℝ → ℝ} {t : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hρ_tail : ∃ c > 0, ∀ᶠ s in atTop, c ≤ ρ s) (ht : 0 < t) :
    HasDerivAt (fun u ↦ ∫ s in Ioi u, expAttenuation ρ s) (-expAttenuation ρ t) t :=
  (hasStrictDerivAt_integral_Ioi_expAttenuation hρ_int hρ_tail ht).hasDerivAt

private lemma exists_eventually_ge_of_tendsto_pos {ρ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hlim : Tendsto ρ atTop (𝓝 c)) :
    ∃ c' > 0, ∀ᶠ s in atTop, c' ≤ ρ s :=
  ⟨c / 2, half_pos hc, (hlim.eventually (lt_mem_nhds (half_lt_self hc))).mono fun _ hs ↦ hs.le⟩

/-- Pointwise decay $\lim_{t \to \infty} \mathrm{expAttenuation}(\rho, t) = 0$ when $\rho$ is
locally interval-integrable on $[0, \infty)$ and $\lim_{s \to \infty} \rho(s) = c > 0$. -/
theorem tendsto_expAttenuation_atTop_zero_of_tendsto {ρ : ℝ → ℝ} {c : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hc : 0 < c) (hlim : Tendsto ρ atTop (𝓝 c)) :
    Tendsto (expAttenuation ρ) atTop (𝓝 0) :=
  tendsto_expAttenuation_atTop_zero hρ_int (exists_eventually_ge_of_tendsto_pos hc hlim)

/-- Lebesgue integrability of `expAttenuation ρ` on $[0, \infty)$ when $\rho$ is locally
interval-integrable on $[0, \infty)$ and $\lim_{s \to \infty} \rho(s) = c > 0$. -/
theorem integrableOn_expAttenuation_Ici_of_tendsto {ρ : ℝ → ℝ} {c : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hc : 0 < c) (hlim : Tendsto ρ atTop (𝓝 c)) :
    IntegrableOn (expAttenuation ρ) (Ici 0) volume :=
  integrableOn_expAttenuation_Ici hρ_int (exists_eventually_ge_of_tendsto_pos hc hlim)

/-- Convergence of $\int_0^T \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t \to
\int_{[0, \infty)} \mathrm{expAttenuation}(\rho, t)\,\mathrm{d}t$ when
$\lim_{s \to \infty} \rho(s) = c > 0$. -/
theorem tendsto_intervalIntegral_expAttenuation_atTop_of_tendsto {ρ : ℝ → ℝ} {c : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hc : 0 < c) (hlim : Tendsto ρ atTop (𝓝 c)) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, expAttenuation ρ t) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), expAttenuation ρ t)) :=
  tendsto_intervalIntegral_expAttenuation_atTop hρ_int
    (exists_eventually_ge_of_tendsto_pos hc hlim)

/-- Linear-weighted decay $\lim_{T \to \infty} T\,\mathrm{expAttenuation}(\rho, T) = 0$ when
$\rho$ is locally interval-integrable on $[0, \infty)$ and $\lim_{s \to \infty} \rho(s) = c > 0$. -/
theorem tendsto_mul_expAttenuation_atTop_zero_of_tendsto {ρ : ℝ → ℝ} {c : ℝ}
    (hρ_int : ∀ T ≥ 0, IntervalIntegrable ρ volume 0 T)
    (hc : 0 < c) (hlim : Tendsto ρ atTop (𝓝 c)) :
    Tendsto (fun T ↦ T * expAttenuation ρ T) atTop (𝓝 0) :=
  tendsto_mul_expAttenuation_atTop_zero hρ_int (exists_eventually_ge_of_tendsto_pos hc hlim)

end ExponentialAttenuationConvergence
