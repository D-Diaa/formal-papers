module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unit-Circle Fractional-Singularity Jet Algebra and Fourier Coefficient Decay

Calculus and quantitative Fourier-decay theory for complex functions on the punctured unit circle
$\theta \in (0, 2\pi)$ built from finite complex combinations of Laurent trigonometric polynomials
$e^{i k \theta}$ ($k \in \mathbb{Z}$) and principal branch-cut fractional powers
$(1 - e^{i\theta})^{\lambda - j}$ (`Complex.cpow` on `Complex.slitPlane`).

For $m \ge 1$ and $\lambda > m - 1$, ratios $N(\theta) / D(\theta)$ of degree-$0$ elements with
$D$ uniformly bounded below on $(0, 2\pi)$ admit $m$-fold periodic integration by parts against
$e^{-i n \theta}$ with exact boundary-term cancellation at $0^+$ and $(2\pi)^-$. When moreover
$\lambda < m$, a single additional integration by parts on $[\pi / (2n), 2\pi - \pi / (2n)]$ gives
the sharp $O(n^{-1 - \lambda})$ decay bound and absolute summability of the Fourier coefficients.

## Main declarations

* `FourierSeries.integral_exp_I_mul_int`: orthogonality integral for $e^{i k \theta}$ on
  $[0, 2\pi]$.
* `FourierSeries.one_sub_exp_I_mem_slitPlane`, `FourierSeries.norm_one_sub_exp_I_eq`,
  `FourierSeries.div_pi_mul_min_le_sin_half`, `FourierSeries.sin_half_le_half_min`,
  `FourierSeries.two_div_pi_mul_min_le_norm_one_sub_exp_I`,
  `FourierSeries.norm_one_sub_exp_I_le_min`, `FourierSeries.hasDerivAt_one_sub_exp_I_cpow`:
  punctured unit-circle geometry, chord bounds, and branch-cut derivative.
* `FourierSeries.CirclePolyCpow`, `FourierSeries.circlePolyCpow_one_sub_exp_cpow`: graded inductive
  jet algebra with closure under arithmetic, differentiation, equal boundary limits for
  $d < \lambda$, singular growth bounds, and $L^1$ integrability on $[0, 2\pi]$ for
  $d < \lambda + 1$.
* `FourierSeries.circleQuotNum`, `FourierSeries.circleQuotJet`,
  `FourierSeries.circleQuotJet_eq_iteratedDeriv`: recursive quotient jet agreeing with
  `iteratedDeriv k (fun t ↦ N t / D t)` on $(0, 2\pi)$.
* `FourierSeries.integral_div_mul_exp_eq_circleQuotJet`: $m$-fold periodic integration by parts
  for $m \ge 1$ and $\lambda > m - 1$.
* `FourierSeries.exists_norm_integral_div_mul_exp_le`, `FourierSeries.isBigO_integral_div_mul_exp`,
  `FourierSeries.summable_norm_integral_div_mul_exp`,
  `FourierSeries.summable_norm_fourierCoeff_div`: sharp $O(n^{-1 - \lambda})$ decay and summability.
* `FourierSeries.not_circlePolyCpow_inv`,
  `FourierSeries.exists_decay_witness_three_add_sqrt_one_sub_exp`,
  `FourierSeries.not_exists_pos_le_norm_one_sub_exp_I`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped Interval

namespace FourierSeries

/-! ### 1. Punctured Unit-Circle Geometry and Orthogonality -/

private lemma norm_exp_int_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [show (k : ℂ) * (θ : ℂ) * Complex.I = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_nat_mul_I (n : ℕ) (θ : ℝ) :
    ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_exp_neg_nat (n : ℕ) :
    Continuous (fun t : ℝ ↦ Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I)) :=
  ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp

private lemma sin_half_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])

private lemma exp_int_two_pi (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
  rw [show (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
    ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma hasDerivAt_exp_int_mul_I (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I))
      ((k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (k : ℂ) * z * Complex.I) ((k : ℂ) * Complex.I) (θ : ℂ) := by
    simpa [mul_assoc, mul_comm] using
      (((hasDerivAt_id (θ : ℂ)).const_mul (k : ℂ)).mul_const Complex.I)
  simpa [mul_comm, mul_assoc] using hlin.cexp.comp_ofReal

/-- Orthogonality integral $\int_0^{2\pi} e^{i k \theta}\,d\theta = 2\pi\,\delta_{k, 0}$ for any
integer frequency $k \in \mathbb{Z}$. -/
theorem integral_exp_I_mul_int (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [intervalIntegral.integral_const, Complex.real_smul]
  · have hki : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ _ ↦ by
      simpa [mul_div_cancel_left₀ _ hki] using
        (hasDerivAt_exp_int_mul_I k θ).div_const ((k : ℂ) * Complex.I)
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) :=
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 _)]
    push_cast
    rw [exp_int_two_pi k]
    simp

/-- For every $\theta \in (0, 2\pi)$, the complex chord $1 - e^{i\theta}$ has strictly positive real
part and therefore lies in `Complex.slitPlane`. -/
theorem one_sub_exp_I_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcos
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sin_half_pos hθ]

/-- For every $\theta \in [0, 2\pi]$, the chord length satisfies
$\|1 - e^{i\theta}\| = 2 \sin(\theta / 2)$. -/
theorem norm_one_sub_exp_I_eq {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hre : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).im = -Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hhalf := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hhalf
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)), hsin_nn]

/-- Jordan lower bound $\frac{1}{\pi}\min(\theta, 2\pi - \theta) \le \sin(\theta / 2)$ for
$\theta \in [0, 2\pi]$. -/
theorem div_pi_mul_min_le_sin_half {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    min θ (2 * Real.pi - θ) / Real.pi ≤ Real.sin (θ / 2) := by
  rcases le_total θ Real.pi with hle | hge
  · rw [min_eq_left (by linarith)]
    have hj := Real.mul_le_sin (by linarith [hθ.1] : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    linarith [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring]
  · rw [min_eq_right (by linarith)]
    have hj := Real.mul_le_sin (by linarith [hθ.2] : 0 ≤ Real.pi - θ / 2)
      (by linarith : Real.pi - θ / 2 ≤ Real.pi / 2)
    rw [Real.sin_pi_sub] at hj
    linarith [show 2 / Real.pi * (Real.pi - θ / 2) = (2 * Real.pi - θ) / Real.pi by ring]

/-- Upper bound $\sin(\theta / 2) \le \frac{1}{2}\min(\theta, 2\pi - \theta)$ for
$\theta \in [0, 2\pi]$. -/
theorem sin_half_le_half_min {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    Real.sin (θ / 2) ≤ min θ (2 * Real.pi - θ) / 2 := by
  rw [le_div_iff₀ two_pos, le_min_iff]
  refine ⟨by linarith [Real.sin_le (by linarith [hθ.1] : 0 ≤ θ / 2)], ?_⟩
  have h := Real.sin_le (by linarith [hθ.2] : 0 ≤ Real.pi - θ / 2)
  rw [Real.sin_pi_sub] at h; linarith

/-- Lower chord-length bound $\frac{2}{\pi}\min(\theta, 2\pi - \theta) \le \|1 - e^{i\theta}\|$ for
$\theta \in [0, 2\pi]$. -/
theorem two_div_pi_mul_min_le_norm_one_sub_exp_I {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    2 / Real.pi * min θ (2 * Real.pi - θ) ≤ ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  rw [norm_one_sub_exp_I_eq hθ]
  linarith [div_pi_mul_min_le_sin_half hθ,
    show 2 / Real.pi * min θ (2 * Real.pi - θ) = 2 * (min θ (2 * Real.pi - θ) / Real.pi) by ring]

/-- Upper chord-length bound $\|1 - e^{i\theta}\| \le \min(\theta, 2\pi - \theta)$ for
$\theta \in [0, 2\pi]$. -/
theorem norm_one_sub_exp_I_le_min {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ min θ (2 * Real.pi - θ) := by
  rw [norm_one_sub_exp_I_eq hθ]; linarith [sin_half_le_half_min hθ]

/-- Exact derivative of the principal fractional power $\theta \mapsto (1 - e^{i\theta})^s$ on the
punctured circle $\theta \in (0, 2\pi)$ for any complex exponent $s \in \mathbb{C}$. -/
theorem hasDerivAt_one_sub_exp_I_cpow (s : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt (fun t : ℝ ↦ ((1 : ℂ) - Complex.exp ((t : ℂ) * Complex.I)) ^ s)
      (-Complex.I * s * Complex.exp ((θ : ℂ) * Complex.I) *
        ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ (s - 1)) θ := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z * Complex.I) Complex.I (θ : ℂ) := by
    simpa using (hasDerivAt_id (θ : ℂ)).mul_const Complex.I
  have hbase : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - Complex.exp (z * Complex.I))
      (-(Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) (θ : ℂ) := by
    simpa [mul_comm] using h1.cexp.const_sub (1 : ℂ)
  convert (hbase.cpow_const (one_sub_exp_I_mem_slitPlane hθ) (c := s)).comp_ofReal using 1; ring

private lemma norm_one_sub_exp_I_cpow_ofReal (r : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    ‖((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ (r : ℂ)‖ =
      (2 * Real.sin (θ / 2)) ^ r := by
  rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero (one_sub_exp_I_mem_slitPlane hθ)),
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one,
    norm_one_sub_exp_I_eq (Ioo_subset_Icc_self hθ)]

/-! ### 2. Inductive Jet Algebra `CirclePolyCpow` -/

/-- Graded algebra of functions on the punctured circle $(0, 2\pi)$ generated by constants, integer
trigonometric exponentials $e^{i k \theta}$ ($k \in \mathbb{Z}$), and principal branch-cut
fractional powers $(1 - e^{i\theta})^{\lambda - j}$ ($j \in \mathbb{N}$), where the natural-number
index $d$ bounds the total singularity/derivative order. -/
inductive CirclePolyCpow (lam : ℝ) : ℕ → (ℝ → ℂ) → Prop
  | const (c : ℂ) : CirclePolyCpow lam 0 (fun _ ↦ c)
  | exp_int (k : ℤ) :
      CirclePolyCpow lam 0 (fun θ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
  | one_sub_exp_cpow (j : ℕ) :
      CirclePolyCpow lam j (fun θ ↦
        ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((lam - (j : ℝ) : ℝ) : ℂ))
  | add {d : ℕ} {f g : ℝ → ℂ} :
      CirclePolyCpow lam d f → CirclePolyCpow lam d g →
      CirclePolyCpow lam d (fun θ ↦ f θ + g θ)
  | neg {d : ℕ} {f : ℝ → ℂ} :
      CirclePolyCpow lam d f → CirclePolyCpow lam d (fun θ ↦ -f θ)
  | smul {d : ℕ} (c : ℂ) {f : ℝ → ℂ} :
      CirclePolyCpow lam d f → CirclePolyCpow lam d (fun θ ↦ c * f θ)
  | mul {d₁ d₂ : ℕ} {f g : ℝ → ℂ} :
      CirclePolyCpow lam d₁ f → CirclePolyCpow lam d₂ g →
      CirclePolyCpow lam (d₁ + d₂) (fun θ ↦ f θ * g θ)
  | mono {d₁ d₂ : ℕ} {f : ℝ → ℂ} :
      d₁ ≤ d₂ → CirclePolyCpow lam d₁ f → CirclePolyCpow lam d₂ f
  | congr_on {d : ℕ} {f g : ℝ → ℂ} :
      CirclePolyCpow lam d f →
      (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), f θ = g θ) →
      CirclePolyCpow lam d g

/-- Generator membership for $(1 - e^{i\theta})^{\lambda - j}$ at singularity order $j$. -/
theorem circlePolyCpow_one_sub_exp_cpow (lam : ℝ) (j : ℕ) :
    CirclePolyCpow lam j
      (fun θ ↦ ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((lam - (j : ℝ) : ℝ) : ℂ)) :=
  .one_sub_exp_cpow j

/-- Zero function belongs to `CirclePolyCpow lam d` for every order $d \in \mathbb{N}$. -/
theorem CirclePolyCpow.zero {lam : ℝ} {d : ℕ} : CirclePolyCpow lam d (fun _ ↦ 0) :=
  .mono (Nat.zero_le d) (.const 0)

/-- Closure of `CirclePolyCpow lam d` under pointwise subtraction. -/
theorem CirclePolyCpow.sub {lam : ℝ} {d : ℕ} {f g : ℝ → ℂ}
    (hf : CirclePolyCpow lam d f) (hg : CirclePolyCpow lam d g) :
    CirclePolyCpow lam d (fun θ ↦ f θ - g θ) :=
  (hf.add hg.neg).congr_on fun _ _ ↦ (sub_eq_add_neg _ _).symm

/-- Closure of `CirclePolyCpow lam d` under finite sums. -/
theorem CirclePolyCpow.finset_sum {ι : Type*} {lam : ℝ} {d : ℕ} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, CirclePolyCpow lam d (f i)) :
    CirclePolyCpow lam d (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => exact CirclePolyCpow.zero.congr_on fun _ _ ↦ by simp
  | insert a s ha ih =>
    have hsum := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum.congr_on fun θ _ ↦ (Finset.sum_insert (f := fun i ↦ f i θ) ha).symm

/-- Closure of `CirclePolyCpow` under natural-number powers (scaling the singularity order). -/
theorem CirclePolyCpow.pow {lam : ℝ} {d : ℕ} {f : ℝ → ℂ}
    (hf : CirclePolyCpow lam d f) (k : ℕ) :
    CirclePolyCpow lam (k * d) (fun θ ↦ f θ ^ k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact (CirclePolyCpow.const 1).congr_on fun _ _ ↦ (pow_zero _).symm
  | succ k ih =>
    exact ((ih.mul hf).mono (by rw [Nat.succ_mul])).congr_on fun _ _ ↦ (pow_succ _ _).symm

/-- Every function in `CirclePolyCpow lam d` is real-differentiable at every $\theta \in (0, 2\pi)$.
-/
theorem CirclePolyCpow.differentiableAt {lam : ℝ} {d : ℕ} {f : ℝ → ℂ}
    (hf : CirclePolyCpow lam d f) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    DifferentiableAt ℝ f θ := by
  induction hf with
  | const c => exact differentiableAt_const c
  | exp_int k => exact (hasDerivAt_exp_int_mul_I k θ).differentiableAt
  | one_sub_exp_cpow j => exact (hasDerivAt_one_sub_exp_I_cpow _ hθ).differentiableAt
  | add _ _ ihf ihg => exact ihf.add ihg
  | neg _ ih => exact ih.neg
  | smul c _ ih => exact (differentiableAt_const c).mul ih
  | mul _ _ ihf ihg => exact ihf.mul ihg
  | mono _ _ ih => exact ih
  | @congr_on _ f g _ hfg ih =>
    have hev : f =ᶠ[𝓝 θ] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht using hfg t ht
    exact ih.congr_of_eventuallyEq hev.symm

/-- Every function in `CirclePolyCpow lam d` is continuous on $(0, 2\pi)$. -/
theorem CirclePolyCpow.continuousOn {lam : ℝ} {d : ℕ} {f : ℝ → ℂ}
    (hf : CirclePolyCpow lam d f) : ContinuousOn f (Ioo (0 : ℝ) (2 * Real.pi)) :=
  fun _ hθ ↦ (hf.differentiableAt hθ).continuousAt.continuousWithinAt

/-- Derivative closure: if `f` lies in `CirclePolyCpow lam d`, then `deriv f` lies in
`CirclePolyCpow lam (d + 1)`. -/
theorem CirclePolyCpow.deriv {lam : ℝ} {d : ℕ} {f : ℝ → ℂ}
    (hf : CirclePolyCpow lam d f) : CirclePolyCpow lam (d + 1) (_root_.deriv f) := by
  induction hf with
  | const c => exact CirclePolyCpow.zero.congr_on fun θ _ ↦ (deriv_const θ c).symm
  | exp_int k =>
    exact (CirclePolyCpow.mono (Nat.zero_le 1)
      (.smul ((k : ℂ) * Complex.I) (.exp_int k))).congr_on fun θ _ ↦
        (hasDerivAt_exp_int_mul_I k θ).deriv.symm
  | one_sub_exp_cpow j =>
    have hmem : CirclePolyCpow lam (j + 1) (fun θ ↦
        (-Complex.I * ((lam - (j : ℝ) : ℝ) : ℂ)) *
          (Complex.exp ((1 : ℤ) * (θ : ℂ) * Complex.I) *
            ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^
              ((lam - ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ))) :=
      (((CirclePolyCpow.exp_int (lam := lam) 1).mul (.one_sub_exp_cpow (j + 1))).mono
        (by omega)).smul (-Complex.I * ((lam - (j : ℝ) : ℝ) : ℂ))
    refine hmem.congr_on fun θ hθ ↦ ?_
    rw [(hasDerivAt_one_sub_exp_I_cpow _ hθ).deriv,
      show ((lam - ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((lam - (j : ℝ) : ℝ) : ℂ) - 1 by
        push_cast; ring]
    simp only [Int.cast_one, one_mul]; ring
  | @add _ f g hf hg ihf ihg =>
    exact (ihf.add ihg).congr_on fun θ hθ ↦
      (deriv_add (hf.differentiableAt hθ) (hg.differentiableAt hθ)).symm
  | @neg _ f hf ih =>
    exact ih.neg.congr_on fun θ hθ ↦ (hf.differentiableAt hθ).hasDerivAt.neg.deriv.symm
  | @smul _ c f hf ih =>
    exact (ih.smul c).congr_on fun θ hθ ↦ (deriv_const_mul c (hf.differentiableAt hθ)).symm
  | @mul d₁ d₂ f g hf hg ihf ihg =>
    exact (((ihf.mul hg).mono (by omega : d₁ + 1 + d₂ ≤ d₁ + d₂ + 1)).add
      ((hf.mul ihg).mono (by omega : d₁ + (d₂ + 1) ≤ d₁ + d₂ + 1))).congr_on fun θ hθ ↦
      (deriv_mul (hf.differentiableAt hθ) (hg.differentiableAt hθ)).symm
  | mono hle _ ih => exact ih.mono (Nat.add_le_add_right hle 1)
  | @congr_on _ f g _ hfg ih =>
    refine ih.congr_on fun θ hθ ↦ Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht using hfg t ht

private lemma tendsto_cpow_zero_of_pos {r : ℝ} (hr : 0 < r) :
    Tendsto (fun θ : ℝ ↦ ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ (r : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun θ : ℝ ↦ ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ (r : ℂ))
      (𝓝[<] (2 * Real.pi)) (𝓝 0) := by
  have hc : Continuous (fun θ : ℝ ↦ 2 * Real.sin (θ / 2)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ r) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using (Real.continuous_rpow_const hr.le).tendsto 0
  have hv : 2 * Real.sin (2 * Real.pi / 2) = 0 := by
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi, mul_zero]
  constructor <;> rw [tendsto_zero_iff_norm_tendsto_zero]
  · refine (hrpow.comp (by simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with θ hθ
    exact (norm_one_sub_exp_I_cpow_ofReal r hθ).symm
  · refine (hrpow.comp (hv ▸ tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (2 * Real.pi)))).congr'
      ?_
    filter_upwards [Ioo_mem_nhdsLT (mul_pos two_pos Real.pi_pos)] with θ hθ
    exact (norm_one_sub_exp_I_cpow_ofReal r hθ).symm

/-- Equal periodic boundary limits: if `CirclePolyCpow lam d f` and `(d : ℝ) < lam`, then `f` has
the exact same finite limit $L \in \mathbb{C}$ as $\theta \to 0^+$ and as $\theta \to (2\pi)^-$. -/
theorem CirclePolyCpow.exists_tendsto_zero_and_two_pi {lam : ℝ} {d : ℕ} {f : ℝ → ℂ}
    (hf : CirclePolyCpow lam d f) (hd : (d : ℝ) < lam) :
    ∃ L : ℂ, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) ∧ Tendsto f (𝓝[<] (2 * Real.pi)) (𝓝 L) := by
  induction hf with
  | const c => exact ⟨c, tendsto_const_nhds, tendsto_const_nhds⟩
  | exp_int k =>
    have hcont : Continuous (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) :=
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
    have h2 : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact exp_int_two_pi k
    refine ⟨1, ?_, h2 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto _)⟩
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  | one_sub_exp_cpow j => exact ⟨0, tendsto_cpow_zero_of_pos (sub_pos.mpr hd)⟩
  | add _ _ ihf ihg =>
    obtain ⟨Lf, hf0, hf2⟩ := ihf hd; obtain ⟨Lg, hg0, hg2⟩ := ihg hd
    exact ⟨Lf + Lg, hf0.add hg0, hf2.add hg2⟩
  | neg _ ih => obtain ⟨L, h0, h2⟩ := ih hd; exact ⟨-L, h0.neg, h2.neg⟩
  | smul c _ ih => obtain ⟨L, h0, h2⟩ := ih hd; exact ⟨c * L, h0.const_mul c, h2.const_mul c⟩
  | @mul d₁ d₂ _ _ _ _ ihf ihg =>
    obtain ⟨Lf, hf0, hf2⟩ := ihf (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right d₁ d₂)) hd)
    obtain ⟨Lg, hg0, hg2⟩ := ihg (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_left d₂ d₁)) hd)
    exact ⟨Lf * Lg, hf0.mul hg0, hf2.mul hg2⟩
  | mono hle _ ih => exact ih (lt_of_le_of_lt (Nat.cast_le.mpr hle) hd)
  | congr_on _ hfg ih =>
    obtain ⟨L, h0, h2⟩ := ih hd
    refine ⟨L, h0.congr' ?_, h2.congr' ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with θ hθ using hfg θ hθ
    · filter_upwards [Ioo_mem_nhdsLT (mul_pos two_pos Real.pi_pos)] with θ hθ using hfg θ hθ

private lemma min_zero_sub_add_le {lam : ℝ} (hlam : 0 ≤ lam) (d₁ d₂ : ℕ) :
    min (0 : ℝ) (lam - ((d₁ + d₂ : ℕ) : ℝ)) ≤
      min (0 : ℝ) (lam - (d₁ : ℝ)) + min (0 : ℝ) (lam - (d₂ : ℝ)) := by
  push_cast
  rcases le_total (0 : ℝ) (lam - (d₁ : ℝ)) with h1 | h1 <;>
    rcases le_total (0 : ℝ) (lam - (d₂ : ℝ)) with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, zero_add]
    exact (min_le_right _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) d₁])
  · rw [min_eq_right h1, min_eq_left h2, add_zero]
    exact (min_le_right _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) d₂])
  · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)

/-- Unified singular growth bound on $(0, 2\pi)$ for `CirclePolyCpow`: whenever $\lambda \ge 0$,
$\|f(\theta)\| \le C \cdot (\sin(\theta / 2))^{\min(0, \lambda - d)}$. -/
theorem CirclePolyCpow.exists_norm_le_sin_rpow_min {lam : ℝ} (hlam : 0 ≤ lam) {d : ℕ}
    {f : ℝ → ℂ} (hf : CirclePolyCpow lam d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖f θ‖ ≤ C * Real.sin (θ / 2) ^ min (0 : ℝ) (lam - (d : ℝ)) := by
  have hm0 : min (0 : ℝ) lam = 0 := min_eq_left hlam
  induction hf with
  | const c => exact ⟨‖c‖, norm_nonneg c, fun _ _ ↦ by simp [hm0]⟩
  | exp_int k => exact ⟨1, zero_le_one, fun _ _ ↦ by simp [hm0, norm_exp_int_mul_I]⟩
  | one_sub_exp_cpow j =>
    refine ⟨(2 : ℝ) ^ (lam - (j : ℝ)), by positivity, fun θ hθ ↦ ?_⟩
    rw [norm_one_sub_exp_I_cpow_ofReal (lam - (j : ℝ)) hθ,
      Real.mul_rpow zero_le_two (sin_half_pos hθ).le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (sin_half_pos hθ) (Real.sin_le_one _) (min_le_right _ _))
      (by positivity)
  | add _ _ ihf ihg =>
    obtain ⟨Cf, hCf, hbf⟩ := ihf; obtain ⟨Cg, hCg, hbg⟩ := ihg
    exact ⟨Cf + Cg, add_nonneg hCf hCg, fun θ hθ ↦ by
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (hbf θ hθ) (hbg θ hθ)
        _ = _ := by ring⟩
  | neg _ ih =>
    obtain ⟨C, hC, hb⟩ := ih; exact ⟨C, hC, fun θ hθ ↦ by rw [norm_neg]; exact hb θ hθ⟩
  | smul c _ ih =>
    obtain ⟨C, hC, hb⟩ := ih
    exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun θ hθ ↦ by
      rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hb θ hθ) (norm_nonneg c)⟩
  | @mul d₁ d₂ _ _ _ _ ihf ihg =>
    obtain ⟨Cf, hCf, hbf⟩ := ihf; obtain ⟨Cg, hCg, hbg⟩ := ihg
    refine ⟨Cf * Cg, mul_nonneg hCf hCg, fun θ hθ ↦ ?_⟩
    have hs := sin_half_pos hθ
    calc ‖_ * _‖ = ‖_‖ * ‖_‖ := norm_mul _ _
      _ ≤ (Cf * Real.sin (θ / 2) ^ min (0 : ℝ) (lam - (d₁ : ℝ))) *
          (Cg * Real.sin (θ / 2) ^ min (0 : ℝ) (lam - (d₂ : ℝ))) :=
        mul_le_mul (hbf θ hθ) (hbg θ hθ) (norm_nonneg _)
          (mul_nonneg hCf (Real.rpow_nonneg hs.le _))
      _ = (Cf * Cg) * Real.sin (θ / 2) ^
          (min (0 : ℝ) (lam - (d₁ : ℝ)) + min (0 : ℝ) (lam - (d₂ : ℝ))) := by
        rw [Real.rpow_add hs]; ring
      _ ≤ (Cf * Cg) * Real.sin (θ / 2) ^ min (0 : ℝ) (lam - ((d₁ + d₂ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hs (Real.sin_le_one _)
          (min_zero_sub_add_le hlam d₁ d₂)) (mul_nonneg hCf hCg)
  | @mono d₁ d₂ _ hle _ ih =>
    obtain ⟨C, hC, hb⟩ := ih
    exact ⟨C, hC, fun θ hθ ↦ (hb θ hθ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (sin_half_pos hθ) (Real.sin_le_one _)
        (min_le_min_left 0 (sub_le_sub_left (Nat.cast_le.mpr hle) lam))) hC)⟩
  | congr_on _ hfg ih =>
    obtain ⟨C, hC, hb⟩ := ih; exact ⟨C, hC, fun θ hθ ↦ by rw [← hfg θ hθ]; exact hb θ hθ⟩

/-- Singular growth bound against $(\sin(\theta / 2))^{\lambda - d}$ when $0 \le \lambda \le d$. -/
theorem CirclePolyCpow.exists_norm_le_sin_rpow {lam : ℝ} (hlam : 0 ≤ lam) {d : ℕ}
    (hd : lam ≤ (d : ℝ)) {f : ℝ → ℂ} (hf : CirclePolyCpow lam d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖f θ‖ ≤ C * Real.sin (θ / 2) ^ (lam - (d : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hf.exists_norm_le_sin_rpow_min hlam
  exact ⟨C, hC, fun θ hθ ↦ by simpa [min_eq_right (sub_nonpos.mpr hd)] using hb θ hθ⟩

private lemma sin_rpow_le_pi_mul_min_rpow {α θ : ℝ} (hα : α ≤ 0)
    (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Real.sin (θ / 2) ^ α ≤ Real.pi ^ (-α) * (min θ (2 * Real.pi - θ)) ^ α := by
  have hmin_pos : 0 < min θ (2 * Real.pi - θ) := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hrpow := Real.rpow_le_rpow_of_nonpos (div_pos hmin_pos Real.pi_pos)
    (div_pi_mul_min_le_sin_half (Ioo_subset_Icc_self hθ)) hα
  rw [Real.div_rpow hmin_pos.le Real.pi_pos.le] at hrpow
  calc Real.sin (θ / 2) ^ α ≤ (min θ (2 * Real.pi - θ)) ^ α / Real.pi ^ α := hrpow
    _ = Real.pi ^ (-α) * (min θ (2 * Real.pi - θ)) ^ α := by
      rw [Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv, mul_comm]

/-- Singular growth bound against $\min(\theta, 2\pi - \theta)^{\lambda - d}$ when
$0 \le \lambda \le d$. -/
theorem CirclePolyCpow.exists_norm_le_min_rpow {lam : ℝ} (hlam : 0 ≤ lam) {d : ℕ}
    (hd : lam ≤ (d : ℝ)) {f : ℝ → ℂ} (hf : CirclePolyCpow lam d f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖f θ‖ ≤ C * (min θ (2 * Real.pi - θ)) ^ (lam - (d : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hf.exists_norm_le_sin_rpow hlam hd
  refine ⟨C * Real.pi ^ ((d : ℝ) - lam), mul_nonneg hC (by positivity), fun θ hθ ↦ ?_⟩
  have h1 := sin_rpow_le_pi_mul_min_rpow (sub_nonpos.mpr hd) hθ
  rw [neg_sub] at h1
  calc ‖f θ‖ ≤ C * Real.sin (θ / 2) ^ (lam - (d : ℝ)) := hb θ hθ
    _ ≤ C * (Real.pi ^ ((d : ℝ) - lam) * (min θ (2 * Real.pi - θ)) ^ (lam - (d : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 hC
    _ = _ := by ring

private lemma intervalIntegrable_min_rpow {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun θ : ℝ ↦ (min θ (2 * Real.pi - θ)) ^ α) volume 0 (2 * Real.pi) := by
  have hleft : IntervalIntegrable (fun θ : ℝ ↦ (min θ (2 * Real.pi - θ)) ^ α)
      volume 0 Real.pi := by
    refine (intervalIntegral.intervalIntegrable_rpow' hα).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ; rw [min_eq_left (by linarith [hθ.2])]
  have hright : IntervalIntegrable (fun θ : ℝ ↦ (min θ (2 * Real.pi - θ)) ^ α)
      volume Real.pi (2 * Real.pi) := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi)
      hα).comp_sub_left (2 * Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hr
    refine hr.symm.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi)] at hθ
    rw [min_eq_right (by linarith [hθ.1])]
  exact hleft.trans hright

private lemma ae_mem_Ioo_of_mem_uIoc {a b : ℝ} (hab : a < b) :
    ∀ᵐ θ ∂volume, θ ∈ uIoc a b → θ ∈ Ioo a b := by
  have hcompl : ({b} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton b
  filter_upwards [hcompl] with θ hne hmem
  rw [uIoc_of_le hab.le] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

private lemma intervalIntegrable_of_norm_le_sin_rpow {f : ℝ → ℂ} {α C : ℝ}
    (hα_lo : -1 < α) (hα_hi : α ≤ 0) (hC : 0 ≤ C)
    (hcont : ContinuousOn f (Ioo (0 : ℝ) (2 * Real.pi)))
    (hbound : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖f θ‖ ≤ C * Real.sin (θ / 2) ^ α) :
    IntervalIntegrable f volume 0 (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hdom : IntervalIntegrable
      (fun θ : ℝ ↦ (C * Real.pi ^ (-α)) * (min θ (2 * Real.pi - θ)) ^ α) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_min_rpow hα_lo).const_mul _
  have hmeas : AEStronglyMeasurable f (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
    have h1 : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hrest : volume.restrict (uIoc (0 : ℝ) (2 * Real.pi)) =
        volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)) := by
      rw [uIoc_of_le h2pi.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rwa [hrest]
  refine hdom.mono_fun' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (ae_mem_Ioo_of_mem_uIoc h2pi)] with θ hmem hθ_imp
  have hθ := hθ_imp hmem
  calc ‖f θ‖ ≤ C * Real.sin (θ / 2) ^ α := hbound θ hθ
    _ ≤ C * (Real.pi ^ (-α) * (min θ (2 * Real.pi - θ)) ^ α) :=
      mul_le_mul_of_nonneg_left (sin_rpow_le_pi_mul_min_rpow hα_hi hθ) hC
    _ = _ := by ring

/-- $L^1$ integrability on $[0, 2\pi]$ for `CirclePolyCpow`: whenever $0 \le \lambda$ and
$(d : \mathbb{R}) < \lambda + 1$, every `f` with `CirclePolyCpow lam d f` is interval-integrable on
$[0, 2\pi]$. -/
theorem CirclePolyCpow.intervalIntegrable {lam : ℝ} (hlam : 0 ≤ lam) {d : ℕ}
    (hd : (d : ℝ) < lam + 1) {f : ℝ → ℂ} (hf : CirclePolyCpow lam d f) :
    IntervalIntegrable f volume 0 (2 * Real.pi) := by
  obtain ⟨C, hC, hb⟩ := hf.exists_norm_le_sin_rpow_min hlam
  exact intervalIntegrable_of_norm_le_sin_rpow
    (lt_min (by norm_num) (by linarith)) (min_le_left _ _) hC hf.continuousOn hb

/-! ### 3. Quotient Jet Calculus `circleQuotJet` -/

/-- Recursive numerator $P_k$ in the representation $(N / D)^{(k)} = P_k / D^{k + 1}$:
$P_0 = N$ and $P_{k + 1} = P_k' D - (k + 1) P_k D'$. -/
def circleQuotNum (N D : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => N
  | k + 1 => fun θ ↦
      deriv (circleQuotNum N D k) θ * D θ -
        ((k + 1 : ℕ) : ℂ) * circleQuotNum N D k θ * deriv D θ

/-- Zero-order evaluation of `circleQuotNum`. -/
@[simp, grind =] lemma circleQuotNum_zero (N D : ℝ → ℂ) :
    circleQuotNum N D 0 = N := by rfl

/-- Recursive step evaluation of `circleQuotNum`. -/
@[simp, grind =] lemma circleQuotNum_succ (N D : ℝ → ℂ) (k : ℕ) (θ : ℝ) :
    circleQuotNum N D (k + 1) θ =
      deriv (circleQuotNum N D k) θ * D θ -
        ((k + 1 : ℕ) : ℂ) * circleQuotNum N D k θ * deriv D θ := by rfl

/-- Explicit $k$-th quotient jet $Q_k(\theta) = P_k(\theta) / D(\theta)^{k + 1}$, representing
$\frac{d^k}{d\theta^k}(N(\theta) / D(\theta))$ on $(0, 2\pi)$ wherever $D$ is nonvanishing and
$N, D \in \mathrm{CirclePolyCpow}(\lambda, 0)$. -/
def circleQuotJet (N D : ℝ → ℂ) (k : ℕ) (θ : ℝ) : ℂ :=
  circleQuotNum N D k θ / D θ ^ (k + 1)

/-- Function-level definitional formula for `circleQuotJet`. -/
lemma circleQuotJet_def (N D : ℝ → ℂ) (k : ℕ) :
    circleQuotJet N D k = fun θ ↦ circleQuotNum N D k θ / D θ ^ (k + 1) := by rfl

/-- Pointwise evaluation formula for `circleQuotJet`. -/
@[simp, grind =] lemma circleQuotJet_apply (N D : ℝ → ℂ) (k : ℕ) (θ : ℝ) :
    circleQuotJet N D k θ = circleQuotNum N D k θ / D θ ^ (k + 1) := by rfl

/-- Base-order simplification `circleQuotJet N D 0 θ = N θ / D θ`. -/
lemma circleQuotJet_zero (N D : ℝ → ℂ) (θ : ℝ) :
    circleQuotJet N D 0 θ = N θ / D θ := by simp [circleQuotJet_apply]

/-- For $N, D$ of singularity order $0$, the recursive numerator `circleQuotNum N D k` belongs to
`CirclePolyCpow lam k`. -/
theorem circlePolyCpow_circleQuotNum {lam : ℝ} {N D : ℝ → ℂ}
    (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D) (k : ℕ) :
    CirclePolyCpow lam k (circleQuotNum N D k) := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    have h1 := (ih.deriv.mul hD).mono (by omega : k + 1 + 0 ≤ k + 1)
    have h2 := (((ih.mul hD.deriv).smul ((k + 1 : ℕ) : ℂ)).mono
      (by omega : k + 1 ≤ k + 1)).congr_on (g := fun θ ↦
        ((k + 1 : ℕ) : ℂ) * circleQuotNum N D k θ * deriv D θ) fun _ _ ↦ by ring
    exact (h1.sub h2).congr_on fun _ _ ↦ rfl

/-- Differentiability step: on $(0, 2\pi)$, wherever $D(\theta) \neq 0$, the derivative of
`circleQuotJet N D k` is `circleQuotJet N D (k + 1)`. -/
theorem hasDerivAt_circleQuotJet {lam : ℝ} {N D : ℝ → ℂ}
    (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hD_ne : D θ ≠ 0) (k : ℕ) :
    HasDerivAt (circleQuotJet N D k) (circleQuotJet N D (k + 1) θ) θ := by
  have hP_diff := ((circlePolyCpow_circleQuotNum hN hD k).differentiableAt hθ).hasDerivAt
  have hD_diff := (hD.differentiableAt hθ).hasDerivAt
  have hpow : HasDerivAt (fun t ↦ D t ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * D θ ^ k * deriv D θ) θ := by
    simpa [Nat.add_sub_cancel] using hD_diff.fun_pow (k + 1)
  have hq : HasDerivAt (circleQuotJet N D k)
      ((deriv (circleQuotNum N D k) θ * D θ ^ (k + 1) -
          circleQuotNum N D k θ * (((k + 1 : ℕ) : ℂ) * D θ ^ k * deriv D θ)) /
        (D θ ^ (k + 1)) ^ 2) θ := by
    rw [circleQuotJet_def]; exact hP_diff.fun_div hpow (pow_ne_zero (k + 1) hD_ne)
  convert hq using 1
  rw [circleQuotJet_apply, circleQuotNum_succ]
  have hne1 := pow_ne_zero (k + 1) hD_ne
  have hp2 : D θ ^ (k + 2) = D θ ^ k * D θ ^ 2 := by rw [← pow_add]
  rw [div_eq_div_iff (pow_ne_zero (k + 2) hD_ne) (pow_ne_zero 2 hne1), pow_succ (D θ) k, hp2]
  ring

/-- On $(0, 2\pi)$, whenever $D$ is nonvanishing everywhere on $(0, 2\pi)$, `circleQuotJet N D k`
agrees identically with `iteratedDeriv k (fun t ↦ N t / D t)`. -/
theorem circleQuotJet_eq_iteratedDeriv {lam : ℝ} {N D : ℝ → ℂ}
    (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_ne : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), D θ ≠ 0) (k : ℕ) :
    ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      circleQuotJet N D k θ = iteratedDeriv k (fun t ↦ N t / D t) θ := by
  induction k with
  | zero => intro θ _; rw [iteratedDeriv_zero, circleQuotJet_zero]
  | succ k ih =>
    intro θ hθ; rw [iteratedDeriv_succ]
    have heq_ev : circleQuotJet N D k =ᶠ[𝓝 θ] iteratedDeriv k (fun t ↦ N t / D t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht using ih t ht
    rw [← heq_ev.deriv_eq, (hasDerivAt_circleQuotJet hN hD hθ (hD_ne θ hθ) k).deriv]

/-- Equal periodic boundary limits for `circleQuotJet N D k` whenever $(k : \mathbb{R}) < \lambda$
and $D$ is uniformly bounded below by $c_0 > 0$ on $(0, 2\pi)$. -/
theorem exists_tendsto_circleQuotJet {lam : ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) {k : ℕ} (hk : (k : ℝ) < lam) :
    ∃ L : ℂ, Tendsto (circleQuotJet N D k) (𝓝[>] (0 : ℝ)) (𝓝 L) ∧
      Tendsto (circleQuotJet N D k) (𝓝[<] (2 * Real.pi)) (𝓝 L) := by
  obtain ⟨LP, hP0, hP2⟩ :=
    (circlePolyCpow_circleQuotNum hN hD k).exists_tendsto_zero_and_two_pi hk
  obtain ⟨LD, hD0, hD2⟩ := hD.exists_tendsto_zero_and_two_pi
    (by simpa using lt_of_le_of_lt (Nat.cast_nonneg k) hk)
  have hLD_ne : LD ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀ (ge_of_tendsto hD0.norm (by
    filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with θ hθ using hD_lb θ hθ)))
  have hpow_ne := pow_ne_zero (k + 1) hLD_ne
  exact ⟨LP / LD ^ (k + 1), hP0.div (hD0.pow (k + 1)) hpow_ne, hP2.div (hD2.pow (k + 1)) hpow_ne⟩

private lemma norm_circleQuotJet_le_div {c₀ : ℝ} (hc₀ : 0 < c₀) {N D : ℝ → ℂ} {k : ℕ}
    {θ B : ℝ} (hD_lb : c₀ ≤ ‖D θ‖) (hP : ‖circleQuotNum N D k θ‖ ≤ B) :
    ‖circleQuotJet N D k θ‖ ≤ B / c₀ ^ (k + 1) := by
  rw [circleQuotJet_apply, norm_div, norm_pow]
  calc ‖circleQuotNum N D k θ‖ / ‖D θ‖ ^ (k + 1)
      ≤ ‖circleQuotNum N D k θ‖ / c₀ ^ (k + 1) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hc₀ _)
          (pow_le_pow_left₀ hc₀.le hD_lb _)
    _ ≤ B / c₀ ^ (k + 1) := div_le_div_of_nonneg_right hP (pow_nonneg hc₀.le _)

/-- Unified singular growth bound for `circleQuotJet N D k` on $(0, 2\pi)$. -/
theorem exists_norm_circleQuotJet_le_sin_rpow_min {lam : ℝ} (hlam : 0 ≤ lam) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖circleQuotJet N D k θ‖ ≤ C * Real.sin (θ / 2) ^ min (0 : ℝ) (lam - (k : ℝ)) := by
  obtain ⟨CP, hCP, hbP⟩ := (circlePolyCpow_circleQuotNum hN hD k).exists_norm_le_sin_rpow_min hlam
  exact ⟨CP / c₀ ^ (k + 1), div_nonneg hCP (pow_nonneg hc₀.le _), fun θ hθ ↦ by
    simpa [div_mul_eq_mul_div] using norm_circleQuotJet_le_div hc₀ (hD_lb θ hθ) (hbP θ hθ)⟩

/-- Singular growth bound against $(\sin(\theta / 2))^{\lambda - k}$ for `circleQuotJet N D k` when
$0 \le \lambda \le k$. -/
theorem exists_norm_circleQuotJet_le_sin_rpow {lam : ℝ} (hlam : 0 ≤ lam) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) {k : ℕ} (hk : lam ≤ (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖circleQuotJet N D k θ‖ ≤ C * Real.sin (θ / 2) ^ (lam - (k : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_circleQuotJet_le_sin_rpow_min hlam hc₀ hN hD hD_lb k
  exact ⟨C, hC, fun θ hθ ↦ by simpa [min_eq_right (sub_nonpos.mpr hk)] using hb θ hθ⟩

/-- Singular growth bound against $\min(\theta, 2\pi - \theta)^{\lambda - k}$ for
`circleQuotJet N D k` when $0 \le \lambda \le k$. -/
theorem exists_norm_circleQuotJet_le_min_rpow {lam : ℝ} (hlam : 0 ≤ lam) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) {k : ℕ} (hk : lam ≤ (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖circleQuotJet N D k θ‖ ≤ C * (min θ (2 * Real.pi - θ)) ^ (lam - (k : ℝ)) := by
  obtain ⟨CP, hCP, hbP⟩ := (circlePolyCpow_circleQuotNum hN hD k).exists_norm_le_min_rpow hlam hk
  exact ⟨CP / c₀ ^ (k + 1), div_nonneg hCP (pow_nonneg hc₀.le _), fun θ hθ ↦ by
    simpa [div_mul_eq_mul_div] using norm_circleQuotJet_le_div hc₀ (hD_lb θ hθ) (hbP θ hθ)⟩

/-- Continuity of `circleQuotJet N D k` on $(0, 2\pi)$ when $D$ does not vanish on $(0, 2\pi)$. -/
theorem continuousOn_circleQuotJet {lam : ℝ} {N D : ℝ → ℂ}
    (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_ne : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), D θ ≠ 0) (k : ℕ) :
    ContinuousOn (circleQuotJet N D k) (Ioo (0 : ℝ) (2 * Real.pi)) :=
  fun θ hθ ↦ (hasDerivAt_circleQuotJet hN hD hθ (hD_ne θ hθ) k).continuousAt.continuousWithinAt

/-- Interval integrability of `circleQuotJet N D k` on $[0, 2\pi]$ whenever $0 \le \lambda$ and
$(k : \mathbb{R}) < \lambda + 1$. -/
theorem intervalIntegrable_circleQuotJet {lam : ℝ} (hlam : 0 ≤ lam) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) {k : ℕ} (hk : (k : ℝ) < lam + 1) :
    IntervalIntegrable (circleQuotJet N D k) volume 0 (2 * Real.pi) := by
  have hD_ne : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), D θ ≠ 0 := fun θ hθ ↦
    norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hD_lb θ hθ))
  obtain ⟨C, hC, hb⟩ := exists_norm_circleQuotJet_le_sin_rpow_min hlam hc₀ hN hD hD_lb k
  exact intervalIntegrable_of_norm_le_sin_rpow
    (lt_min (by norm_num) (by linarith)) (min_le_left _ _) hC
    (continuousOn_circleQuotJet hN hD hD_ne k) hb

/-! ### 4. Iterated Periodic Integration by Parts -/

private lemma tendsto_two_pi_sub :
    Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝[<] (2 * Real.pi)) := by
  have h0 : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi - 0)) :=
    tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  rw [sub_zero] at h0
  refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using sub_lt_self _ hε

private lemma hasDerivAt_exp_neg_nat_div (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) /
        (-(n : ℂ) * Complex.I))
      (Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) θ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : HasDerivAt (fun z : ℂ ↦ -(n : ℂ) * z * Complex.I) (-(n : ℂ) * Complex.I)
      (θ : ℂ) := by
    simpa [mul_assoc, mul_comm] using
      (((hasDerivAt_id (θ : ℂ)).const_mul (-(n : ℂ))).mul_const Complex.I)
  convert (hlin.cexp.comp_ofReal).div_const (-(n : ℂ) * Complex.I) using 1
  field_simp [hn0, Complex.I_ne_zero]

private lemma ibp_compact_exp {g g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ θ ∈ Icc a b, HasDerivAt g (g' θ) θ)
    (hg'_int : IntervalIntegrable g' volume a b) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in a..b, g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
      (g a * Complex.exp (-(n : ℂ) * (a : ℂ) * Complex.I) -
        g b * Complex.exp (-(n : ℂ) * (b : ℂ) * Complex.I)) / ((n : ℂ) * Complex.I) +
      (1 / ((n : ℂ) * Complex.I)) *
        ∫ θ in a..b, g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hni : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (v := fun t ↦ Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) / (-(n : ℂ) * Complex.I))
    (fun θ hθ ↦ hdiff θ (by rwa [uIcc_of_le hab] at hθ))
    (fun θ _ ↦ hasDerivAt_exp_neg_nat_div n hn θ)
    hg'_int ((continuous_exp_neg_nat n).intervalIntegrable a b)]
  have hsub : ∫ θ in a..b, g' θ *
      (Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) / (-(n : ℂ) * Complex.I)) =
      (1 / (-(n : ℂ) * Complex.I)) *
        ∫ θ in a..b, g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
  rw [hsub]; field_simp [hni]; ring

private lemma tendsto_integral_shrink {h : ℝ → ℂ}
    (hh : IntervalIntegrable h volume 0 (2 * Real.pi)) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in ε..(2 * Real.pi - ε), h θ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)) := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_on : IntegrableOn h (uIcc (0 : ℝ) (2 * Real.pi)) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h2pi_nn).mp hh).congr_set_ae
      (by rw [uIcc_of_le h2pi_nn])
  have hprim : ContinuousOn (fun x : ℝ ↦ ∫ θ in (0 : ℝ)..x, h θ) (Icc (0 : ℝ) (2 * Real.pi)) := by
    simpa [uIcc_of_le h2pi_nn] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 2 * Real.pi) hint_on
  have hleft : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..ε, h θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc (0 : ℝ) (2 * Real.pi)] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have h0 : (∫ θ in (0 : ℝ)..(0 : ℝ), h θ) = 0 := intervalIntegral.integral_same
    exact h0 ▸ (hprim 0 ⟨le_rfl, h2pi_nn⟩).tendsto.comp ht
  have hright : Tendsto (fun ε : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi - ε), h θ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ)) := by
    have ht : Tendsto (fun ε : ℝ ↦ 2 * Real.pi - ε) (𝓝[>] (0 : ℝ))
        (𝓝[Icc (0 : ℝ) (2 * Real.pi)] (2 * Real.pi)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_two_pi_sub.mono_right nhdsWithin_le_nhds, by
        filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos Real.pi_pos)] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
    exact (hprim (2 * Real.pi) ⟨h2pi_nn, le_rfl⟩).tendsto.comp ht
  have hev : (fun ε : ℝ ↦ ∫ θ in ε..(2 * Real.pi - ε), h θ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi - ε), h θ) - (∫ θ in (0 : ℝ)..ε, h θ) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have h1 : IntervalIntegrable h volume 0 ε := hh.mono_set (uIcc_subset_uIcc_left
      (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩)))
    have h2 : IntervalIntegrable h volume ε (2 * Real.pi - ε) := hh.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩))
      (mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)))
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 h2)
  simpa using (hright.sub hleft).congr' hev.symm

private lemma periodic_ibp_step {g g' : ℝ → ℂ} {L : ℂ}
    (hdiff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' θ) θ)
    (h0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 L)) (h2pi : Tendsto g (𝓝[<] (2 * Real.pi)) (𝓝 L))
    (hg_int : IntervalIntegrable g volume 0 (2 * Real.pi))
    (hg'_int : IntervalIntegrable g' volume 0 (2 * Real.pi)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
      (1 / ((n : ℂ) * Complex.I)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hcont_e := continuous_exp_neg_nat n
  have hlhs := tendsto_integral_shrink (hg_int.mul_continuousOn hcont_e.continuousOn)
  have hint_rhs :=
    (tendsto_integral_shrink (hg'_int.mul_continuousOn hcont_e.continuousOn)).const_mul
      (1 / ((n : ℂ) * Complex.I))
  have he0 : Tendsto (fun ε : ℝ ↦ Complex.exp (-(n : ℂ) * (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont_e.tendsto 0)
  have he2pi : Tendsto (fun ε : ℝ ↦
      Complex.exp (-(n : ℂ) * ((2 * Real.pi - ε : ℝ) : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hv : Complex.exp (-(n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; simpa using exp_int_two_pi (-(n : ℤ))
    exact hv ▸ (hcont_e.tendsto (2 * Real.pi)).comp
      (tendsto_two_pi_sub.mono_right nhdsWithin_le_nhds)
  have hbdy : Tendsto (fun ε : ℝ ↦
      (g ε * Complex.exp (-(n : ℂ) * (ε : ℂ) * Complex.I) -
        g (2 * Real.pi - ε) *
          Complex.exp (-(n : ℂ) * ((2 * Real.pi - ε : ℝ) : ℂ) * Complex.I)) /
        ((n : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub := (h0.mul he0).sub ((h2pi.comp tendsto_two_pi_sub).mul he2pi)
    simp only [mul_one, sub_self] at hsub
    simpa [zero_div] using hsub.div_const ((n : ℂ) * Complex.I)
  have hrhs := hbdy.add hint_rhs
  rw [zero_add] at hrhs
  refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  exact (ibp_compact_exp (by linarith [hε.2])
    (fun θ hθ ↦ hdiff θ ⟨lt_of_lt_of_le hε.1 hθ.1, lt_of_le_of_lt hθ.2 (by linarith [hε.1])⟩)
    (hg'_int.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (Or.inl ⟨hε.1.le, by linarith [hε.2, Real.pi_pos]⟩))
      (mem_uIcc.mpr (Or.inl ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1]⟩)))) hn).symm

/-- **$m$-fold Integration by Parts on the Punctured Circle**: for $m \ge 1$, $\lambda > m - 1$,
degree-$0$ elements $N, D \in \mathrm{CirclePolyCpow}(\lambda, 0)$ with uniform lower bound
$\|D(\theta)\| \ge c_0 > 0$ on $(0, 2\pi)$, and any integer frequency $n \ge 1$,
$\int_0^{2\pi} \frac{N(\theta)}{D(\theta)} e^{-in\theta}\,d\theta =
\frac{1}{(i n)^m} \int_0^{2\pi} Q_m(\theta)\,e^{-in\theta}\,d\theta$.
No upper bound on $\lambda$ is required. -/
theorem integral_div_mul_exp_eq_circleQuotJet {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam_lo : (m : ℝ) - 1 < lam) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N θ / D θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
      (1 / ((n : ℂ) * Complex.I) ^ m) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          circleQuotJet N D m θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hlam_pos : 0 < lam := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hD_ne : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), D θ ≠ 0 := fun θ hθ ↦
    norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hD_lb θ hθ))
  suffices hstep : ∀ k ≤ m,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (N θ / D θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) =
        (1 / ((n : ℂ) * Complex.I) ^ k) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            circleQuotJet N D k θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) from
    hstep m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    have hk_lt : (k : ℝ) < lam := by push_cast at hk_le; linarith
    obtain ⟨L, h0, h2pi⟩ := exists_tendsto_circleQuotJet hc₀ hN hD hD_lb hk_lt
    have hstep1 := periodic_ibp_step
      (fun θ hθ ↦ hasDerivAt_circleQuotJet hN hD hθ (hD_ne θ hθ) k) h0 h2pi
      (intervalIntegrable_circleQuotJet hlam_pos.le hc₀ hN hD hD_lb (k := k) (by linarith))
      (intervalIntegrable_circleQuotJet hlam_pos.le hc₀ hN hD hD_lb (k := k + 1) (by linarith)) hn
    rw [ih (Nat.le_of_succ_le hk), hstep1, ← mul_assoc]; congr 1
    rw [one_div_mul_one_div, pow_succ]

/-! ### 5. Sharp $O(n^{-1 - \lambda})$ Fourier Coefficient Decay and Summability -/

private lemma norm_integral_pair_le_rpow {h : ℝ → ℂ} {C β a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hint : IntervalIntegrable (fun u : ℝ ↦ u ^ β) volume a b)
    (hbd : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖h θ‖ ≤ C * (min θ (2 * Real.pi - θ)) ^ β) :
    ‖∫ θ in a..b, h θ‖ ≤ C * ∫ u in a..b, u ^ β ∧
      ‖∫ θ in (2 * Real.pi - b)..(2 * Real.pi - a), h θ‖ ≤ C * ∫ u in a..b, u ^ β := by
  have h1 : ∀ {g : ℝ → ℂ}, (∀ θ ∈ Ioo a b, ‖g θ‖ ≤ C * θ ^ β) →
      ‖∫ θ in a..b, g θ‖ ≤ C * ∫ u in a..b, u ^ β := fun {g} hg ↦ by
    calc ‖∫ θ in a..b, g θ‖
        ≤ ∫ u in a..b, C * u ^ β := by
          refine intervalIntegral.norm_integral_le_of_norm_le hab.le ?_ (hint.const_mul C)
          filter_upwards [ae_mem_Ioo_of_mem_uIoc hab] with u hu hmem
          exact hg u (hu (by rwa [uIoc_of_le hab.le]))
      _ = C * ∫ u in a..b, u ^ β := intervalIntegral.integral_const_mul _ _
  refine ⟨h1 fun θ hθ ↦ ?_, ?_⟩
  · have h' := hbd θ ⟨lt_of_le_of_lt ha hθ.1, by linarith [hθ.2]⟩
    rwa [min_eq_left (by linarith [hθ.2])] at h'
  · rw [← intervalIntegral.integral_comp_sub_left h (2 * Real.pi) (a := a) (b := b)]
    refine h1 fun u hu ↦ ?_
    have h' := hbd (2 * Real.pi - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rwa [show 2 * Real.pi - (2 * Real.pi - u) = u by ring, min_eq_right (by linarith [hu.2])] at h'

private lemma integral_rpow_delta_to_pi_le {α δ : ℝ} (hα : α < 0) (hδ0 : 0 < δ)
    (hδpi : δ ≤ Real.pi) : ∫ θ in δ..Real.pi, θ ^ (α - 1) ≤ δ ^ α / (-α) := by
  have h0_nmem : (0 : ℝ) ∉ uIcc δ Real.pi := by
    rw [uIcc_of_le hδpi, mem_Icc, not_and_or]; left; linarith
  rw [integral_rpow (Or.inr ⟨by linarith, h0_nmem⟩), show α - 1 + 1 = α by ring]
  have hpi_pos : 0 < Real.pi ^ α := Real.rpow_pos_of_pos Real.pi_pos α
  rw [show (Real.pi ^ α - δ ^ α) / α = (δ ^ α - Real.pi ^ α) / (-α) by field_simp [hα.ne]; ring]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma norm_integral_mid_le {Q Q' : ℝ → ℂ} {A B α δ : ℝ} {n : ℕ}
    (hB : 0 ≤ B) (hα : α < 0) (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hn : 1 ≤ n)
    (hdiff : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt Q (Q' θ) θ)
    (hcont' : ContinuousOn Q' (Ioo (0 : ℝ) (2 * Real.pi)))
    (hQb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ‖Q θ‖ ≤ A * (min θ (2 * Real.pi - θ)) ^ α)
    (hQ'b : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖Q' θ‖ ≤ B * (min θ (2 * Real.pi - θ)) ^ (α - 1)) :
    ‖∫ θ in δ..(2 * Real.pi - δ), Q θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      (2 * A + 2 * B / (-α)) * δ ^ α / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ∀ θ ∈ Icc δ (2 * Real.pi - δ), θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun θ hθ ↦
    ⟨lt_of_lt_of_le hδ0 hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩
  have hcont_sub : ContinuousOn Q' (uIcc δ (2 * Real.pi - δ)) :=
    hcont'.mono fun θ hθ ↦ hsub θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  rw [ibp_compact_exp (by linarith) (fun θ hθ ↦ hdiff θ (hsub θ hθ))
    (hcont_sub.intervalIntegrable (μ := volume)) hn]
  have hni_norm : ‖(n : ℂ) * Complex.I‖ = (n : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  have hQδ : ‖Q δ‖ ≤ A * δ ^ α := by
    have h := hQb δ ⟨hδ0, by linarith⟩; rwa [min_eq_left (by linarith)] at h
  have hQ2δ : ‖Q (2 * Real.pi - δ)‖ ≤ A * δ ^ α := by
    have h := hQb (2 * Real.pi - δ) ⟨by linarith, by linarith⟩
    rwa [show 2 * Real.pi - (2 * Real.pi - δ) = δ by ring, min_eq_right (by linarith)] at h
  have hbdy : ‖(Q δ * Complex.exp (-(n : ℂ) * (δ : ℂ) * Complex.I) -
        Q (2 * Real.pi - δ) * Complex.exp (-(n : ℂ) * ((2 * Real.pi - δ : ℝ) : ℂ) * Complex.I)) /
        ((n : ℂ) * Complex.I)‖ ≤ 2 * A * δ ^ α / (n : ℝ) := by
    rw [norm_div, hni_norm]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc ‖_ - _‖ ≤ ‖Q δ * _‖ + ‖Q (2 * Real.pi - δ) * _‖ := norm_sub_le _ _
      _ = ‖Q δ‖ + ‖Q (2 * Real.pi - δ)‖ := by
          rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one, norm_mul, norm_exp_neg_nat_mul_I, mul_one]
      _ ≤ 2 * A * δ ^ α := by linarith
  let g : ℝ → ℂ := fun θ ↦ Q' θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  have hg_int : IntervalIntegrable g volume δ (2 * Real.pi - δ) :=
    (hcont_sub.mul (continuous_exp_neg_nat n).continuousOn).intervalIntegrable
  have hgl : IntervalIntegrable g volume δ Real.pi :=
    hg_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hδpi.le, by linarith⟩)))
  have hgr : IntervalIntegrable g volume Real.pi (2 * Real.pi - δ) :=
    hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hδpi.le, by linarith⟩)))
  have hr_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume δ Real.pi :=
    (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ by
      rw [uIcc_of_le hδpi.le] at hu; exact Or.inl (lt_of_lt_of_le hδ0 hu.1).ne').intervalIntegrable
  obtain ⟨hM1, hM2⟩ := norm_integral_pair_le_rpow (h := g) hδ0.le hδpi le_rfl hr_int
    fun θ hθ ↦ by dsimp [g]; rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one]; exact hQ'b θ hθ
  rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at hM2
  have hI_le := integral_rpow_delta_to_pi_le hα hδ0 hδpi.le
  have hM : ‖∫ θ in δ..(2 * Real.pi - δ), g θ‖ ≤ 2 * B * (δ ^ α / (-α)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hgl hgr]
    calc ‖_ + _‖ ≤ ‖∫ θ in δ..Real.pi, g θ‖ + ‖∫ θ in Real.pi..(2 * Real.pi - δ), g θ‖ :=
          norm_add_le _ _
      _ ≤ B * (∫ u in δ..Real.pi, u ^ (α - 1)) + B * (∫ u in δ..Real.pi, u ^ (α - 1)) :=
          add_le_add hM1 hM2
      _ ≤ B * (δ ^ α / (-α)) + B * (δ ^ α / (-α)) :=
          add_le_add (mul_le_mul_of_nonneg_left hI_le hB) (mul_le_mul_of_nonneg_left hI_le hB)
      _ = 2 * B * (δ ^ α / (-α)) := by ring
  have hint : ‖(1 / ((n : ℂ) * Complex.I)) * ∫ θ in δ..(2 * Real.pi - δ), g θ‖ ≤
      (2 * B / (-α)) * δ ^ α / (n : ℝ) := by
    rw [norm_mul, norm_div, norm_one, hni_norm, one_div]
    calc (n : ℝ)⁻¹ * ‖∫ θ in δ..(2 * Real.pi - δ), g θ‖
        ≤ (n : ℝ)⁻¹ * (2 * B * (δ ^ α / (-α))) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = (2 * B / (-α)) * δ ^ α / (n : ℝ) := by ring
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 2 * A * δ ^ α / (n : ℝ) + (2 * B / (-α)) * δ ^ α / (n : ℝ) := add_le_add hbdy hint
    _ = (2 * A + 2 * B / (-α)) * δ ^ α / (n : ℝ) := by ring

/-- **Sharp $O(n^{-1 - \lambda})$ Fourier Decay Theorem**: for $m \ge 1$, $m - 1 < \lambda < m$,
degree-$0$ elements $N, D \in \mathrm{CirclePolyCpow}(\lambda, 0)$ with uniform lower bound
$\|D(\theta)\| \ge c_0 > 0$ on $(0, 2\pi)$, there exists $C > 0$ such that for every $n \ge 1$,
$\left\|\int_0^{2\pi} \frac{N(\theta)}{D(\theta)} e^{-i n \theta}\,d\theta\right\| \le
C\,n^{-1 - \lambda}$. -/
theorem exists_norm_integral_div_mul_exp_le {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam_lo : (m : ℝ) - 1 < lam) (hlam_hi : lam < (m : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (N θ / D θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        C * (n : ℝ) ^ (-1 - lam) := by
  have hlam_pos : 0 < lam := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hD_ne : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), D θ ≠ 0 := fun θ hθ ↦
    norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hD_lb θ hθ))
  set α : ℝ := lam - (m : ℝ)
  have hα_lo : -1 < α := by linarith
  have hα_hi : α < 0 := by linarith
  obtain ⟨A, hA_nn, hAb⟩ :=
    exists_norm_circleQuotJet_le_min_rpow hlam_pos.le hc₀ hN hD hD_lb hlam_hi.le
  obtain ⟨B, hB_nn, hBb⟩ := exists_norm_circleQuotJet_le_min_rpow hlam_pos.le hc₀ hN hD hD_lb
    (by push_cast; linarith : lam ≤ ((m + 1 : ℕ) : ℝ))
  have hBb' : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖circleQuotJet N D (m + 1) θ‖ ≤ B * (min θ (2 * Real.pi - θ)) ^ (α - 1) := fun θ hθ ↦ by
    have h := hBb θ hθ; rwa [show lam - ((m + 1 : ℕ) : ℝ) = α - 1 by push_cast; linarith] at h
  have hQm_int :=
    intervalIntegrable_circleQuotJet hlam_pos.le hc₀ hN hD hD_lb (k := m) (by linarith)
  let C₀ : ℝ := (2 * A / (α + 1)) * (Real.pi / 2) ^ (α + 1) +
    (2 * A + 2 * B / (-α)) * (Real.pi / 2) ^ α
  have hC₀_nn : 0 ≤ C₀ := by
    have h1 : 0 < α + 1 := by linarith
    have h2 : 0 < -α := by linarith
    have h3 : 0 < Real.pi / 2 := half_pos Real.pi_pos
    positivity
  refine ⟨C₀ + 1, by linarith, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set δ : ℝ := Real.pi / (2 * (n : ℝ)) with hδ_def
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_lt_pi : δ < Real.pi := by
    rw [hδ_def, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]; nlinarith [Real.pi_pos]
  let f : ℝ → ℂ := fun θ ↦ circleQuotJet N D m θ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    hQm_int.mul_continuousOn (continuous_exp_neg_nat n).continuousOn
  have hf_0δ : IntervalIntegrable f volume 0 δ := hf_int.mono_set (uIcc_subset_uIcc_left
    (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, by linarith⟩)))
  have hf_mid : IntervalIntegrable f volume δ (2 * Real.pi - δ) := hf_int.mono_set (uIcc_subset_uIcc
    (mem_uIcc.mpr (Or.inl ⟨hδ_pos.le, by linarith⟩))
    (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hf_r : IntervalIntegrable f volume (2 * Real.pi - δ) (2 * Real.pi) :=
    hf_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  obtain ⟨hI1, hI3⟩ := norm_integral_pair_le_rpow (h := f) le_rfl hδ_pos hδ_lt_pi.le
    (intervalIntegral.intervalIntegrable_rpow' hα_lo)
    fun θ hθ ↦ by dsimp [f]; rw [norm_mul, norm_exp_neg_nat_mul_I, mul_one]; exact hAb θ hθ
  rw [sub_zero] at hI3
  have htail_val : ∫ u in (0 : ℝ)..δ, u ^ α = δ ^ (α + 1) / (α + 1) := by
    rw [integral_rpow (Or.inl hα_lo), Real.zero_rpow (by linarith), sub_zero]
  rw [htail_val] at hI1 hI3
  have hI2 := norm_integral_mid_le hB_nn hα_hi hδ_pos hδ_lt_pi hn
    (fun θ hθ ↦ hasDerivAt_circleQuotJet hN hD hθ (hD_ne θ hθ) m)
    (continuousOn_circleQuotJet hN hD hD_ne (m + 1)) hAb hBb'
  have hδ_pow1 : δ ^ (α + 1) = (Real.pi / 2) ^ (α + 1) * (n : ℝ) ^ (-(α + 1)) := by
    rw [hδ_def, show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring,
      Real.div_rpow (half_pos Real.pi_pos).le hn_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le]
  have hδ_pow2 : δ ^ α / (n : ℝ) = (Real.pi / 2) ^ α * (n : ℝ) ^ (-(α + 1)) := by
    rw [hδ_def, show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring,
      Real.div_rpow (half_pos Real.pi_pos).le hn_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 2; ring
  have htotal_m : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖ ≤ C₀ * (n : ℝ) ^ (-(α + 1)) := by
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
        ((∫ θ in (0 : ℝ)..δ, f θ) + ∫ θ in δ..(2 * Real.pi - δ), f θ) +
          ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ := by
      rw [intervalIntegral.integral_add_adjacent_intervals hf_0δ hf_mid,
        intervalIntegral.integral_add_adjacent_intervals (hf_0δ.trans hf_mid) hf_r]
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖
        ≤ ‖(∫ θ in (0 : ℝ)..δ, f θ) + ∫ θ in δ..(2 * Real.pi - δ), f θ‖ +
            ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖∫ θ in (0 : ℝ)..δ, f θ‖ + ‖∫ θ in δ..(2 * Real.pi - δ), f θ‖ +
            ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), f θ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ A * (δ ^ (α + 1) / (α + 1)) + (2 * A + 2 * B / (-α)) * δ ^ α / (n : ℝ) +
            A * (δ ^ (α + 1) / (α + 1)) := add_le_add (add_le_add hI1 hI2) hI3
      _ = C₀ * (n : ℝ) ^ (-(α + 1)) := by
          dsimp [C₀]; rw [mul_div_assoc (2 * A + 2 * B / (-α)), hδ_pow1, hδ_pow2]; ring
  rw [integral_div_mul_exp_eq_circleQuotJet hm hlam_lo hc₀ hN hD hD_lb hn,
    norm_mul, norm_div, norm_one, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  have hcomb : ((n : ℝ) ^ m)⁻¹ * (n : ℝ) ^ (-(α + 1)) = (n : ℝ) ^ (-1 - lam) := by
    rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    congr 1; linarith
  calc (1 / (n : ℝ) ^ m) * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖
      ≤ (1 / (n : ℝ) ^ m) * (C₀ * (n : ℝ) ^ (-(α + 1))) :=
        mul_le_mul_of_nonneg_left htotal_m (by positivity)
    _ = C₀ * (n : ℝ) ^ (-1 - lam) := by rw [one_div, ← hcomb]; ring
    _ ≤ (C₀ + 1) * (n : ℝ) ^ (-1 - lam) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)

/-- Big-$O$ decay statement for the Fourier integrals of $N / D$:
$\int_0^{2\pi} (N(\theta)/D(\theta)) e^{-in\theta}\,d\theta = O(n^{-1 - \lambda})$ as
$n \to \infty$. -/
theorem isBigO_integral_div_mul_exp {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam_lo : (m : ℝ) - 1 < lam) (hlam_hi : lam < (m : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) :
    (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N θ / D θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-1 - lam)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_integral_div_mul_exp_le hm hlam_lo hlam_hi hc₀ hN hD hD_lb
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]; exact hC n hn

/-- Absolute summability of the unnormalized Fourier integrals
$\sum_{n = 0}^\infty \left\|\int_0^{2\pi} (N(\theta)/D(\theta)) e^{-in\theta}\,d\theta\right\| <
\infty$ (since $-1 - \lambda < -1$ for $\lambda > 0$). -/
theorem summable_norm_integral_div_mul_exp {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam_lo : (m : ℝ) - 1 < lam) (hlam_hi : lam < (m : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) :
    Summable (fun n : ℕ ↦ ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N θ / D θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖) := by
  have hlam_pos : 0 < lam := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨C, _, hC⟩ := exists_norm_integral_div_mul_exp_le hm hlam_lo hlam_hi hc₀ hN hD hD_lb
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-1 - lam)) := by
    have hsum := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + lam)
    refine (((summable_nat_add_iff 1).mpr hsum).mul_left C).congr fun n ↦ ?_
    congr 1; rw [← Real.rpow_neg (Nat.cast_nonneg (n + 1))]; congr 1; ring
  exact hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hC (n + 1) (by omega))

/-- Absolute summability of the normalized Fourier coefficients
$\frac{1}{2\pi} \int_0^{2\pi} (N(\theta)/D(\theta)) e^{-in\theta}\,d\theta$ for
$n \in \mathbb{N}$. -/
theorem summable_norm_fourierCoeff_div {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlam_lo : (m : ℝ) - 1 < lam) (hlam_hi : lam < (m : ℝ)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {N D : ℝ → ℂ} (hN : CirclePolyCpow lam 0 N) (hD : CirclePolyCpow lam 0 D)
    (hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₀ ≤ ‖D θ‖) :
    Summable (fun n : ℕ ↦ ‖(1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N θ / D θ) * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖) :=
  ((summable_norm_integral_div_mul_exp hm hlam_lo hlam_hi hc₀ hN hD hD_lb).mul_left
    ‖(1 / (2 * Real.pi : ℂ))‖).congr fun _ ↦ (norm_mul _ _).symm

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- Negative membership witness for `CirclePolyCpow`: for $\lambda \ge 0$, the reciprocal
$\theta \mapsto \theta^{-1}$ is unbounded on $(0, 2\pi)$ and hence does not belong to
`CirclePolyCpow lam 0`. -/
theorem not_circlePolyCpow_inv {lam : ℝ} (hlam : 0 ≤ lam) :
    ¬ CirclePolyCpow lam 0 (fun θ : ℝ ↦ (θ : ℂ)⁻¹) := by
  intro hf
  obtain ⟨C, hC, hb⟩ := hf.exists_norm_le_sin_rpow_min hlam
  let θ : ℝ := min Real.pi ((C + 1)⁻¹ / 2)
  have hθ_pos : 0 < θ := lt_min Real.pi_pos (by positivity)
  have hθ_lt : θ < 2 * Real.pi :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hbd := hb θ ⟨hθ_pos, hθ_lt⟩
  rw [Nat.cast_zero, sub_zero, min_eq_left hlam, Real.rpow_zero, mul_one, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hθ_pos.le] at hbd
  have hθ_le : θ ≤ (2 * (C + 1))⁻¹ := by
    calc θ ≤ (C + 1)⁻¹ / 2 := min_le_right _ _
      _ = (2 * (C + 1))⁻¹ := by field_simp
  have hinv_gt : 2 * (C + 1) ≤ θ⁻¹ := (le_inv_comm₀ (by positivity) hθ_pos).mpr hθ_le
  linarith

/-- Positive non-vacuity witness: for $m = 1$, $\lambda = 1/2$, $N \equiv 1$, and
$D(\theta) = 3 + (1 - e^{i\theta})^{1/2}$, one has $\|D(\theta)\| \ge 1$ on $(0, 2\pi)$ and
$O(n^{-3/2})$ decay of the Fourier integrals. -/
theorem exists_decay_witness_three_add_sqrt_one_sub_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((1 : ℂ) / (3 + ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((1 / 2 : ℝ) : ℂ))) *
            Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
        C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hD_mem : CirclePolyCpow (1 / 2 : ℝ) 0
      (fun θ ↦ 3 + ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((1 / 2 : ℝ) : ℂ)) :=
    (CirclePolyCpow.const 3).add
      ((circlePolyCpow_one_sub_exp_cpow (1 / 2) 0).congr_on fun _ _ ↦ by simp)
  have hD_lb : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      (1 : ℝ) ≤ ‖(3 : ℂ) + ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((1 / 2 : ℝ) : ℂ)‖ := by
    intro θ hθ
    have hcp : ‖((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((1 / 2 : ℝ) : ℂ)‖ ≤ 2 := by
      rw [norm_one_sub_exp_I_cpow_ofReal (1 / 2) hθ]
      calc (2 * Real.sin (θ / 2)) ^ (1 / 2 : ℝ)
          ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (mul_nonneg zero_le_two (sin_half_pos hθ).le)
              (by linarith [Real.sin_le_one (θ / 2)]) (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have htri := norm_sub_norm_le (3 : ℂ)
      (-(((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ^ ((1 / 2 : ℝ) : ℂ)))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_ofNat] at htri; linarith
  obtain ⟨C, hC_pos, hCb⟩ := exists_norm_integral_div_mul_exp_le (m := 1) le_rfl
    (lam := 1 / 2) (by norm_num) (by norm_num) zero_lt_one (.const 1) hD_mem hD_lb
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have h := hCb n hn; rwa [show (-1 : ℝ) - 1 / 2 = -(3 / 2 : ℝ) by norm_num] at h

/-- Sharpness witness for the uniform lower-bound hypothesis: $D(\theta) = 1 - e^{i\theta}$ belongs
to `CirclePolyCpow lam 0` for every $\lambda \in \mathbb{R}$, yet admits no uniform positive lower
bound $c_0 \le \|D(\theta)\|$ on $(0, 2\pi)$. -/
theorem not_exists_pos_le_norm_one_sub_exp_I (lam : ℝ) :
    CirclePolyCpow lam 0 (fun θ ↦ (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) ∧
      ¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
        c₀ ≤ ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  refine ⟨(CirclePolyCpow.const 1).sub ((CirclePolyCpow.exp_int 1).congr_on fun _ _ ↦ by simp), ?_⟩
  rintro ⟨c₀, hc₀, hlb⟩
  let θ : ℝ := min (c₀ / 2) Real.pi
  have hθ_pos : 0 < θ := lt_min (half_pos hc₀) Real.pi_pos
  have hθ_lt : θ < 2 * Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hge := hlb θ ⟨hθ_pos, hθ_lt⟩
  have hle := (norm_one_sub_exp_I_le_min ⟨hθ_pos.le, hθ_lt.le⟩).trans (min_le_left _ _)
  linarith [min_le_left (c₀ / 2) Real.pi]

end FourierSeries

end

end
