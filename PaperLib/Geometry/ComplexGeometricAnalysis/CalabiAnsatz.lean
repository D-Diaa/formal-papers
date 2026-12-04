module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calabi Radial Kähler Ansatz, Asymptotic ODE Profiles, and Cone Indicial Spectrum

On the complement $X \setminus D$ of a smooth ample divisor equipped with a Hermitian line-bundle
norm $\|s\|_h^2 = e^{-t}$, the Calabi radial Kähler ansatz constructs Ricci-flat, asymptotically
conical, and cusp Kähler metrics from convex one-variable potential profiles $f : \mathbb{R} \to
\mathbb{R}$, paired with weighted elliptic analysis outside the polar-cone indicial spectrum:

1. **Calabi Kähler admissibility, Monge–Ampère power-derivative law, and convexity**:
   `Real.IsCalabiAdmissibleOn`, `Real.calabiMongeAmpereDensity`, and `Real.calabiArcLengthElement`,
   proving $\frac{d}{dt}(f'(t)^n) = n f'(t)^{n-1} f''(t)$, strict positivity of $M_n(f)$, strict
   monotonicity and convexity on convex sets, closure rules, and positive/negative witnesses.
2. **Three canonical explicit asymptotic ODE regimes**: `Real.tianYauProfile`,
   `Real.bandoKobayashiProfile`, and `Real.poincareCuspBarrier`, establishing their derivative
   identities, Monge–Ampère densities, exact radial arc-length and cusp-volume interval integrals,
   and completeness/finite-volume limits at $+\infty$.
3. **Polar-cone indicial polynomial and weighted Laplacian/biharmonic windows**:
   `Real.coneIndicialPolynomial` $P_{m, \lambda}(\delta) = \delta(\delta - (m - 2)) - \lambda$,
   its roots $\{0, m - 2\}$ at $\lambda = 0$, strict negativity on $(0, m - 2)$ for $\lambda \ge 0$,
   and the $m = 2n$ shifted weight windows $(2, 2n)$ and $(4, 2n)$.

## Main declarations

- `Real.IsCalabiAdmissibleOn`, `Real.calabiMongeAmpereDensity`, `Real.calabiArcLengthElement`,
  `Real.hasDerivAt_deriv_pow_eq_calabiMongeAmpereDensity`,
  `Real.IsCalabiAdmissibleOn.calabiMongeAmpereDensity_pos`,
  `Real.IsCalabiAdmissibleOn.strictMonoOn`, `Real.IsCalabiAdmissibleOn.strictConvexOn`,
  `Real.not_isCalabiAdmissibleOn_neg_sq`, `Real.exists_isCalabiAdmissibleOn_univ`.
- `Real.tianYauProfile`, `Real.isCalabiAdmissibleOn_tianYauProfile`,
  `Real.calabiMongeAmpereDensity_tianYauProfile`,
  `Real.integral_calabiArcLengthElement_tianYauProfile`,
  `Real.tendsto_integral_calabiArcLengthElement_tianYauProfile_atTop`.
- `Real.bandoKobayashiProfile`, `Real.isCalabiAdmissibleOn_bandoKobayashiProfile`,
  `Real.isCalabiAdmissibleOn_bandoKobayashiProfile_univ_iff`,
  `Real.calabiMongeAmpereDensity_bandoKobayashiProfile`,
  `Real.integral_calabiArcLengthElement_bandoKobayashiProfile`,
  `Real.tendsto_integral_calabiArcLengthElement_bandoKobayashiProfile_atTop`.
- `Real.poincareCuspBarrier`, `Real.deriv_deriv_poincareCuspBarrier`,
  `Real.integral_calabiArcLengthElement_poincareCuspBarrier`,
  `Real.tendsto_integral_calabiArcLengthElement_poincareCuspBarrier_atTop`,
  `Real.integral_rpow_neg_add_one`, `Real.tendsto_integral_rpow_neg_add_one_atTop`,
  `Real.poincareCusp_arcLength_and_volume_asymptotics`.
- `Real.coneIndicialPolynomial`, `Real.coneIndicialPolynomial_neg`,
  `Real.coneIndicialPolynomial_ne_zero`, `Real.coneIndicialPolynomial_zero_eq_zero_iff`,
  `Real.coneIndicialPolynomial_zero_neg_iff`, `Real.sub_two_mem_indicialWindow_iff`,
  `Real.sub_two_and_sub_four_mem_indicialWindow_iff`,
  `Real.coneIndicialPolynomial_sub_two_ne_zero`, `Real.coneIndicialPolynomial_biharmonic_ne_zero`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

section CalabiProfile

/-- A radial profile $f : \mathbb{R} \to \mathbb{R}$ is Calabi Kähler-admissible on $I \subseteq
\mathbb{R}$ if $f$ and $f'$ are differentiable on $I$ with $f'(t) > 0$ and $f''(t) > 0$ on $I$. -/
def IsCalabiAdmissibleOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  DifferentiableOn ℝ f I ∧ DifferentiableOn ℝ (deriv f) I ∧
    ∀ t ∈ I, 0 < deriv f t ∧ 0 < deriv (deriv f) t

/-- Definitional unfolding of `Real.IsCalabiAdmissibleOn`. -/
theorem isCalabiAdmissibleOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsCalabiAdmissibleOn f I = (DifferentiableOn ℝ f I ∧ DifferentiableOn ℝ (deriv f) I ∧
      ∀ t ∈ I, 0 < deriv f t ∧ 0 < deriv (deriv f) t) := rfl

/-- Unpacked equivalence for `Real.IsCalabiAdmissibleOn`. -/
@[simp, grind =]
theorem isCalabiAdmissibleOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsCalabiAdmissibleOn f I ↔ DifferentiableOn ℝ f I ∧ DifferentiableOn ℝ (deriv f) I ∧
      ∀ t ∈ I, 0 < deriv f t ∧ 0 < deriv (deriv f) t := Iff.rfl

/-- A Calabi Kähler-admissible profile $f$ on $I$ is differentiable on $I$. -/
theorem IsCalabiAdmissibleOn.differentiableOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) : DifferentiableOn ℝ f I := hf.1

/-- The first derivative of a Calabi Kähler-admissible profile $f$ on $I$ is differentiable on
$I$. -/
theorem IsCalabiAdmissibleOn.differentiableOn_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) : DifferentiableOn ℝ (deriv f) I := hf.2.1

/-- Strict positivity $f'(t) > 0$ at every $t \in I$ for a Calabi Kähler-admissible profile $f$. -/
theorem IsCalabiAdmissibleOn.deriv_pos {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) {t : ℝ} (ht : t ∈ I) : 0 < deriv f t := (hf.2.2 t ht).1

/-- Strict positivity $f''(t) > 0$ at every $t \in I$ for a Calabi Kähler-admissible profile $f$. -/
theorem IsCalabiAdmissibleOn.deriv_deriv_pos {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) {t : ℝ} (ht : t ∈ I) : 0 < deriv (deriv f) t :=
  (hf.2.2 t ht).2

/-- Monotonicity of `Real.IsCalabiAdmissibleOn` under domain restriction $I \subseteq J$. -/
theorem IsCalabiAdmissibleOn.mono {f : ℝ → ℝ} {I J : Set ℝ}
    (hf : IsCalabiAdmissibleOn f J) (hIJ : I ⊆ J) : IsCalabiAdmissibleOn f I :=
  ⟨hf.1.mono hIJ, hf.2.1.mono hIJ, fun t ht ↦ hf.2.2 t (hIJ ht)⟩

/-- Scaling a Calabi Kähler-admissible potential by $c > 0$ preserves admissibility. -/
theorem IsCalabiAdmissibleOn.const_mul {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) {c : ℝ} (hc : 0 < c) :
    IsCalabiAdmissibleOn (fun t ↦ c * f t) I := by
  have hd1 : deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t :=
    funext fun _ ↦ deriv_const_mul_field c
  have hd2 : deriv (deriv (fun t ↦ c * f t)) = fun t ↦ c * deriv (deriv f) t := by
    rw [hd1]; exact funext fun _ ↦ deriv_const_mul_field c
  rw [isCalabiAdmissibleOn_iff, hd2, hd1]
  exact ⟨hf.1.const_mul c, hf.2.1.const_mul c, fun _ ht ↦
    ⟨mul_pos hc (hf.deriv_pos ht), mul_pos hc (hf.deriv_deriv_pos ht)⟩⟩

/-- On an open set $I \subseteq \mathbb{R}$, the sum of two Calabi Kähler-admissible potentials
remains Calabi Kähler-admissible. -/
theorem IsCalabiAdmissibleOn.add {f g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : IsCalabiAdmissibleOn f I) (hg : IsCalabiAdmissibleOn g I) :
    IsCalabiAdmissibleOn (fun t ↦ f t + g t) I := by
  have hd1_on : EqOn (deriv (fun t ↦ f t + g t)) (fun t ↦ deriv f t + deriv g t) I :=
    fun t ht ↦ deriv_add (hf.1.differentiableAt (hI.mem_nhds ht))
      (hg.1.differentiableAt (hI.mem_nhds ht))
  refine ⟨hf.1.add hg.1, (hf.2.1.add hg.2.1).congr hd1_on, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [hd1_on ht]; exact add_pos (hf.deriv_pos ht) (hg.deriv_pos ht)
  · have hnhds : deriv (fun τ ↦ f τ + g τ) =ᶠ[𝓝 t] fun τ ↦ deriv f τ + deriv g τ :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hd1_on
    have hd2 : deriv (fun τ ↦ deriv f τ + deriv g τ) t =
        deriv (deriv f) t + deriv (deriv g) t :=
      ((hf.2.1.differentiableAt (hI.mem_nhds ht)).hasDerivAt.add
        (hg.2.1.differentiableAt (hI.mem_nhds ht)).hasDerivAt).deriv
    rw [hnhds.deriv_eq, hd2]; exact add_pos (hf.deriv_deriv_pos ht) (hg.deriv_deriv_pos ht)

/-- Every Calabi Kähler-admissible potential on a convex set $I \subseteq \mathbb{R}$ is strictly
increasing on $I$. -/
theorem IsCalabiAdmissibleOn.strictMonoOn {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : IsCalabiAdmissibleOn f I) : StrictMonoOn f I :=
  strictMonoOn_of_deriv_pos hI hf.1.continuousOn fun _ ht ↦ hf.deriv_pos (interior_subset ht)

/-- Every Calabi Kähler-admissible potential on a convex set $I \subseteq \mathbb{R}$ is strictly
convex on $I$. -/
theorem IsCalabiAdmissibleOn.strictConvexOn {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : IsCalabiAdmissibleOn f I) : StrictConvexOn ℝ I f :=
  strictConvexOn_of_deriv2_pos hI hf.1.continuousOn fun _ ht ↦
    hf.deriv_deriv_pos (interior_subset ht)

/-- Radial Monge–Ampère density $M_n(f)(t) = n\,f'(t)^{n-1} f''(t)$ of complex dimension $n$. -/
def calabiMongeAmpereDensity (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ) * (deriv f t) ^ (n - 1) * deriv (deriv f) t

/-- Definitional unfolding of `Real.calabiMongeAmpereDensity`. -/
theorem calabiMongeAmpereDensity_def (n : ℕ) (f : ℝ → ℝ) :
    calabiMongeAmpereDensity n f = fun t ↦ (n : ℝ) * (deriv f t) ^ (n - 1) * deriv (deriv f) t :=
  rfl

/-- Pointwise evaluation of `Real.calabiMongeAmpereDensity`. -/
@[simp, grind =]
theorem calabiMongeAmpereDensity_apply (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    calabiMongeAmpereDensity n f t = (n : ℝ) * (deriv f t) ^ (n - 1) * deriv (deriv f) t := rfl

/-- **Monge–Ampère Power-Derivative Law**: if $f'$ has derivative $f''(t)$ at $t$, then for every
$n \in \mathbb{N}$ (including $n \ge 1$), $\tau \mapsto f'(\tau)^n$ has derivative $M_n(f)(t)$. -/
theorem hasDerivAt_deriv_pow_eq_calabiMongeAmpereDensity (n : ℕ) {f : ℝ → ℝ} {t : ℝ}
    (h : HasDerivAt (deriv f) (deriv (deriv f) t) t) :
    HasDerivAt (fun τ ↦ (deriv f τ) ^ n) (calabiMongeAmpereDensity n f t) t := by
  rw [calabiMongeAmpereDensity_apply]; exact h.pow n

/-- Pointwise derivative form of `Real.hasDerivAt_deriv_pow_eq_calabiMongeAmpereDensity`. -/
theorem deriv_deriv_pow_eq_calabiMongeAmpereDensity (n : ℕ) {f : ℝ → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ (deriv f) t) :
    deriv (fun τ ↦ (deriv f τ) ^ n) t = calabiMongeAmpereDensity n f t :=
  (hasDerivAt_deriv_pow_eq_calabiMongeAmpereDensity n h.hasDerivAt).deriv

/-- On an open set $I$, every Calabi Kähler-admissible potential $f$ satisfies
$\frac{d}{dt}(f'(t)^n) = M_n(f)(t)$ at all $t \in I$. -/
theorem IsCalabiAdmissibleOn.hasDerivAt_deriv_pow {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hf : IsCalabiAdmissibleOn f I) (n : ℕ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ (deriv f τ) ^ n) (calabiMongeAmpereDensity n f t) t :=
  hasDerivAt_deriv_pow_eq_calabiMongeAmpereDensity n
    (hf.2.1.differentiableAt (hI.mem_nhds ht)).hasDerivAt

/-- For every $n \ge 1$, if $f$ is Calabi Kähler-admissible on $I$, then $M_n(f)(t) > 0$ on $I$. -/
theorem IsCalabiAdmissibleOn.calabiMongeAmpereDensity_pos {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsCalabiAdmissibleOn f I) {t : ℝ} (ht : t ∈ I) :
    0 < calabiMongeAmpereDensity n f t := by
  rw [calabiMongeAmpereDensity_apply]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hn) (pow_pos (hf.deriv_pos ht) (n - 1)))
    (hf.deriv_deriv_pos ht)

/-- Radial geodesic arc-length element $\sqrt{f''(t)}$ of a profile $f : \mathbb{R} \to
\mathbb{R}$. -/
def calabiArcLengthElement (f : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (deriv (deriv f) t)

/-- Definitional unfolding of `Real.calabiArcLengthElement`. -/
theorem calabiArcLengthElement_def (f : ℝ → ℝ) :
    calabiArcLengthElement f = fun t ↦ Real.sqrt (deriv (deriv f) t) := rfl

/-- Pointwise evaluation of `Real.calabiArcLengthElement`. -/
@[simp, grind =]
theorem calabiArcLengthElement_apply (f : ℝ → ℝ) (t : ℝ) :
    calabiArcLengthElement f t = Real.sqrt (deriv (deriv f) t) := rfl

/-- Strict positivity of `Real.calabiArcLengthElement` for a Calabi Kähler-admissible profile. -/
theorem IsCalabiAdmissibleOn.calabiArcLengthElement_pos {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) {t : ℝ} (ht : t ∈ I) : 0 < calabiArcLengthElement f t :=
  Real.sqrt_pos.mpr (hf.deriv_deriv_pos ht)

/-- Squaring `Real.calabiArcLengthElement` recovers $f''(t)$ under `Real.IsCalabiAdmissibleOn`. -/
theorem IsCalabiAdmissibleOn.sq_calabiArcLengthElement {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsCalabiAdmissibleOn f I) {t : ℝ} (ht : t ∈ I) :
    calabiArcLengthElement f t ^ 2 = deriv (deriv f) t :=
  Real.sq_sqrt (hf.deriv_deriv_pos ht).le

/-- Non-tautology witness on any nonempty $I \subseteq \mathbb{R}$: $t \mapsto -t^2$ has second
derivative $-2 < 0$ and fails `Real.IsCalabiAdmissibleOn`. -/
theorem not_isCalabiAdmissibleOn_neg_sq {I : Set ℝ} (hI : I.Nonempty) :
    ¬ IsCalabiAdmissibleOn (fun t : ℝ ↦ -t ^ 2) I := by
  rcases hI with ⟨t₀, ht₀⟩
  intro hf
  have hd1 : deriv (fun t : ℝ ↦ -t ^ 2) = fun t : ℝ ↦ -(2 * t) := by
    ext t; exact ((hasDerivAt_pow 2 t).neg).deriv.trans (by ring)
  have hd2 : deriv (deriv (fun t : ℝ ↦ -t ^ 2)) t₀ = -2 := by
    rw [hd1]; exact (((hasDerivAt_id' t₀).const_mul (2 : ℝ)).neg).deriv.trans (by ring)
  linarith [hf.deriv_deriv_pos ht₀]

end CalabiProfile

section TianYauProfile

/-- **Tian–Yau Ricci-flat radial Kähler profile**
$f_{\mathrm{TY}, n}(t) = \frac{n}{n + 1} t^{(n + 1)/n}$ in complex dimension $n$. -/
def tianYauProfile (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) + 1)) * t ^ (((n : ℝ) + 1) / (n : ℝ))

/-- Definitional unfolding of `Real.tianYauProfile`. -/
theorem tianYauProfile_def (n : ℕ) :
    tianYauProfile n = fun t ↦ ((n : ℝ) / ((n : ℝ) + 1)) * t ^ (((n : ℝ) + 1) / (n : ℝ)) := rfl

/-- Pointwise evaluation of `Real.tianYauProfile`. -/
@[simp, grind =]
theorem tianYauProfile_apply (n : ℕ) (t : ℝ) :
    tianYauProfile n t = ((n : ℝ) / ((n : ℝ) + 1)) * t ^ (((n : ℝ) + 1) / (n : ℝ)) := rfl

/-- First `HasDerivAt` law for `Real.tianYauProfile` ($n \ge 1$, $t > 0$): $f_{\mathrm{TY}, n}'(t)
= t^{1/n}$. -/
theorem hasDerivAt_tianYauProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tianYauProfile n) (t ^ (1 / (n : ℝ))) t := by
  rw [tianYauProfile_def]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd := (Real.hasDerivAt_rpow_const (p := ((n : ℝ) + 1) / (n : ℝ))
    (Or.inl ht.ne')).const_mul ((n : ℝ) / ((n : ℝ) + 1))
  have hexp : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
  have hcoef : ((n : ℝ) / ((n : ℝ) + 1)) * ((((n : ℝ) + 1) / (n : ℝ)) * t ^ (1 / (n : ℝ))) =
      t ^ (1 / (n : ℝ)) := by field_simp
  rw [hexp] at hd; exact hcoef ▸ hd

/-- First derivative $f_{\mathrm{TY}, n}'(t) = t^{1/n}$ for $n \ge 1$ and $t > 0$. -/
theorem deriv_tianYauProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    deriv (tianYauProfile n) t = t ^ (1 / (n : ℝ)) := (hasDerivAt_tianYauProfile hn ht).deriv

/-- Strict positivity $f_{\mathrm{TY}, n}'(t) > 0$ for $n \ge 1$ and $t > 0$. -/
theorem deriv_tianYauProfile_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 < deriv (tianYauProfile n) t := (deriv_tianYauProfile hn ht).symm ▸ Real.rpow_pos_of_pos ht _

/-- Second `HasDerivAt` law for `Real.tianYauProfile` ($n \ge 1$, $t > 0$):
$f_{\mathrm{TY}, n}''(t) = \frac{1}{n} t^{(1 - n)/n}$. -/
theorem hasDerivAt_deriv_tianYauProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (tianYauProfile n)) ((1 / (n : ℝ)) * t ^ ((1 - (n : ℝ)) / (n : ℝ))) t := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hnhds : deriv (tianYauProfile n) =ᶠ[𝓝 t] fun τ : ℝ ↦ τ ^ (1 / (n : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with τ hτ using deriv_tianYauProfile hn hτ
  have hd := Real.hasDerivAt_rpow_const (p := 1 / (n : ℝ)) (x := t) (Or.inl ht.ne')
  have hexp : 1 / (n : ℝ) - 1 = (1 - (n : ℝ)) / (n : ℝ) := by field_simp
  rw [hexp] at hd; exact hd.congr_of_eventuallyEq hnhds

/-- Second derivative $f_{\mathrm{TY}, n}''(t) = \frac{1}{n} t^{(1 - n)/n}$ for $n \ge 1$,
$t > 0$. -/
theorem deriv_deriv_tianYauProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (tianYauProfile n)) t = (1 / (n : ℝ)) * t ^ ((1 - (n : ℝ)) / (n : ℝ)) :=
  (hasDerivAt_deriv_tianYauProfile hn ht).deriv

/-- Strict positivity $f_{\mathrm{TY}, n}''(t) > 0$ for $n \ge 1$ and $t > 0$. -/
theorem deriv_deriv_tianYauProfile_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 < deriv (deriv (tianYauProfile n)) t := by
  rw [deriv_deriv_tianYauProfile hn ht]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn)) (Real.rpow_pos_of_pos ht _)

/-- For every $n \ge 1$, `Real.tianYauProfile` is Calabi Kähler-admissible on $(0, +\infty)$. -/
theorem isCalabiAdmissibleOn_tianYauProfile {n : ℕ} (hn : 1 ≤ n) :
    IsCalabiAdmissibleOn (tianYauProfile n) (Ioi 0) :=
  ⟨fun _ ht ↦ (hasDerivAt_tianYauProfile hn ht).differentiableAt.differentiableWithinAt,
   fun _ ht ↦ (hasDerivAt_deriv_tianYauProfile hn ht).differentiableAt.differentiableWithinAt,
   fun _ ht ↦ ⟨deriv_tianYauProfile_pos hn ht, deriv_deriv_tianYauProfile_pos hn ht⟩⟩

/-- Constant Ricci-flat Monge–Ampère ODE $M_n(f_{\mathrm{TY}, n})(t) = 1$ for $n \ge 1$, $t > 0$. -/
theorem calabiMongeAmpereDensity_tianYauProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    calabiMongeAmpereDensity n (tianYauProfile n) t = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [calabiMongeAmpereDensity_apply, deriv_tianYauProfile hn ht,
    deriv_deriv_tianYauProfile hn ht, ← Real.rpow_natCast (t ^ (1 / (n : ℝ))) (n - 1),
    ← Real.rpow_mul ht.le, Nat.cast_sub hn, Nat.cast_one]
  have hmul : (n : ℝ) * t ^ (1 / (n : ℝ) * ((n : ℝ) - 1)) *
      ((1 / (n : ℝ)) * t ^ ((1 - (n : ℝ)) / (n : ℝ))) =
      ((n : ℝ) * (1 / (n : ℝ))) *
        (t ^ (1 / (n : ℝ) * ((n : ℝ) - 1)) * t ^ ((1 - (n : ℝ)) / (n : ℝ))) := by ring
  rw [hmul, mul_one_div_cancel hn0, one_mul, ← Real.rpow_add ht]
  have hexp : 1 / (n : ℝ) * ((n : ℝ) - 1) + (1 - (n : ℝ)) / (n : ℝ) = 0 := by field_simp; ring
  rw [hexp, Real.rpow_zero]

/-- Explicit radial arc-length element $\sqrt{f_{\mathrm{TY}, n}''(t)} = n^{-1/2} t^{(1-n)/(2n)}$
for $n \ge 1$ and $t > 0$. -/
theorem calabiArcLengthElement_tianYauProfile {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    calabiArcLengthElement (tianYauProfile n) t =
      (Real.sqrt (n : ℝ))⁻¹ * t ^ ((1 - (n : ℝ)) / (2 * (n : ℝ))) := by
  rw [calabiArcLengthElement_apply, deriv_deriv_tianYauProfile hn ht,
    Real.sqrt_mul (by positivity : 0 ≤ 1 / (n : ℝ)), one_div, Real.sqrt_inv,
    Real.sqrt_eq_rpow (t ^ ((1 - (n : ℝ)) / (n : ℝ))), ← Real.rpow_mul ht.le]
  congr 2; ring

/-- Exact radial geodesic arc-length integral of `Real.tianYauProfile`: for $n \ge 1$ and $T > 0$
(hence for $T \ge 1$), $\int_1^T \sqrt{f_{\mathrm{TY}, n}''(t)}\,dt =
\frac{2\sqrt{n}}{n + 1}(T^{(n + 1)/(2n)} - 1)$. -/
theorem integral_calabiArcLengthElement_tianYauProfile {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) :
    ∫ t in (1 : ℝ)..T, calabiArcLengthElement (tianYauProfile n) t =
      (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) * (T ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦
    (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) * (t ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) - 1)
  have hderiv : ∀ t ∈ uIcc 1 T,
      HasDerivAt F (calabiArcLengthElement (tianYauProfile n) t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1
    rw [calabiArcLengthElement_tianYauProfile hn ht_pos]
    have hd := ((Real.hasDerivAt_rpow_const (p := ((n : ℝ) + 1) / (2 * (n : ℝ)))
      (x := t) (Or.inl ht_pos.ne')).sub_const 1).const_mul
        (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1))
    have hexp : ((n : ℝ) + 1) / (2 * (n : ℝ)) - 1 = (1 - (n : ℝ)) / (2 * (n : ℝ)) := by
      have h2n : 2 * (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hcoef : (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) *
        ((((n : ℝ) + 1) / (2 * (n : ℝ))) * t ^ ((1 - (n : ℝ)) / (2 * (n : ℝ)))) =
        (Real.sqrt (n : ℝ))⁻¹ * t ^ ((1 - (n : ℝ)) / (2 * (n : ℝ))) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp; nlinarith [hsq]
    rw [hexp] at hd; exact hcoef ▸ hd
  have hint : IntervalIntegrable (calabiArcLengthElement (tianYauProfile n)) volume 1 T :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun t (ht : t ∈ uIcc 1 T) ↦
      Or.inl (lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1).ne')).congr fun t ht ↦
        calabiArcLengthElement_tianYauProfile hn
          (lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1)).intervalIntegrable
  have hF1 : F 1 = 0 := by simp [F]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hF1, sub_zero]

/-- Geodesic completeness of the Tian–Yau radial metric at infinity ($n \ge 1$). -/
theorem tendsto_integral_calabiArcLengthElement_tianYauProfile_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, calabiArcLengthElement (tianYauProfile n) t)
      atTop atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < 2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1) :=
    div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hn_pos)) (by positivity)
  have hexp_pos : 0 < ((n : ℝ) + 1) / (2 * (n : ℝ)) := by positivity
  have htend : Tendsto (fun T : ℝ ↦
      (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) * (T ^ (((n : ℝ) + 1) / (2 * (n : ℝ))) - 1))
      atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).atTop_add tendsto_const_nhds).const_mul_atTop' hc_pos
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (integral_calabiArcLengthElement_tianYauProfile hn hT).symm

end TianYauProfile

section BandoKobayashiProfile

/-- **Bando–Kobayashi asymptotically conical Kähler profile**
$f_{\mathrm{BK}, \gamma}(t) = \gamma^{-1} e^{\gamma t}$. -/
def bandoKobayashiProfile (γ : ℝ) (t : ℝ) : ℝ := γ⁻¹ * Real.exp (γ * t)

/-- Definitional unfolding of `Real.bandoKobayashiProfile`. -/
theorem bandoKobayashiProfile_def (γ : ℝ) :
    bandoKobayashiProfile γ = fun t ↦ γ⁻¹ * Real.exp (γ * t) := rfl

/-- Pointwise evaluation of `Real.bandoKobayashiProfile`. -/
@[simp, grind =]
theorem bandoKobayashiProfile_apply (γ : ℝ) (t : ℝ) :
    bandoKobayashiProfile γ t = γ⁻¹ * Real.exp (γ * t) := rfl

/-- First `HasDerivAt` law for `Real.bandoKobayashiProfile` ($\gamma \neq 0$):
$f_{\mathrm{BK}, \gamma}'(t) = e^{\gamma t}$. -/
theorem hasDerivAt_bandoKobayashiProfile {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (bandoKobayashiProfile γ) (Real.exp (γ * t)) t := by
  rw [bandoKobayashiProfile_def]
  have hd := (((hasDerivAt_id' t).const_mul γ).exp).const_mul γ⁻¹
  have hval : γ⁻¹ * (Real.exp (γ * t) * (γ * 1)) = Real.exp (γ * t) := by field_simp
  exact hval ▸ hd

/-- First derivative $f_{\mathrm{BK}, \gamma}'(t) = e^{\gamma t}$ for $\gamma \neq 0$. -/
theorem deriv_bandoKobayashiProfile {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    deriv (bandoKobayashiProfile γ) t = Real.exp (γ * t) :=
  (hasDerivAt_bandoKobayashiProfile hγ t).deriv

/-- Strict positivity $f_{\mathrm{BK}, \gamma}'(t) > 0$ for $\gamma \neq 0$. -/
theorem deriv_bandoKobayashiProfile_pos {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    0 < deriv (bandoKobayashiProfile γ) t :=
  (deriv_bandoKobayashiProfile hγ t).symm ▸ Real.exp_pos _

/-- Second `HasDerivAt` law for `Real.bandoKobayashiProfile` ($\gamma \neq 0$):
$f_{\mathrm{BK}, \gamma}''(t) = \gamma e^{\gamma t}$. -/
theorem hasDerivAt_deriv_bandoKobayashiProfile {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (deriv (bandoKobayashiProfile γ)) (γ * Real.exp (γ * t)) t := by
  have hd_eq : deriv (bandoKobayashiProfile γ) = fun τ ↦ Real.exp (γ * τ) :=
    funext (deriv_bandoKobayashiProfile hγ)
  rw [hd_eq]
  have hd := ((hasDerivAt_id' t).const_mul γ).exp
  have hval : Real.exp (γ * t) * (γ * 1) = γ * Real.exp (γ * t) := by ring
  exact hval ▸ hd

/-- Second derivative $f_{\mathrm{BK}, \gamma}''(t) = \gamma e^{\gamma t}$ for $\gamma \neq 0$. -/
theorem deriv_deriv_bandoKobayashiProfile {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    deriv (deriv (bandoKobayashiProfile γ)) t = γ * Real.exp (γ * t) :=
  (hasDerivAt_deriv_bandoKobayashiProfile hγ t).deriv

/-- Strict positivity $f_{\mathrm{BK}, \gamma}''(t) > 0$ for $\gamma > 0$ and $t \in \mathbb{R}$. -/
theorem deriv_deriv_bandoKobayashiProfile_pos {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    0 < deriv (deriv (bandoKobayashiProfile γ)) t := by
  rw [deriv_deriv_bandoKobayashiProfile hγ.ne' t]; exact mul_pos hγ (Real.exp_pos _)

/-- Global Calabi Kähler admissibility of `Real.bandoKobayashiProfile` on $\mathbb{R}$ for
$\gamma > 0$. -/
theorem isCalabiAdmissibleOn_bandoKobayashiProfile {γ : ℝ} (hγ : 0 < γ) :
    IsCalabiAdmissibleOn (bandoKobayashiProfile γ) Set.univ :=
  ⟨fun t _ ↦ (hasDerivAt_bandoKobayashiProfile hγ.ne' t).differentiableAt.differentiableWithinAt,
   fun t _ ↦
     (hasDerivAt_deriv_bandoKobayashiProfile hγ.ne' t).differentiableAt.differentiableWithinAt,
   fun t _ ↦ ⟨deriv_bandoKobayashiProfile_pos hγ.ne' t,
     deriv_deriv_bandoKobayashiProfile_pos hγ t⟩⟩

/-- Exact parameter characterization: `Real.bandoKobayashiProfile γ` is Calabi Kähler-admissible
on $\mathbb{R}$ if and only if $\gamma > 0$. -/
theorem isCalabiAdmissibleOn_bandoKobayashiProfile_univ_iff (γ : ℝ) :
    IsCalabiAdmissibleOn (bandoKobayashiProfile γ) Set.univ ↔ 0 < γ := by
  refine ⟨fun h ↦ ?_, isCalabiAdmissibleOn_bandoKobayashiProfile⟩
  by_cases hγ : γ = 0
  · subst hγ
    have hpos := h.deriv_pos (Set.mem_univ (0 : ℝ))
    have hfn : bandoKobayashiProfile 0 = fun _ ↦ 0 := funext fun _ ↦ by
      simp [bandoKobayashiProfile_apply]
    rw [hfn, deriv_const] at hpos; exact False.elim (lt_irrefl 0 hpos)
  · have hpos := h.deriv_deriv_pos (Set.mem_univ (0 : ℝ))
    rw [deriv_deriv_bandoKobayashiProfile hγ 0, mul_zero, Real.exp_zero, mul_one] at hpos
    exact hpos

/-- Non-vacuity witness: there exists a globally Calabi Kähler-admissible profile on
$\mathbb{R}$. -/
theorem exists_isCalabiAdmissibleOn_univ : ∃ f : ℝ → ℝ, IsCalabiAdmissibleOn f Set.univ :=
  ⟨bandoKobayashiProfile 1, isCalabiAdmissibleOn_bandoKobayashiProfile zero_lt_one⟩

/-- Explicit Monge–Ampère density $M_n(f_{\mathrm{BK}, \gamma})(t) = n \gamma e^{n \gamma t}$ for
$\gamma \neq 0$ and all $n \in \mathbb{N}$ (including $n \ge 1$). -/
theorem calabiMongeAmpereDensity_bandoKobayashiProfile (n : ℕ) {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    calabiMongeAmpereDensity n (bandoKobayashiProfile γ) t =
      (n : ℝ) * γ * Real.exp ((n : ℝ) * γ * t) := by
  rcases n with _ | k
  · simp [calabiMongeAmpereDensity_apply]
  · rw [calabiMongeAmpereDensity_apply, deriv_bandoKobayashiProfile hγ t,
      deriv_deriv_bandoKobayashiProfile hγ t, Nat.add_sub_cancel]
    have hpow : Real.exp (γ * t) ^ k * Real.exp (γ * t) = Real.exp ((↑(k + 1) : ℝ) * γ * t) := by
      rw [← pow_succ, ← Real.exp_nat_mul]; congr 1; ring
    calc
      (↑(k + 1) : ℝ) * Real.exp (γ * t) ^ k * (γ * Real.exp (γ * t))
        = (↑(k + 1) : ℝ) * γ * (Real.exp (γ * t) ^ k * Real.exp (γ * t)) := by ring
      _ = (↑(k + 1) : ℝ) * γ * Real.exp ((↑(k + 1) : ℝ) * γ * t) := by rw [hpow]

/-- Explicit radial arc-length element $\sqrt{f_{\mathrm{BK}, \gamma}''(t)} =
\sqrt{\gamma}\,e^{\gamma t / 2}$ for $\gamma > 0$. -/
theorem calabiArcLengthElement_bandoKobayashiProfile {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    calabiArcLengthElement (bandoKobayashiProfile γ) t =
      Real.sqrt γ * Real.exp (γ * t / 2) := by
  rw [calabiArcLengthElement_apply, deriv_deriv_bandoKobayashiProfile hγ.ne' t,
    Real.sqrt_mul hγ.le]
  congr 1
  have hsq : Real.exp (γ * t) = (Real.exp (γ * t / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Exact radial geodesic arc-length integral of `Real.bandoKobayashiProfile`: for $\gamma > 0$ and
all $T \in \mathbb{R}$ (hence for $T \ge 0$), $\int_0^T \sqrt{f_{\mathrm{BK}, \gamma}''(t)}\,dt =
\frac{2}{\sqrt{\gamma}}(e^{\gamma T / 2} - 1)$. -/
theorem integral_calabiArcLengthElement_bandoKobayashiProfile {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, calabiArcLengthElement (bandoKobayashiProfile γ) t =
      (2 / Real.sqrt γ) * (Real.exp (γ * T / 2) - 1) := by
  have hsγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  let F : ℝ → ℝ := fun t ↦ (2 / Real.sqrt γ) * (Real.exp (γ * t / 2) - 1)
  have hderiv : ∀ t ∈ uIcc 0 T,
      HasDerivAt F (calabiArcLengthElement (bandoKobayashiProfile γ) t) t := by
    intro t _
    rw [calabiArcLengthElement_bandoKobayashiProfile hγ t]
    have hd_lin : HasDerivAt (fun τ : ℝ ↦ γ * τ / 2) (γ / 2) t := by
      have h1 := ((hasDerivAt_id' t).const_mul γ).div_const 2
      rwa [mul_one] at h1
    have hd := ((hd_lin.exp).sub_const 1).const_mul (2 / Real.sqrt γ)
    have hcoef : (2 / Real.sqrt γ) * (Real.exp (γ * t / 2) * (γ / 2)) =
        Real.sqrt γ * Real.exp (γ * t / 2) := by
      have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
      field_simp; nlinarith [hsq]
    exact hcoef ▸ hd
  have hint : IntervalIntegrable (calabiArcLengthElement (bandoKobayashiProfile γ)) volume 0 T := by
    have heq : calabiArcLengthElement (bandoKobayashiProfile γ) =
        fun t ↦ Real.sqrt γ * Real.exp (γ * t / 2) :=
      funext (calabiArcLengthElement_bandoKobayashiProfile hγ)
    rw [heq]
    exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const 2))).intervalIntegrable 0 T
  have hF0 : F 0 = 0 := by simp [F]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hF0, sub_zero]

/-- Geodesic completeness of the Bando–Kobayashi radial metric at infinity ($\gamma > 0$). -/
theorem tendsto_integral_calabiArcLengthElement_bandoKobayashiProfile_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, calabiArcLengthElement (bandoKobayashiProfile γ) t)
      atTop atTop := by
  have heq : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, calabiArcLengthElement (bandoKobayashiProfile γ) t) =
      fun T : ℝ ↦ (2 / Real.sqrt γ) * (Real.exp (γ * T / 2) - 1) :=
    funext (integral_calabiArcLengthElement_bandoKobayashiProfile hγ)
  rw [heq]
  have hlin : Tendsto (fun T : ℝ ↦ γ * T / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop' hγ).atTop_div_const zero_lt_two
  exact ((Real.tendsto_exp_atTop.comp hlin).atTop_add tendsto_const_nhds).const_mul_atTop'
    (div_pos zero_lt_two (Real.sqrt_pos.mpr hγ))

end BandoKobayashiProfile

section PoincareCuspBarrier

/-- **Carlson–Griffiths–Poincaré convex cusp barrier**
$\widetilde{f}_{\mathrm{P}}(t) = -\log t$. -/
def poincareCuspBarrier (t : ℝ) : ℝ := -Real.log t

/-- Definitional unfolding of `Real.poincareCuspBarrier`. -/
theorem poincareCuspBarrier_def : poincareCuspBarrier = fun t ↦ -Real.log t := rfl

/-- Pointwise evaluation of `Real.poincareCuspBarrier`. -/
@[simp, grind =]
theorem poincareCuspBarrier_apply (t : ℝ) : poincareCuspBarrier t = -Real.log t := rfl

/-- First derivative $\widetilde{f}_{\mathrm{P}}'(t) = -t^{-1}$ across $\mathbb{R}$. -/
theorem deriv_poincareCuspBarrier (t : ℝ) : deriv poincareCuspBarrier t = -t⁻¹ := by
  have hfn : poincareCuspBarrier = -Real.log := rfl
  rw [hfn, deriv.neg, Real.deriv_log]

/-- `Real.poincareCuspBarrier` fails `Real.IsCalabiAdmissibleOn` on $(0, +\infty)$ because
$\widetilde{f}_{\mathrm{P}}'(t) = -t^{-1} < 0$. -/
theorem not_isCalabiAdmissibleOn_poincareCuspBarrier :
    ¬ IsCalabiAdmissibleOn poincareCuspBarrier (Ioi 0) := fun h ↦ by
  have hpos := h.deriv_pos (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
  rw [deriv_poincareCuspBarrier 1, inv_one] at hpos
  linarith

/-- Second derivative $\widetilde{f}_{\mathrm{P}}''(t) = (t^2)^{-1}$ across $\mathbb{R}$ (hence for
$t > 0$). -/
theorem deriv_deriv_poincareCuspBarrier (t : ℝ) :
    deriv (deriv poincareCuspBarrier) t = (t ^ 2)⁻¹ := by
  have hd_eq : deriv poincareCuspBarrier = -Inv.inv := funext deriv_poincareCuspBarrier
  rw [hd_eq, deriv.neg, deriv_inv, neg_neg]

/-- Strict positivity $\widetilde{f}_{\mathrm{P}}''(t) > 0$ for $t \neq 0$ (hence for $t > 0$). -/
theorem deriv_deriv_poincareCuspBarrier_pos {t : ℝ} (ht : t ≠ 0) :
    0 < deriv (deriv poincareCuspBarrier) t := by
  rw [deriv_deriv_poincareCuspBarrier t]; exact inv_pos.mpr (sq_pos_of_ne_zero ht)

/-- Radial arc-length element $\sqrt{\widetilde{f}_{\mathrm{P}}''(t)} = t^{-1}$ for $t > 0$. -/
theorem calabiArcLengthElement_poincareCuspBarrier {t : ℝ} (ht : 0 < t) :
    calabiArcLengthElement poincareCuspBarrier t = t⁻¹ := by
  rw [calabiArcLengthElement_apply, deriv_deriv_poincareCuspBarrier t, Real.sqrt_inv,
    Real.sqrt_sq ht.le]

/-- Exact Poincaré cusp radial arc-length integral: for $T > 0$ (hence for $T \ge 1$),
$\int_1^T \sqrt{\widetilde{f}_{\mathrm{P}}''(t)}\,dt = \log T$. -/
theorem integral_calabiArcLengthElement_poincareCuspBarrier {T : ℝ} (hT : 0 < T) :
    ∫ t in (1 : ℝ)..T, calabiArcLengthElement poincareCuspBarrier t = Real.log T := by
  have hderiv : ∀ t ∈ uIcc 1 T,
      HasDerivAt Real.log (calabiArcLengthElement poincareCuspBarrier t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1
    rw [calabiArcLengthElement_poincareCuspBarrier ht_pos]; exact Real.hasDerivAt_log ht_pos.ne'
  have hint : IntervalIntegrable (calabiArcLengthElement poincareCuspBarrier) volume 1 T :=
    ((continuousOn_id.inv₀ fun t (ht : t ∈ uIcc 1 T) ↦
      (lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1).ne').congr fun t ht ↦
        calabiArcLengthElement_poincareCuspBarrier
          (lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one, sub_zero]

/-- Divergence of $\int_1^T \sqrt{\widetilde{f}_{\mathrm{P}}''(t)}\,dt \to +\infty$ as
$T \to +\infty$. -/
theorem tendsto_integral_calabiArcLengthElement_poincareCuspBarrier_atTop :
    Tendsto (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, calabiArcLengthElement poincareCuspBarrier t)
      atTop atTop := by
  refine Real.tendsto_log_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (integral_calabiArcLengthElement_poincareCuspBarrier hT).symm

/-- Exact radial cusp volume integral: for $n \ge 1$ and $T > 0$ (hence for $T \ge 1$),
$\int_1^T t^{-(n + 1)}\,dt = \frac{1 - T^{-n}}{n}$. -/
theorem integral_rpow_neg_add_one {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) :
    ∫ t in (1 : ℝ)..T, t ^ (-((n : ℝ) + 1)) = (1 - T ^ (-(n : ℝ))) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let F : ℝ → ℝ := fun t ↦ (1 - t ^ (-(n : ℝ))) / (n : ℝ)
  have hderiv : ∀ t ∈ uIcc 1 T, HasDerivAt F (t ^ (-((n : ℝ) + 1))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1
    have hd := ((Real.hasDerivAt_rpow_const (p := -(n : ℝ)) (x := t)
      (Or.inl ht_pos.ne')).const_sub 1).div_const (n : ℝ)
    have hexp : -(n : ℝ) - 1 = -((n : ℝ) + 1) := by ring
    have hcoef : -(-(n : ℝ) * t ^ (-((n : ℝ) + 1))) / (n : ℝ) = t ^ (-((n : ℝ) + 1)) := by
      field_simp
    rw [hexp] at hd; exact hcoef ▸ hd
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-((n : ℝ) + 1))) volume 1 T :=
    (continuousOn_id.rpow_const fun t (ht : t ∈ uIcc 1 T) ↦
      Or.inl (lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1).ne').intervalIntegrable
  have hF1 : F 1 = 0 := by simp [F]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hF1, sub_zero]

/-- Finite cusp volume limit: for $n \ge 1$, $\int_1^T t^{-(n + 1)}\,dt \to \frac{1}{n}$ as
$T \to +\infty$. -/
theorem tendsto_integral_rpow_neg_add_one_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, t ^ (-((n : ℝ) + 1)))
      atTop (𝓝 (1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlim : Tendsto (fun T : ℝ ↦ (1 - T ^ (-(n : ℝ))) / (n : ℝ))
      atTop (𝓝 ((1 - 0) / (n : ℝ))) :=
    (tendsto_const_nhds.sub (tendsto_rpow_neg_atTop hn_pos)).div_const (n : ℝ)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (integral_rpow_neg_add_one hn hT).symm

/-- **Carlson–Griffiths–Poincaré Cusp Completeness vs. Finite Volume** ($n \ge 1$): the radial
arc-length integral $\int_1^T t^{-1}\,dt = \log T$ diverges to $+\infty$, whereas the radial volume
integral $\int_1^T t^{-(n + 1)}\,dt = \frac{1 - T^{-n}}{n}$ converges to $\frac{1}{n}$. -/
theorem poincareCusp_arcLength_and_volume_asymptotics {n : ℕ} (hn : 1 ≤ n) :
    (∀ T : ℝ, 0 < T → ∫ t in (1 : ℝ)..T, t⁻¹ = Real.log T) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, t⁻¹) atTop atTop ∧
      (∀ T : ℝ, 0 < T → ∫ t in (1 : ℝ)..T, t ^ (-((n : ℝ) + 1)) =
        (1 - T ^ (-(n : ℝ))) / (n : ℝ)) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (1 : ℝ)..T, t ^ (-((n : ℝ) + 1)))
        atTop (𝓝 (1 / (n : ℝ))) := by
  have harc : ∀ T : ℝ, 0 < T → ∫ t in (1 : ℝ)..T, t⁻¹ = Real.log T := fun T hT ↦ by
    have hcongr : EqOn (fun t : ℝ ↦ t⁻¹) (calabiArcLengthElement poincareCuspBarrier)
        (uIcc 1 T) := fun _ ht ↦
      (calabiArcLengthElement_poincareCuspBarrier
        (lt_of_lt_of_le (lt_min zero_lt_one hT) ht.1)).symm
    rw [intervalIntegral.integral_congr hcongr]
    exact integral_calabiArcLengthElement_poincareCuspBarrier hT
  refine ⟨harc, ?_, fun _ hT ↦ integral_rpow_neg_add_one hn hT,
    tendsto_integral_rpow_neg_add_one_atTop hn⟩
  refine Real.tendsto_log_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using (harc T hT).symm

end PoincareCuspBarrier

section ConeIndicialPolynomial

/-- **Polar-cone indicial polynomial** $P_{m, \lambda}(\delta) = \delta(\delta - (m - 2)) -
\lambda$ of an $m$-dimensional Riemannian cone at Laplace eigenvalue $\lambda$ and decay rate
$\delta$. -/
def coneIndicialPolynomial (m : ℕ) (lam δ : ℝ) : ℝ := δ * (δ - ((m : ℝ) - 2)) - lam

/-- Definitional unfolding of `Real.coneIndicialPolynomial`. -/
theorem coneIndicialPolynomial_def (m : ℕ) (lam : ℝ) :
    coneIndicialPolynomial m lam = fun δ ↦ δ * (δ - ((m : ℝ) - 2)) - lam := rfl

/-- Pointwise evaluation of `Real.coneIndicialPolynomial`. -/
@[simp, grind =]
theorem coneIndicialPolynomial_apply (m : ℕ) (lam δ : ℝ) :
    coneIndicialPolynomial m lam δ = δ * (δ - ((m : ℝ) - 2)) - lam := rfl

/-- Vanishing of the zero-mode indicial polynomial $P_{m, 0}(0) = 0$ at $\delta = 0$. -/
theorem coneIndicialPolynomial_zero_zero (m : ℕ) : coneIndicialPolynomial m 0 0 = 0 := by
  rw [coneIndicialPolynomial_apply]; ring

/-- Vanishing of the zero-mode indicial polynomial $P_{m, 0}(m - 2) = 0$ at $\delta = m - 2$. -/
theorem coneIndicialPolynomial_zero_sub_two (m : ℕ) :
    coneIndicialPolynomial m 0 ((m : ℝ) - 2) = 0 := by
  rw [coneIndicialPolynomial_apply]; ring

/-- Exact root characterization: $P_{m, 0}(\delta) = 0 \iff \delta = 0 \lor \delta = m - 2$. -/
theorem coneIndicialPolynomial_zero_eq_zero_iff (m : ℕ) (δ : ℝ) :
    coneIndicialPolynomial m 0 δ = 0 ↔ δ = 0 ∨ δ = (m : ℝ) - 2 := by
  rw [coneIndicialPolynomial_apply, sub_zero, mul_eq_zero, sub_eq_zero]

/-- **Indicial-Free Negativity**: for $\lambda \ge 0$ and $\delta \in (0, m - 2)$,
$P_{m, \lambda}(\delta) < 0$. -/
theorem coneIndicialPolynomial_neg {m : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ₀ : 0 < δ) (hδ₁ : δ < (m : ℝ) - 2) :
    coneIndicialPolynomial m lam δ < 0 := by
  rw [coneIndicialPolynomial_apply]; linarith [mul_neg_of_pos_of_neg hδ₀ (sub_neg.mpr hδ₁)]

/-- Nonvanishing $P_{m, \lambda}(\delta) \neq 0$ across $\lambda \ge 0$ and
$\delta \in (0, m - 2)$. -/
theorem coneIndicialPolynomial_ne_zero {m : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ₀ : 0 < δ) (hδ₁ : δ < (m : ℝ) - 2) :
    coneIndicialPolynomial m lam δ ≠ 0 :=
  (coneIndicialPolynomial_neg hlam hδ₀ hδ₁).ne

/-- Exact characterization of the zero-mode negativity window for $m \ge 2$:
$P_{m, 0}(\delta) < 0 \iff 0 < \delta < m - 2$. -/
theorem coneIndicialPolynomial_zero_neg_iff {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    coneIndicialPolynomial m 0 δ < 0 ↔ 0 < δ ∧ δ < (m : ℝ) - 2 := by
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  refine ⟨fun h ↦ ?_, fun ⟨hδ₀, hδ₁⟩ ↦ coneIndicialPolynomial_neg le_rfl hδ₀ hδ₁⟩
  rw [coneIndicialPolynomial_apply, sub_zero, mul_neg_iff] at h
  rcases h with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · exact ⟨hpos, sub_lt_zero.mp hneg⟩
  · exfalso; linarith [sub_pos.mp hpos]

/-- The indicial-free interval $(0, m - 2)$ is nonempty if and only if $m \ge 3$. -/
theorem nonempty_indicialWindow_iff (m : ℕ) :
    (Ioo (0 : ℝ) ((m : ℝ) - 2)).Nonempty ↔ 3 ≤ m := by
  rw [nonempty_Ioo]
  refine ⟨fun h ↦ ?_, fun hm ↦ ?_⟩
  · have hm_lt : (2 : ℝ) < m := by linarith
    exact Nat.lt_iff_add_one_le.mp (by exact_mod_cast hm_lt : 2 < m)
  · have hm_ge : (3 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    linarith

/-- **Shifted Laplacian Weight Window** in real dimension $m = 2n$: $\delta - 2 \in (0, 2n - 2)
\iff 2 < \delta < 2n$. -/
theorem sub_two_mem_indicialWindow_iff (n : ℕ) (δ : ℝ) :
    (0 < δ - 2 ∧ δ - 2 < 2 * (n : ℝ) - 2) ↔ 2 < δ ∧ δ < 2 * (n : ℝ) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- The weighted Laplacian target window $(2, 2n)$ is nonempty if and only if $n \ge 2$. -/
theorem exists_laplacian_indicial_weight_iff (n : ℕ) :
    (∃ δ : ℝ, 2 < δ ∧ δ < 2 * (n : ℝ)) ↔ 2 ≤ n := by
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ ?_, fun hn ↦ ⟨3, by norm_num, ?_⟩⟩
  · exact Nat.lt_iff_add_one_le.mp (Nat.one_lt_cast.mp (by linarith : (1 : ℝ) < n))
  · have hn_ge : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith

/-- For $\lambda \ge 0$ and $2 < \delta < 2n$, $P_{2n, \lambda}(\delta - 2) < 0$. -/
theorem coneIndicialPolynomial_sub_two_neg {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ₀ : 2 < δ) (hδ₁ : δ < 2 * (n : ℝ)) :
    coneIndicialPolynomial (2 * n) lam (δ - 2) < 0 := by
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  refine coneIndicialPolynomial_neg hlam (by linarith) ?_
  rw [hcast]; linarith

/-- Nonvanishing $P_{2n, \lambda}(\delta - 2) \neq 0$ across $2 < \delta < 2n$ for $\lambda \ge
0$. -/
theorem coneIndicialPolynomial_sub_two_ne_zero {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ₀ : 2 < δ) (hδ₁ : δ < 2 * (n : ℝ)) :
    coneIndicialPolynomial (2 * n) lam (δ - 2) ≠ 0 :=
  (coneIndicialPolynomial_sub_two_neg hlam hδ₀ hδ₁).ne

/-- **Iterated Biharmonic Shifted Weight Window** in real dimension $m = 2n$: both $\delta - 2$ and
$\delta - 4$ lie in $(0, 2n - 2)$ if and only if $4 < \delta < 2n$. -/
theorem sub_two_and_sub_four_mem_indicialWindow_iff (n : ℕ) (δ : ℝ) :
    ((0 < δ - 2 ∧ δ - 2 < 2 * (n : ℝ) - 2) ∧ (0 < δ - 4 ∧ δ - 4 < 2 * (n : ℝ) - 2)) ↔
      4 < δ ∧ δ < 2 * (n : ℝ) := by
  refine ⟨fun ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- The biharmonic target weight window $(4, 2n)$ is nonempty if and only if $n \ge 3$. -/
theorem exists_biharmonic_indicial_weight_iff (n : ℕ) :
    (∃ δ : ℝ, 4 < δ ∧ δ < 2 * (n : ℝ)) ↔ 3 ≤ n := by
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ ?_, fun hn ↦ ⟨5, by norm_num, ?_⟩⟩
  · have hn_gt : (2 : ℝ) < n := by linarith
    exact Nat.lt_iff_add_one_le.mp (by exact_mod_cast hn_gt : 2 < n)
  · have hn_ge : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith

/-- Simultaneous indicial negativity $P_{2n, \lambda}(\delta - 2) < 0$ and
$P_{2n, \lambda}(\delta - 4) < 0$ for $\lambda \ge 0$ and $4 < \delta < 2n$. -/
theorem coneIndicialPolynomial_biharmonic_neg {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ₀ : 4 < δ) (hδ₁ : δ < 2 * (n : ℝ)) :
    coneIndicialPolynomial (2 * n) lam (δ - 2) < 0 ∧
      coneIndicialPolynomial (2 * n) lam (δ - 4) < 0 := by
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  refine ⟨coneIndicialPolynomial_sub_two_neg hlam (by linarith) hδ₁,
    coneIndicialPolynomial_neg hlam (by linarith) ?_⟩
  rw [hcast]; linarith

/-- Simultaneous indicial nonvanishing $P_{2n, \lambda}(\delta - 2) \neq 0$ and
$P_{2n, \lambda}(\delta - 4) \neq 0$ across $4 < \delta < 2n$ for $\lambda \ge 0$. -/
theorem coneIndicialPolynomial_biharmonic_ne_zero {n : ℕ} {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ₀ : 4 < δ) (hδ₁ : δ < 2 * (n : ℝ)) :
    coneIndicialPolynomial (2 * n) lam (δ - 2) ≠ 0 ∧
      coneIndicialPolynomial (2 * n) lam (δ - 4) ≠ 0 :=
  ⟨(coneIndicialPolynomial_biharmonic_neg hlam hδ₀ hδ₁).1.ne,
   (coneIndicialPolynomial_biharmonic_neg hlam hδ₀ hδ₁).2.ne⟩

end ConeIndicialPolynomial

end Real
