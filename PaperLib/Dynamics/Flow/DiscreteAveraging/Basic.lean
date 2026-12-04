module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Discrete Trigonometric Partial Sums, Switched Outage Bounds, and Discrete Gronwall Estimates

This module establishes domain-agnostic discrete averaging tools used in discrete-time oscillators,
sampled-data control, and switched dynamical systems:

1. **Discrete trigonometric partial sums and period orthogonality**:
   Uniform Dirichlet-kernel bounds `PaperLib.Dynamics.abs_sum_range_sin_le` and
   `PaperLib.Dynamics.abs_sum_range_cos_le` on `Finset.range n`, shifted `Finset.Ico s (s + n)`
   formulas `PaperLib.Dynamics.sum_range_sin_add_mul_eq` and
   `PaperLib.Dynamics.sum_range_cos_add_mul_eq`, general periodic block reduction
   `PaperLib.Dynamics.sum_Ico_eq_sum_range_of_periodic` and
   `PaperLib.Dynamics.abs_sum_Ico_le_of_periodic`, exact period-`m` orthogonality identities for
   `sin`, `cos`, `sin ^ 2`, `cos ^ 2`, `sin * cos`, `sin ^ 3`, and autocorrelation `sin * sin (· -
   j)`, together with uniform interval error bounds
   `PaperLib.Dynamics.abs_sum_Ico_sin_sq_sub_half_le`,
   `PaperLib.Dynamics.abs_sum_Ico_sin_mul_sin_sub_le`, and
   `PaperLib.Dynamics.abs_sum_Ico_sin_cube_le`.
2. **Switched outage duration and Lyapunov contraction**:
   Boolean switching outage and active sets `PaperLib.Dynamics.outageFinset`,
   `PaperLib.Dynamics.activeFinset`, cardinality counters `PaperLib.Dynamics.outageCount`,
   `PaperLib.Dynamics.activeCount`, `{0, 1}`-valued real indicator bridges
   `PaperLib.Dynamics.sum_indicator_eq_activeCount` and
   `PaperLib.Dynamics.sum_one_sub_indicator_eq_outageCount`, the affine outage-ratio predicate
   `PaperLib.Dynamics.HasOutageRatioBound`, and switched Lyapunov decay bounds
   `PaperLib.Dynamics.le_pow_of_switched_lyapunov`,
   `PaperLib.Dynamics.le_exp_of_switched_lyapunov`, and
   `PaperLib.Dynamics.tendsto_zero_of_switched_lyapunov`.
3. **Discrete Gronwall and contractive perturbation bounds**:
   Explicit exponential Grönwall estimates `PaperLib.Dynamics.le_of_discrete_gronwall`,
   `PaperLib.Dynamics.le_of_discrete_gronwall_Ico`, and
   `PaperLib.Dynamics.le_of_discrete_gronwall_shift`, and switched contractive affine perturbation
   bounds `PaperLib.Dynamics.le_of_contractive_perturbation`,
   `PaperLib.Dynamics.le_of_contractive_perturbation_le_sum`,
   `PaperLib.Dynamics.le_of_contractive_perturbation_exp`, and
   `PaperLib.Dynamics.le_of_contractive_perturbation_const_forcing`.
4. **Positive and sharpness witnesses**:
   Alternating-switch contraction witness `PaperLib.Dynamics.altSwitch` and
   `PaperLib.Dynamics.altLyapunov` at outage ratio `1 / 2`, always-outage sharpness at `ν = 1`, and
   period-`4` trigonometric orthogonality and Dirichlet-bound sharpness witnesses.

## Main declarations

- `PaperLib.Dynamics.sin_div_two_ne_zero_iff`, `PaperLib.Dynamics.abs_sum_range_sin_le`,
  `PaperLib.Dynamics.abs_sum_range_cos_le`,
  `PaperLib.Dynamics.abs_sum_range_sin_le_of_sin_ne_zero`,
  `PaperLib.Dynamics.abs_sum_range_cos_le_of_sin_ne_zero`,
  `PaperLib.Dynamics.sum_range_sin_add_mul_eq`, `PaperLib.Dynamics.sum_range_cos_add_mul_eq`,
  `PaperLib.Dynamics.abs_sum_Ico_sin_le`, `PaperLib.Dynamics.abs_sum_Ico_cos_le`.
- `PaperLib.Dynamics.sum_Ico_eq_sum_range_of_periodic`,
  `PaperLib.Dynamics.sum_Ico_mul_of_periodic`,
  `PaperLib.Dynamics.sum_Ico_eq_sum_Ico_mod_of_periodic`,
  `PaperLib.Dynamics.abs_sum_Ico_le_of_periodic`,
  `PaperLib.Dynamics.sum_range_sin_period_add_eq_zero`,
  `PaperLib.Dynamics.sum_range_cos_period_add_eq_zero`,
  `PaperLib.Dynamics.sum_range_sin_period_eq_zero`,
  `PaperLib.Dynamics.sum_range_cos_period_eq_zero`,
  `PaperLib.Dynamics.sum_range_sin_sq_period_eq`, `PaperLib.Dynamics.sum_range_cos_sq_period_eq`,
  `PaperLib.Dynamics.sum_range_sin_mul_cos_period_eq_zero`,
  `PaperLib.Dynamics.sum_range_sin_cube_period_eq_zero`,
  `PaperLib.Dynamics.sum_range_sin_mul_sin_sub_period_eq`,
  `PaperLib.Dynamics.abs_sum_Ico_sin_sq_sub_half_le`,
  `PaperLib.Dynamics.abs_sum_Ico_sin_mul_sin_sub_le`, `PaperLib.Dynamics.abs_sum_Ico_sin_cube_le`.
- `PaperLib.Dynamics.outageFinset`, `PaperLib.Dynamics.activeFinset`,
  `PaperLib.Dynamics.outageCount`, `PaperLib.Dynamics.activeCount`,
  `PaperLib.Dynamics.outageCount_add`, `PaperLib.Dynamics.outageCount_le`,
  `PaperLib.Dynamics.activeCount_add`, `PaperLib.Dynamics.activeCount_le`,
  `PaperLib.Dynamics.activeCount_add_outageCount_eq`,
  `PaperLib.Dynamics.activeCount_eq_sub_outageCount`,
  `PaperLib.Dynamics.sum_ite_one_zero_eq_activeCount`,
  `PaperLib.Dynamics.sum_ite_zero_one_eq_outageCount`,
  `PaperLib.Dynamics.sum_indicator_eq_activeCount`,
  `PaperLib.Dynamics.sum_one_sub_indicator_eq_outageCount`,
  `PaperLib.Dynamics.HasOutageRatioBound`, `PaperLib.Dynamics.outageCount_zero_le`.
- `PaperLib.Dynamics.le_pow_mul_pow_of_switched_lyapunov`,
  `PaperLib.Dynamics.le_pow_of_switched_lyapunov_from`,
  `PaperLib.Dynamics.le_pow_of_switched_lyapunov`,
  `PaperLib.Dynamics.le_exp_of_switched_lyapunov`,
  `PaperLib.Dynamics.tendsto_zero_of_switched_lyapunov`.
- `PaperLib.Dynamics.le_of_discrete_gronwall`, `PaperLib.Dynamics.le_of_discrete_gronwall_Ico`,
  `PaperLib.Dynamics.le_of_discrete_gronwall_shift`,
  `PaperLib.Dynamics.prod_ite_eq_pow_activeCount`,
  `PaperLib.Dynamics.le_of_contractive_perturbation`,
  `PaperLib.Dynamics.le_of_contractive_perturbation_le_sum`,
  `PaperLib.Dynamics.le_of_contractive_perturbation_exp`,
  `PaperLib.Dynamics.le_of_contractive_perturbation_const_forcing`.
- `PaperLib.Dynamics.altSwitch`, `PaperLib.Dynamics.hasOutageRatioBound_altSwitch`,
  `PaperLib.Dynamics.altLyapunov`, `PaperLib.Dynamics.altLyapunov_le_exp`,
  `PaperLib.Dynamics.tendsto_altLyapunov_zero`, `PaperLib.Dynamics.outageCount_const_false`,
  `PaperLib.Dynamics.hasOutageRatioBound_const_false`,
  `PaperLib.Dynamics.not_hasOutageRatioBound_const_false_of_lt_one`,
  `PaperLib.Dynamics.not_tendsto_const_one_switched`,
  `PaperLib.Dynamics.sum_range_sin_four_eq_zero`, `PaperLib.Dynamics.sum_range_cos_four_eq_zero`,
  `PaperLib.Dynamics.sum_range_sin_sq_four_eq`,
  `PaperLib.Dynamics.sum_range_sin_cube_four_eq_zero`,
  `PaperLib.Dynamics.sum_Ico_sin_four_one_eq_one`,
  `PaperLib.Dynamics.abs_sum_Ico_sin_sq_sub_half_four_one_eq`,
  `PaperLib.Dynamics.abs_sum_range_sin_sharp_pi_div_two`.
-/

public section

namespace PaperLib.Dynamics

/-! ### 1. Discrete Trigonometric Partial Sums and Period Orthogonality -/

section TrigPartialSums

/-- Nonvanishing of `Real.sin (a / 2)` is equivalent to `a` not being an integer multiple of
$2\pi$. -/
theorem sin_div_two_ne_zero_iff {a : ℝ} :
    Real.sin (a / 2) ≠ 0 ↔ ∀ k : ℤ, a ≠ k * (2 * Real.pi) := by
  rw [Real.sin_ne_zero_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · intro h ha
    apply h
    rw [ha]
    ring
  · intro h ha
    apply h
    linarith

/-- Uniform Dirichlet bound for discrete sine sums over `Finset.range n`:
$|\sum_{i=0}^{n-1} \sin(a i + b)| \le 1 / |\sin(a / 2)|$ whenever $a \notin 2\pi\mathbb{Z}$. -/
theorem abs_sum_range_sin_le {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * (2 * Real.pi)) (b : ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, Real.sin (a * i + b)| ≤ 1 / |Real.sin (a / 2)| := by
  rw [Real.sum_sin n ha b, abs_div, abs_mul]
  have hden : 0 < |Real.sin (a / 2)| := abs_pos.mpr (sin_div_two_ne_zero_iff.mpr ha)
  have hnum : |Real.sin (n * a / 2)| * |Real.sin ((n - 1) * a / 2 + b)| ≤ 1 := by
    calc
      |Real.sin (n * a / 2)| * |Real.sin ((n - 1) * a / 2 + b)|
        ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Uniform Dirichlet bound for discrete cosine sums over `Finset.range n`:
$|\sum_{i=0}^{n-1} \cos(a i + b)| \le 1 / |\sin(a / 2)|$ whenever $a \notin 2\pi\mathbb{Z}$. -/
theorem abs_sum_range_cos_le {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * (2 * Real.pi)) (b : ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, Real.cos (a * i + b)| ≤ 1 / |Real.sin (a / 2)| := by
  rw [Real.sum_cos n ha b, abs_div, abs_mul]
  have hden : 0 < |Real.sin (a / 2)| := abs_pos.mpr (sin_div_two_ne_zero_iff.mpr ha)
  have hnum : |Real.sin (n * a / 2)| * |Real.cos ((n - 1) * a / 2 + b)| ≤ 1 := by
    calc
      |Real.sin (n * a / 2)| * |Real.cos ((n - 1) * a / 2 + b)|
        ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Uniform Dirichlet bound for discrete sine sums parameterized by `Real.sin (a / 2) ≠ 0`. -/
theorem abs_sum_range_sin_le_of_sin_ne_zero {a : ℝ} (ha : Real.sin (a / 2) ≠ 0) (b : ℝ)
    (n : ℕ) :
    |∑ i ∈ Finset.range n, Real.sin (a * i + b)| ≤ 1 / |Real.sin (a / 2)| :=
  abs_sum_range_sin_le (sin_div_two_ne_zero_iff.mp ha) b n

/-- Uniform Dirichlet bound for discrete cosine sums parameterized by `Real.sin (a / 2) ≠ 0`. -/
theorem abs_sum_range_cos_le_of_sin_ne_zero {a : ℝ} (ha : Real.sin (a / 2) ≠ 0) (b : ℝ)
    (n : ℕ) :
    |∑ i ∈ Finset.range n, Real.cos (a * i + b)| ≤ 1 / |Real.sin (a / 2)| :=
  abs_sum_range_cos_le (sin_div_two_ne_zero_iff.mp ha) b n

/-- Closed-form Dirichlet sum for `Real.sin (a * i + b)` over the shifted interval
`Finset.Ico s (s + n)`. -/
theorem sum_range_sin_add_mul_eq (s n : ℕ) {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * (2 * Real.pi))
    (b : ℝ) :
    ∑ i ∈ Finset.Ico s (s + n), Real.sin (a * i + b) =
      Real.sin (n * a / 2) * Real.sin ((n - 1) * a / 2 + (a * s + b)) / Real.sin (a / 2) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift :
      (∑ j ∈ Finset.range n, Real.sin (a * ↑(s + j) + b)) =
        ∑ j ∈ Finset.range n, Real.sin (a * j + (a * s + b)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  rw [hshift, Real.sum_sin n ha (a * s + b)]

/-- Closed-form Dirichlet sum for `Real.cos (a * i + b)` over the shifted interval
`Finset.Ico s (s + n)`. -/
theorem sum_range_cos_add_mul_eq (s n : ℕ) {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * (2 * Real.pi))
    (b : ℝ) :
    ∑ i ∈ Finset.Ico s (s + n), Real.cos (a * i + b) =
      Real.sin (n * a / 2) * Real.cos ((n - 1) * a / 2 + (a * s + b)) / Real.sin (a / 2) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift :
      (∑ j ∈ Finset.range n, Real.cos (a * ↑(s + j) + b)) =
        ∑ j ∈ Finset.range n, Real.cos (a * j + (a * s + b)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  rw [hshift, Real.sum_cos n ha (a * s + b)]

/-- Uniform Dirichlet bound for discrete sine sums over `Finset.Ico s (s + n)`. -/
theorem abs_sum_Ico_sin_le (s n : ℕ) {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * (2 * Real.pi))
    (b : ℝ) :
    |∑ i ∈ Finset.Ico s (s + n), Real.sin (a * i + b)| ≤ 1 / |Real.sin (a / 2)| := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift :
      (∑ j ∈ Finset.range n, Real.sin (a * ↑(s + j) + b)) =
        ∑ j ∈ Finset.range n, Real.sin (a * j + (a * s + b)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  rw [hshift]
  exact abs_sum_range_sin_le ha (a * s + b) n

/-- Uniform Dirichlet bound for discrete cosine sums over `Finset.Ico s (s + n)`. -/
theorem abs_sum_Ico_cos_le (s n : ℕ) {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * (2 * Real.pi))
    (b : ℝ) :
    |∑ i ∈ Finset.Ico s (s + n), Real.cos (a * i + b)| ≤ 1 / |Real.sin (a / 2)| := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hshift :
      (∑ j ∈ Finset.range n, Real.cos (a * ↑(s + j) + b)) =
        ∑ j ∈ Finset.range n, Real.cos (a * j + (a * s + b)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  rw [hshift]
  exact abs_sum_range_cos_le ha (a * s + b) n

end TrigPartialSums

section PeriodicOrthogonality

private lemma periodic_add_mul {E : Type*} {g : ℕ → E} {m : ℕ}
    (hg : ∀ k, g (k + m) = g k) (k q : ℕ) : g (k + q * m) = g k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, hg, ih]

private lemma periodic_eq_mod {E : Type*} {g : ℕ → E} {m : ℕ}
    (hg : ∀ k, g (k + m) = g k) (n : ℕ) : g n = g (n % m) := by
  have hdiv : n % m + (n / m) * m = n := by
    simpa [mul_comm] using Nat.mod_add_div n m
  conv_lhs => rw [← hdiv]
  exact periodic_add_mul hg (n % m) (n / m)

/-- Any `m`-periodic sequence (`m > 0`) has identical sums over every length-`m` interval
`Finset.Ico s (s + m)` and `Finset.range m`. -/
theorem sum_Ico_eq_sum_range_of_periodic {E : Type*} [AddCommMonoid E] {g : ℕ → E} {m : ℕ}
    (hm : 0 < m) (hg : ∀ k, g (k + m) = g k) (s : ℕ) :
    ∑ k ∈ Finset.Ico s (s + m), g k = ∑ r ∈ Finset.range m, g r := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_bij (fun r _ ↦ (s + r) % m) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  · intro r₁ hr₁ r₂ hr₂ heq
    have hr₁' : r₁ < m := Finset.mem_range.mp hr₁
    have hr₂' : r₂ < m := Finset.mem_range.mp hr₂
    have hmod : s + r₁ ≡ s + r₂ [MOD m] := heq
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' s hmod) hr₁' hr₂'
  · intro t ht
    have ht' : t < m := Finset.mem_range.mp ht
    refine ⟨(m - s % m + t) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    have hs_lt : s % m < m := Nat.mod_lt _ hm
    calc
      (s + (m - s % m + t) % m) % m
        = (s + (m - s % m + t)) % m := Nat.add_mod_mod _ _ _
      _ = (m * (s / m) + s % m + (m - s % m + t)) % m := by
          rw [Nat.div_add_mod]
      _ = (m * (s / m + 1) + t) % m := by
          congr 1
          rw [Nat.mul_succ]
          omega
      _ = t % m := Nat.mul_add_mod _ _ _
      _ = t := Nat.mod_eq_of_lt ht'
  · intro r _
    exact periodic_eq_mod hg (s + r)

/-- Summing an `m`-periodic sequence over `q` full periods `Finset.Ico s (s + q * m)` equals
`q • ∑ r ∈ Finset.range m, g r`. -/
theorem sum_Ico_mul_of_periodic {E : Type*} [AddCommMonoid E] {g : ℕ → E} {m : ℕ}
    (hm : 0 < m) (hg : ∀ k, g (k + m) = g k) (s q : ℕ) :
    ∑ k ∈ Finset.Ico s (s + q * m), g k = q • ∑ r ∈ Finset.range m, g r := by
  induction q generalizing s with
  | zero => simp
  | succ q ih =>
    have hle₁ : s ≤ s + m := Nat.le_add_right s m
    have hle₂ : s + m ≤ s + (q + 1) * m := by
      rw [Nat.succ_mul]
      omega
    rw [← Finset.sum_Ico_consecutive g hle₁ hle₂]
    have heq : s + (q + 1) * m = (s + m) + q * m := by
      rw [Nat.succ_mul]
      omega
    rw [heq, sum_Ico_eq_sum_range_of_periodic hm hg s, ih (s + m), add_comm, succ_nsmul]

/-- Euclidean block-remainder decomposition for a sum of an `m`-periodic sequence over
`Finset.Ico s (s + n)`. -/
theorem sum_Ico_eq_sum_Ico_mod_of_periodic {E : Type*} [AddCommMonoid E] {g : ℕ → E} {m : ℕ}
    (hm : 0 < m) (hg : ∀ k, g (k + m) = g k) (s n : ℕ) :
    ∑ k ∈ Finset.Ico s (s + n), g k =
      (n / m) • ∑ r ∈ Finset.range m, g r +
        ∑ k ∈ Finset.Ico (s + (n / m) * m) (s + n), g k := by
  have hle₁ : s ≤ s + (n / m) * m := Nat.le_add_right _ _
  have hle₂ : s + (n / m) * m ≤ s + n := Nat.add_le_add_left (Nat.div_mul_le_self n m) s
  rw [← Finset.sum_Ico_consecutive g hle₁ hle₂, sum_Ico_mul_of_periodic hm hg s (n / m)]

/-- Uniform partial-sum bound for any bounded `m`-periodic sequence with zero period sum:
$|\sum_{k=s}^{s+n-1} g(k)| \le m C$ whenever $|g(k)| \le C$ and $\sum_{r=0}^{m-1} g(r) = 0$. -/
theorem abs_sum_Ico_le_of_periodic {g : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ k, g (k + m) = g k) (hzero : ∑ r ∈ Finset.range m, g r = 0)
    {C : ℝ} (hbound : ∀ k, |g k| ≤ C) (s n : ℕ) :
    |∑ k ∈ Finset.Ico s (s + n), g k| ≤ (m : ℝ) * C := by
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hbound 0)
  rw [sum_Ico_eq_sum_Ico_mod_of_periodic hm hg s n, hzero, smul_zero, zero_add]
  have hlen : (s + n) - (s + (n / m) * m) = n % m := by
    have hdiv : (n / m) * m + n % m = n := by
      simpa [mul_comm] using Nat.div_add_mod n m
    omega
  calc
    |∑ k ∈ Finset.Ico (s + (n / m) * m) (s + n), g k|
      ≤ ∑ k ∈ Finset.Ico (s + (n / m) * m) (s + n), |g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ico (s + (n / m) * m) (s + n), C :=
        Finset.sum_le_sum fun k _ ↦ hbound k
    _ = ((Finset.Ico (s + (n / m) * m) (s + n)).card : ℝ) * C := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((n % m : ℕ) : ℝ) * C := by rw [Nat.card_Ico, hlen]
    _ ≤ (m : ℝ) * C := by
        gcongr
        exact_mod_cast (Nat.mod_lt n hm).le

private lemma nat_mul_two_pi_div_ne_int_mul_two_pi {c m : ℕ} (hm : 0 < m) (hdvd : ¬ m ∣ c) :
    ∀ k : ℤ, (c : ℝ) * (2 * Real.pi / m) ≠ k * (2 * Real.pi) := by
  intro k heq
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (c : ℝ) / m = k := by
    apply mul_right_cancel₀ h2pi
    calc
      ((c : ℝ) / m) * (2 * Real.pi) = (c : ℝ) * (2 * Real.pi / m) := by ring
      _ = k * (2 * Real.pi) := heq
  have h2 : (c : ℝ) = (k : ℝ) * (m : ℝ) := (div_eq_iff hm_ne).mp h1
  have h3 : (c : ℤ) = k * (m : ℤ) := by exact_mod_cast h2
  have hk_nonneg : 0 ≤ k := by
    by_contra hk_neg
    have hlt : k ≤ -1 := by omega
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hmul : k * (m : ℤ) ≤ -1 * (m : ℤ) := Int.mul_le_mul_of_nonneg_right hlt hm_pos.le
    omega
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hnat : c = q * m := by exact_mod_cast h3
  exact hdvd ⟨q, by rw [hnat, mul_comm]⟩

private lemma two_pi_div_ne_int_mul_two_pi {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℤ, 2 * Real.pi / m ≠ k * (2 * Real.pi) := by
  have hdvd : ¬ m ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by omega)
  simpa using nat_mul_two_pi_div_ne_int_mul_two_pi (by omega : 0 < m) hdvd

private lemma two_mul_two_pi_div_ne_int_mul_two_pi {m : ℕ} (hm : 3 ≤ m) :
    ∀ k : ℤ, 2 * (2 * Real.pi / m) ≠ k * (2 * Real.pi) := by
  have hdvd : ¬ m ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simpa using nat_mul_two_pi_div_ne_int_mul_two_pi (by omega : 0 < m) hdvd

/-- Full-period sum of phase-shifted sines at frequency $2\pi / m$ ($m \ge 2$) vanishes. -/
theorem sum_range_sin_period_add_eq_zero {m : ℕ} (hm : 2 ≤ m) (b : ℝ) :
    ∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r + b) = 0 := by
  rw [Real.sum_sin m (two_pi_div_ne_int_mul_two_pi hm) b]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have harg : (m : ℝ) * (2 * Real.pi / m) / 2 = Real.pi := by
    field_simp
  rw [harg, Real.sin_pi, zero_mul, zero_div]

/-- Full-period sum of phase-shifted cosines at frequency $2\pi / m$ ($m \ge 2$) vanishes. -/
theorem sum_range_cos_period_add_eq_zero {m : ℕ} (hm : 2 ≤ m) (b : ℝ) :
    ∑ r ∈ Finset.range m, Real.cos (2 * Real.pi / m * r + b) = 0 := by
  rw [Real.sum_cos m (two_pi_div_ne_int_mul_two_pi hm) b]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have harg : (m : ℝ) * (2 * Real.pi / m) / 2 = Real.pi := by
    field_simp
  rw [harg, Real.sin_pi, zero_mul, zero_div]

private lemma sum_range_cos_two_mul_period_add_eq_zero {m : ℕ} (hm : 3 ≤ m) (b : ℝ) :
    ∑ r ∈ Finset.range m, Real.cos (2 * (2 * Real.pi / m) * r + b) = 0 := by
  rw [Real.sum_cos m (two_mul_two_pi_div_ne_int_mul_two_pi hm) b]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have harg : (m : ℝ) * (2 * (2 * Real.pi / m)) / 2 = 2 * Real.pi := by
    field_simp
  rw [harg, Real.sin_two_pi, zero_mul, zero_div]

private lemma sum_range_sin_two_mul_period_add_eq_zero {m : ℕ} (hm : 3 ≤ m) (b : ℝ) :
    ∑ r ∈ Finset.range m, Real.sin (2 * (2 * Real.pi / m) * r + b) = 0 := by
  rw [Real.sum_sin m (two_mul_two_pi_div_ne_int_mul_two_pi hm) b]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have harg : (m : ℝ) * (2 * (2 * Real.pi / m)) / 2 = 2 * Real.pi := by
    field_simp
  rw [harg, Real.sin_two_pi, zero_mul, zero_div]

/-- Full-period sum of $\sin(2\pi r / m)$ vanishes for every $m \ge 2$. -/
theorem sum_range_sin_period_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) = 0 := by
  simpa using sum_range_sin_period_add_eq_zero hm 0

/-- Full-period sum of $\cos(2\pi r / m)$ vanishes for every $m \ge 2$. -/
theorem sum_range_cos_period_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ r ∈ Finset.range m, Real.cos (2 * Real.pi / m * r) = 0 := by
  simpa using sum_range_cos_period_add_eq_zero hm 0

/-- Full-period sum of $\sin^2(2\pi r / m)$ equals $m / 2$ for every $m \ge 3$. -/
theorem sum_range_sin_sq_period_eq {m : ℕ} (hm : 3 ≤ m) :
    ∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) ^ 2 = (m : ℝ) / 2 := by
  have hterm :
      (∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) ^ 2) =
        ∑ r ∈ Finset.range m,
          ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * (2 * Real.pi / m) * r + 0)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.sin_sq_eq_half_sub, show 2 * (2 * Real.pi / m * r) = 2 * (2 * Real.pi / m) * r + 0 by
      ring]
    ring
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_cos_two_mul_period_add_eq_zero hm 0, mul_zero, sub_zero]
  ring

/-- Full-period sum of $\cos^2(2\pi r / m)$ equals $m / 2$ for every $m \ge 3$. -/
theorem sum_range_cos_sq_period_eq {m : ℕ} (hm : 3 ≤ m) :
    ∑ r ∈ Finset.range m, Real.cos (2 * Real.pi / m * r) ^ 2 = (m : ℝ) / 2 := by
  have hterm :
      (∑ r ∈ Finset.range m, Real.cos (2 * Real.pi / m * r) ^ 2) =
        ∑ r ∈ Finset.range m,
          ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * (2 * Real.pi / m) * r + 0)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.cos_sq, show 2 * (2 * Real.pi / m * r) = 2 * (2 * Real.pi / m) * r + 0 by ring]
    ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_cos_two_mul_period_add_eq_zero hm 0, mul_zero, add_zero]
  ring

/-- Full-period cross-sum of $\sin(2\pi r / m) \cos(2\pi r / m)$ vanishes for $m \ge 3$. -/
theorem sum_range_sin_mul_cos_period_eq_zero {m : ℕ} (hm : 3 ≤ m) :
    ∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) * Real.cos (2 * Real.pi / m * r) = 0 := by
  have hterm :
      (∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) * Real.cos (2 * Real.pi / m * r)) =
        ∑ r ∈ Finset.range m, (1 / 2 : ℝ) * Real.sin (2 * (2 * Real.pi / m) * r + 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 : Real.sin (2 * (2 * Real.pi / m * r)) =
        2 * Real.sin (2 * Real.pi / m * r) * Real.cos (2 * Real.pi / m * r) :=
      Real.sin_two_mul _
    have harg : 2 * (2 * Real.pi / m * r) = 2 * (2 * Real.pi / m) * r + 0 := by ring
    rw [harg] at h2
    linarith
  rw [hterm, ← Finset.mul_sum, sum_range_sin_two_mul_period_add_eq_zero hm 0, mul_zero]

/-- Full-period sum of $\sin^3(2\pi r / m)$ vanishes for every $m \ge 2$. -/
theorem sum_range_sin_cube_period_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) ^ 3 = 0 := by
  have hterm :
      (∑ r ∈ Finset.range m, Real.sin (2 * Real.pi / m * r) ^ 3) =
        ∑ r ∈ Finset.range m,
          ((3 / 4 : ℝ) * Real.sin (2 * Real.pi / m * r) -
            (1 / 4 : ℝ) * Real.sin (3 * (2 * Real.pi / m) * r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h3 : Real.sin (3 * (2 * Real.pi / m * r)) =
        3 * Real.sin (2 * Real.pi / m * r) - 4 * Real.sin (2 * Real.pi / m * r) ^ 3 :=
      Real.sin_three_mul _
    have harg : 3 * (2 * Real.pi / m * r) = 3 * (2 * Real.pi / m) * r := by ring
    rw [harg] at h3
    linarith
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_range_sin_period_eq_zero hm, mul_zero, zero_sub]
  have h3sum : ∑ r ∈ Finset.range m, Real.sin (3 * (2 * Real.pi / m) * r) = 0 := by
    by_cases hm3 : m = 3
    · subst hm3
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have harg : 3 * (2 * Real.pi / ((3 : ℕ) : ℝ)) * (r : ℝ) = (r : ℕ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [harg]
      simpa using Real.sin_add_nat_mul_two_pi 0 r
    · have hdvd : ¬ m ∣ 3 := by
        rintro ⟨k, hk⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · omega
        · have hk1 : k = 1 ∨ 2 ≤ k := by omega
          rcases hk1 with rfl | hk2
          · exact hm3 (by omega)
          · nlinarith
      have hne := nat_mul_two_pi_div_ne_int_mul_two_pi (by omega : 0 < m) hdvd
      have hsum := Real.sum_sin m hne 0
      simp only [add_zero, Nat.cast_ofNat] at hsum
      rw [hsum]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have harg : (m : ℝ) * (3 * (2 * Real.pi / m)) / 2 = (3 : ℕ) * Real.pi := by
        push_cast
        field_simp
      rw [harg, Real.sin_nat_mul_pi, zero_mul, zero_div]
  rw [h3sum, mul_zero, neg_zero]

/-- Full-period autocorrelation sum for $\sin(2\pi r / m)$ shifted by $j \in \mathbb{N}$
($m \ge 3$):
$\sum_{r=0}^{m-1} \sin(2\pi r / m)\sin(2\pi (r - j) / m) = (m / 2)\cos(2\pi j / m)$. -/
theorem sum_range_sin_mul_sin_sub_period_eq {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    ∑ r ∈ Finset.range m,
      Real.sin (2 * Real.pi / m * r) * Real.sin (2 * Real.pi / m * ((r : ℝ) - j)) =
      (m : ℝ) / 2 * Real.cos (2 * Real.pi / m * j) := by
  have hterm :
      (∑ r ∈ Finset.range m,
        Real.sin (2 * Real.pi / m * r) * Real.sin (2 * Real.pi / m * ((r : ℝ) - j))) =
        ∑ r ∈ Finset.range m,
          (Real.cos (2 * Real.pi / m * j) / 2 -
            (1 / 2 : ℝ) * Real.cos (2 * (2 * Real.pi / m) * r + (-(2 * Real.pi / m * j)))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hprod := Real.two_mul_sin_mul_sin (2 * Real.pi / m * r)
      (2 * Real.pi / m * ((r : ℝ) - j))
    have hsub : 2 * Real.pi / m * r - 2 * Real.pi / m * ((r : ℝ) - j) =
        2 * Real.pi / m * j := by ring
    have hadd : 2 * Real.pi / m * r + 2 * Real.pi / m * ((r : ℝ) - j) =
        2 * (2 * Real.pi / m) * r + (-(2 * Real.pi / m * j)) := by ring
    rw [hsub, hadd] at hprod
    linarith
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_range_cos_two_mul_period_add_eq_zero hm _, mul_zero, sub_zero]
  ring

private lemma sin_mul_two_pi_div_periodic (m : ℕ) (hm : 0 < m) (θ₀ : ℝ) :
    ∀ k : ℕ, Real.sin (2 * Real.pi / m * ↑(k + m) + θ₀) =
      Real.sin (2 * Real.pi / m * k + θ₀) := by
  intro k
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : 2 * Real.pi / m * ↑(k + m) + θ₀ = (2 * Real.pi / m * k + θ₀) + 2 * Real.pi := by
    push_cast
    field_simp
    ring
  rw [harg, Real.sin_add_two_pi]

/-- Uniform partial-sum bound for $\sin^2(2\pi k / m) - 1/2$ over any interval
`Finset.Ico s (s + n)` ($m \ge 3$). -/
theorem abs_sum_Ico_sin_sq_sub_half_le {m : ℕ} (hm : 3 ≤ m) (s n : ℕ) :
    |∑ k ∈ Finset.Ico s (s + n), (Real.sin (2 * Real.pi / m * k) ^ 2 - 1 / 2)| ≤
      (m : ℝ) / 2 := by
  let g : ℕ → ℝ := fun k ↦ Real.sin (2 * Real.pi / m * k) ^ 2 - 1 / 2
  have hm_pos : 0 < m := by omega
  have hg_per : ∀ k, g (k + m) = g k := fun k ↦ by
    simp only [g]
    have hsin := sin_mul_two_pi_div_periodic m hm_pos 0 k
    simp only [add_zero] at hsin
    rw [hsin]
  have hg_zero : ∑ r ∈ Finset.range m, g r = 0 := by
    simp only [g, Finset.sum_sub_distrib, sum_range_sin_sq_period_eq hm, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hg_bound : ∀ k, |g k| ≤ (1 / 2 : ℝ) := fun k ↦ by
    simp only [g]
    have h0 : 0 ≤ Real.sin (2 * Real.pi / m * k) ^ 2 := sq_nonneg _
    have h1 : Real.sin (2 * Real.pi / m * k) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    rw [abs_le]
    constructor <;> linarith
  have hres := abs_sum_Ico_le_of_periodic hm_pos hg_per hg_zero hg_bound s n
  simpa [g, div_eq_mul_inv] using hres

/-- Uniform partial-sum bound for the shifted product
$\sin(2\pi k / m)\sin(2\pi (k - j) / m) - \frac{1}{2}\cos(2\pi j / m)$ over any interval
`Finset.Ico s (s + n)` ($m \ge 3$). -/
theorem abs_sum_Ico_sin_mul_sin_sub_le {m : ℕ} (hm : 3 ≤ m) (j s n : ℕ) :
    |∑ k ∈ Finset.Ico s (s + n),
        (Real.sin (2 * Real.pi / m * k) * Real.sin (2 * Real.pi / m * ((k : ℝ) - j)) -
          1 / 2 * Real.cos (2 * Real.pi / m * j))| ≤ (m : ℝ) / 2 := by
  let g : ℕ → ℝ := fun k ↦
    Real.sin (2 * Real.pi / m * k) * Real.sin (2 * Real.pi / m * ((k : ℝ) - j)) -
      1 / 2 * Real.cos (2 * Real.pi / m * j)
  have hm_pos : 0 < m := by omega
  have hg_per : ∀ k, g (k + m) = g k := fun k ↦ by
    simp only [g]
    have h1 := sin_mul_two_pi_div_periodic m hm_pos 0 k
    simp only [add_zero] at h1
    have h2 : Real.sin (2 * Real.pi / m * (↑(k + m) - ↑j)) =
        Real.sin (2 * Real.pi / m * ((k : ℝ) - j)) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have harg : 2 * Real.pi / m * (↑(k + m) - ↑j) =
          2 * Real.pi / m * ((k : ℝ) - j) + 2 * Real.pi := by
        push_cast
        field_simp
        ring
      rw [harg, Real.sin_add_two_pi]
    rw [h1, h2]
  have hg_zero : ∑ r ∈ Finset.range m, g r = 0 := by
    simp only [g, Finset.sum_sub_distrib, sum_range_sin_mul_sin_sub_period_eq hm j,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hg_bound : ∀ k, |g k| ≤ (1 / 2 : ℝ) := fun k ↦ by
    have hid : g k = -(1 / 2) * Real.cos (2 * Real.pi / m * k +
        2 * Real.pi / m * ((k : ℝ) - j)) := by
      simp only [g]
      have hprod := Real.two_mul_sin_mul_sin (2 * Real.pi / m * k)
        (2 * Real.pi / m * ((k : ℝ) - j))
      have hsub : 2 * Real.pi / m * k - 2 * Real.pi / m * ((k : ℝ) - j) =
          2 * Real.pi / m * j := by ring
      rw [hsub] at hprod
      linarith
    rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc
      (1 / 2 : ℝ) * |Real.cos _| ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 1 / 2 := mul_one _
  have hres := abs_sum_Ico_le_of_periodic hm_pos hg_per hg_zero hg_bound s n
  simpa [g, div_eq_mul_inv] using hres

/-- Uniform partial-sum bound for $\sin^3(2\pi k / m)$ over any interval
`Finset.Ico s (s + n)` ($m \ge 2$). -/
theorem abs_sum_Ico_sin_cube_le {m : ℕ} (hm : 2 ≤ m) (s n : ℕ) :
    |∑ k ∈ Finset.Ico s (s + n), Real.sin (2 * Real.pi / m * k) ^ 3| ≤ (m : ℝ) := by
  let g : ℕ → ℝ := fun k ↦ Real.sin (2 * Real.pi / m * k) ^ 3
  have hm_pos : 0 < m := by omega
  have hg_per : ∀ k, g (k + m) = g k := fun k ↦ by
    simp only [g]
    have hsin := sin_mul_two_pi_div_periodic m hm_pos 0 k
    simp only [add_zero] at hsin
    rw [hsin]
  have hg_zero : ∑ r ∈ Finset.range m, g r = 0 := sum_range_sin_cube_period_eq_zero hm
  have hg_bound : ∀ k, |g k| ≤ 1 := fun k ↦ by
    simp only [g, abs_pow]
    calc
      |Real.sin (2 * Real.pi / m * k)| ^ 3 ≤ 1 ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 3
      _ = 1 := one_pow 3
  have hres := abs_sum_Ico_le_of_periodic hm_pos hg_per hg_zero hg_bound s n
  simpa [g, mul_one] using hres

end PeriodicOrthogonality

/-! ### 2. Switched Outage Duration and Lyapunov Contraction -/

section SwitchedOutage

/-- Finset of outage indices $k \in [k_1, k_2)$ where the Boolean mode $\sigma(k)$ is `false`. -/
@[expose] def outageFinset (σ : ℕ → Bool) (k₁ k₂ : ℕ) : Finset ℕ :=
  (Finset.Ico k₁ k₂).filter (fun k ↦ !σ k)

/-- Definitional unfolding of `PaperLib.Dynamics.outageFinset`. -/
lemma outageFinset_def (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    outageFinset σ k₁ k₂ = (Finset.Ico k₁ k₂).filter (fun k ↦ !σ k) := rfl

/-- Membership characterization for `PaperLib.Dynamics.outageFinset`. -/
@[simp, grind =]
lemma outageFinset_apply {σ : ℕ → Bool} {k₁ k₂ k : ℕ} :
    k ∈ outageFinset σ k₁ k₂ ↔ k₁ ≤ k ∧ k < k₂ ∧ σ k = false := by
  simp [outageFinset_def, and_assoc]

/-- `PaperLib.Dynamics.outageFinset` on an empty diagonal interval $[k, k)$ is empty. -/
@[simp]
lemma outageFinset_self (σ : ℕ → Bool) (k : ℕ) : outageFinset σ k k = ∅ := by
  simp [outageFinset_def]

/-- `PaperLib.Dynamics.outageFinset` on $[k_1, k_2)$ with $k_2 \le k_1$ is empty. -/
lemma outageFinset_eq_empty_of_le (σ : ℕ → Bool) {k₁ k₂ : ℕ} (h : k₂ ≤ k₁) :
    outageFinset σ k₁ k₂ = ∅ := by
  rw [outageFinset_def, Finset.Ico_eq_empty_of_le h, Finset.filter_empty]

/-- Finset of active indices $k \in [k_1, k_2)$ where the Boolean mode $\sigma(k)$ is `true`. -/
@[expose] def activeFinset (σ : ℕ → Bool) (k₁ k₂ : ℕ) : Finset ℕ :=
  (Finset.Ico k₁ k₂).filter (fun k ↦ σ k)

/-- Definitional unfolding of `PaperLib.Dynamics.activeFinset`. -/
lemma activeFinset_def (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    activeFinset σ k₁ k₂ = (Finset.Ico k₁ k₂).filter (fun k ↦ σ k) := rfl

/-- Membership characterization for `PaperLib.Dynamics.activeFinset`. -/
@[simp, grind =]
lemma activeFinset_apply {σ : ℕ → Bool} {k₁ k₂ k : ℕ} :
    k ∈ activeFinset σ k₁ k₂ ↔ k₁ ≤ k ∧ k < k₂ ∧ σ k = true := by
  simp [activeFinset_def, and_assoc]

/-- `PaperLib.Dynamics.activeFinset` on an empty diagonal interval $[k, k)$ is empty. -/
@[simp]
lemma activeFinset_self (σ : ℕ → Bool) (k : ℕ) : activeFinset σ k k = ∅ := by
  simp [activeFinset_def]

/-- `PaperLib.Dynamics.activeFinset` on $[k_1, k_2)$ with $k_2 \le k_1$ is empty. -/
lemma activeFinset_eq_empty_of_le (σ : ℕ → Bool) {k₁ k₂ : ℕ} (h : k₂ ≤ k₁) :
    activeFinset σ k₁ k₂ = ∅ := by
  rw [activeFinset_def, Finset.Ico_eq_empty_of_le h, Finset.filter_empty]

/-- Number of outage steps of $\sigma$ in $[k_1, k_2)$. -/
@[expose] def outageCount (σ : ℕ → Bool) (k₁ k₂ : ℕ) : ℕ :=
  (outageFinset σ k₁ k₂).card

/-- Definitional unfolding of `PaperLib.Dynamics.outageCount`. -/
lemma outageCount_def (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    outageCount σ k₁ k₂ = (outageFinset σ k₁ k₂).card := rfl

/-- Evaluation of `PaperLib.Dynamics.outageCount`. -/
@[simp, grind =]
lemma outageCount_apply (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    outageCount σ k₁ k₂ = ((Finset.Ico k₁ k₂).filter (fun k ↦ !σ k)).card := rfl

/-- `PaperLib.Dynamics.outageCount` on $[k, k)$ is zero. -/
lemma outageCount_self (σ : ℕ → Bool) (k : ℕ) : outageCount σ k k = 0 := by
  simp

/-- `PaperLib.Dynamics.outageCount` vanishes whenever $k_2 \le k_1$. -/
lemma outageCount_eq_zero_of_le (σ : ℕ → Bool) {k₁ k₂ : ℕ} (h : k₂ ≤ k₁) :
    outageCount σ k₁ k₂ = 0 := by
  rw [outageCount_def, outageFinset_eq_empty_of_le σ h, Finset.card_empty]

/-- One-step recursion for `PaperLib.Dynamics.outageCount` when extending the right endpoint. -/
lemma outageCount_succ (σ : ℕ → Bool) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    outageCount σ k₁ (k₂ + 1) = outageCount σ k₁ k₂ + if σ k₂ then 0 else 1 := by
  have hIco : Finset.Ico k₁ (k₂ + 1) = insert k₂ (Finset.Ico k₁ k₂) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [outageCount_def, outageCount_def, outageFinset_def, outageFinset_def, hIco,
    Finset.filter_insert]
  cases hσ : σ k₂ <;> simp [Finset.mem_Ico]

/-- Additivity of `PaperLib.Dynamics.outageCount` across contiguous intervals $[k_1, k_2)$ and
$[k_2, k_3)$. -/
theorem outageCount_add (σ : ℕ → Bool) {k₁ k₂ k₃ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃) :
    outageCount σ k₁ k₃ = outageCount σ k₁ k₂ + outageCount σ k₂ k₃ := by
  rw [outageCount_def, outageCount_def, outageCount_def]
  rw [outageFinset_def, outageFinset_def, outageFinset_def]
  have hIco : Finset.Ico k₁ k₃ = Finset.Ico k₁ k₂ ∪ Finset.Ico k₂ k₃ :=
    (Finset.Ico_union_Ico_eq_Ico h₁ h₂).symm
  have hdisj : Disjoint (Finset.Ico k₁ k₂) (Finset.Ico k₂ k₃) :=
    Finset.Ico_disjoint_Ico_consecutive k₁ k₂ k₃
  rw [hIco, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)

/-- Trivial upper bound: the outage count on $[k_1, k_2)$ is at most $k_2 - k_1$. -/
theorem outageCount_le (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    outageCount σ k₁ k₂ ≤ k₂ - k₁ := by
  rw [outageCount_def, outageFinset_def]
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico k₁ k₂)

/-- Number of active steps of $\sigma$ in $[k_1, k_2)$. -/
@[expose] def activeCount (σ : ℕ → Bool) (k₁ k₂ : ℕ) : ℕ :=
  (activeFinset σ k₁ k₂).card

/-- Definitional unfolding of `PaperLib.Dynamics.activeCount`. -/
lemma activeCount_def (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    activeCount σ k₁ k₂ = (activeFinset σ k₁ k₂).card := rfl

/-- Evaluation of `PaperLib.Dynamics.activeCount`. -/
@[simp, grind =]
lemma activeCount_apply (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    activeCount σ k₁ k₂ = ((Finset.Ico k₁ k₂).filter (fun k ↦ σ k)).card := rfl

/-- `PaperLib.Dynamics.activeCount` on $[k, k)$ is zero. -/
lemma activeCount_self (σ : ℕ → Bool) (k : ℕ) : activeCount σ k k = 0 := by
  simp

/-- `PaperLib.Dynamics.activeCount` vanishes whenever $k_2 \le k_1$. -/
lemma activeCount_eq_zero_of_le (σ : ℕ → Bool) {k₁ k₂ : ℕ} (h : k₂ ≤ k₁) :
    activeCount σ k₁ k₂ = 0 := by
  rw [activeCount_def, activeFinset_eq_empty_of_le σ h, Finset.card_empty]

/-- One-step recursion for `PaperLib.Dynamics.activeCount` when extending the right endpoint. -/
lemma activeCount_succ (σ : ℕ → Bool) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    activeCount σ k₁ (k₂ + 1) = activeCount σ k₁ k₂ + if σ k₂ then 1 else 0 := by
  have hIco : Finset.Ico k₁ (k₂ + 1) = insert k₂ (Finset.Ico k₁ k₂) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [activeCount_def, activeCount_def, activeFinset_def, activeFinset_def, hIco,
    Finset.filter_insert]
  cases hσ : σ k₂ <;> simp [Finset.mem_Ico]

/-- Additivity of `PaperLib.Dynamics.activeCount` across contiguous intervals $[k_1, k_2)$ and
$[k_2, k_3)$. -/
theorem activeCount_add (σ : ℕ → Bool) {k₁ k₂ k₃ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ k₃) :
    activeCount σ k₁ k₃ = activeCount σ k₁ k₂ + activeCount σ k₂ k₃ := by
  rw [activeCount_def, activeCount_def, activeCount_def]
  rw [activeFinset_def, activeFinset_def, activeFinset_def]
  have hIco : Finset.Ico k₁ k₃ = Finset.Ico k₁ k₂ ∪ Finset.Ico k₂ k₃ :=
    (Finset.Ico_union_Ico_eq_Ico h₁ h₂).symm
  have hdisj : Disjoint (Finset.Ico k₁ k₂) (Finset.Ico k₂ k₃) :=
    Finset.Ico_disjoint_Ico_consecutive k₁ k₂ k₃
  rw [hIco, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)

/-- Trivial upper bound: the active count on $[k_1, k_2)$ is at most $k_2 - k_1$. -/
theorem activeCount_le (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    activeCount σ k₁ k₂ ≤ k₂ - k₁ := by
  rw [activeCount_def, activeFinset_def]
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico k₁ k₂)

/-- Partition identity: active and outage counts on $[k_1, k_2)$ sum to $k_2 - k_1$. -/
theorem activeCount_add_outageCount_eq (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    activeCount σ k₁ k₂ + outageCount σ k₁ k₂ = k₂ - k₁ := by
  rw [activeCount_def, outageCount_def, activeFinset_def, outageFinset_def]
  have hfilt : (Finset.Ico k₁ k₂).filter (fun k ↦ !σ k) =
      (Finset.Ico k₁ k₂).filter (fun k ↦ ¬ (σ k = true)) := by
    refine Finset.filter_congr fun k _ ↦ ?_
    simp
  rw [hfilt, Finset.card_filter_add_card_filter_not, Nat.card_Ico]

/-- On $[k_1, k_2)$, the active count equals the total length minus the outage count. -/
theorem activeCount_eq_sub_outageCount (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    activeCount σ k₁ k₂ = (k₂ - k₁) - outageCount σ k₁ k₂ := by
  have hsum := activeCount_add_outageCount_eq σ k₁ k₂
  omega

/-- Sum of the `{0, 1}`-valued real indicator of `σ k = true` equals
`PaperLib.Dynamics.activeCount`. -/
theorem sum_ite_one_zero_eq_activeCount (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    ∑ k ∈ Finset.Ico k₁ k₂, (if σ k then (1 : ℝ) else 0) = (activeCount σ k₁ k₂ : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    mul_zero, add_zero]
  rfl

/-- Sum of the `{0, 1}`-valued real indicator of `σ k = false` equals
`PaperLib.Dynamics.outageCount`. -/
theorem sum_ite_zero_one_eq_outageCount (σ : ℕ → Bool) (k₁ k₂ : ℕ) :
    ∑ k ∈ Finset.Ico k₁ k₂, (if σ k then (0 : ℝ) else 1) = (outageCount σ k₁ k₂ : ℝ) := by
  have heq :
      (∑ k ∈ Finset.Ico k₁ k₂, (if σ k then (0 : ℝ) else 1)) =
        ∑ k ∈ Finset.Ico k₁ k₂, (if !σ k then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases σ k <;> simp
  rw [heq, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_zero, add_zero]
  rfl

/-- Conversion from a `{0, 1}`-valued real sequence `f : ℕ → ℝ` to `PaperLib.Dynamics.activeCount`
of `fun k ↦ decide (f k = 1)`. -/
theorem sum_indicator_eq_activeCount {f : ℕ → ℝ} (hf : ∀ k, f k = 0 ∨ f k = 1) (k₁ k₂ : ℕ) :
    ∑ k ∈ Finset.Ico k₁ k₂, f k = (activeCount (fun k ↦ decide (f k = 1)) k₁ k₂ : ℝ) := by
  have heq :
      ∑ k ∈ Finset.Ico k₁ k₂, f k =
        ∑ k ∈ Finset.Ico k₁ k₂, (if decide (f k = 1) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hf k with hk | hk <;> simp [hk]
  rw [heq, sum_ite_one_zero_eq_activeCount]

/-- Conversion from the complement `1 - f` of a `{0, 1}`-valued real sequence `f : ℕ → ℝ` to
`PaperLib.Dynamics.outageCount` of `fun k ↦ decide (f k = 1)`. -/
theorem sum_one_sub_indicator_eq_outageCount {f : ℕ → ℝ} (hf : ∀ k, f k = 0 ∨ f k = 1)
    (k₁ k₂ : ℕ) :
    ∑ k ∈ Finset.Ico k₁ k₂, (1 - f k) =
      (outageCount (fun k ↦ decide (f k = 1)) k₁ k₂ : ℝ) := by
  have heq :
      ∑ k ∈ Finset.Ico k₁ k₂, (1 - f k) =
        ∑ k ∈ Finset.Ico k₁ k₂, (if decide (f k = 1) then (0 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hf k with hk | hk <;> simp [hk]
  rw [heq, sum_ite_zero_one_eq_outageCount]

/-- Predicate that the outage count of a switching signal $\sigma$ satisfies the uniform affine
ratio bound $\mathrm{outageCount}\,\sigma\,k_1\,k_2 \le \eta + \nu (k_2 - k_1)$ for all
$k_1 < k_2$, with $\eta \ge 0$ and $\nu \in [0, 1]$. -/
@[expose] def HasOutageRatioBound (σ : ℕ → Bool) (η ν : ℝ) : Prop :=
  0 ≤ η ∧ 0 ≤ ν ∧ ν ≤ 1 ∧
    ∀ k₁ k₂, k₁ < k₂ → (outageCount σ k₁ k₂ : ℝ) ≤ η + ν * ((k₂ : ℝ) - (k₁ : ℝ))

/-- Definitional unfolding of `PaperLib.Dynamics.HasOutageRatioBound`. -/
lemma hasOutageRatioBound_def (σ : ℕ → Bool) (η ν : ℝ) :
    HasOutageRatioBound σ η ν ↔
      0 ≤ η ∧ 0 ≤ ν ∧ ν ≤ 1 ∧
        ∀ k₁ k₂, k₁ < k₂ → (outageCount σ k₁ k₂ : ℝ) ≤ η + ν * ((k₂ : ℝ) - (k₁ : ℝ)) :=
  Iff.rfl

/-- Characterization of `PaperLib.Dynamics.HasOutageRatioBound`. -/
@[grind =]
lemma hasOutageRatioBound_iff {σ : ℕ → Bool} {η ν : ℝ} :
    HasOutageRatioBound σ η ν ↔
      0 ≤ η ∧ 0 ≤ ν ∧ ν ≤ 1 ∧
        ∀ k₁ k₂, k₁ < k₂ → (outageCount σ k₁ k₂ : ℝ) ≤ η + ν * ((k₂ : ℝ) - (k₁ : ℝ)) :=
  Iff.rfl

/-- Under `PaperLib.Dynamics.HasOutageRatioBound`, the outage count bound extends to all $k_1 \le
k_2$. -/
theorem HasOutageRatioBound.outageCount_le {σ : ℕ → Bool} {η ν : ℝ}
    (hσ : HasOutageRatioBound σ η ν) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (outageCount σ k₁ k₂ : ℝ) ≤ η + ν * ((k₂ : ℝ) - (k₁ : ℝ)) := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp [hσ.1]
  · exact hσ.2.2.2 k₁ k₂ hlt

/-- Under `PaperLib.Dynamics.HasOutageRatioBound`, the initial-segment outage count
`outageCount σ 0 k` is at most $\eta + \nu k$ for every $k \in \mathbb{N}$ (including $k = 0$). -/
theorem outageCount_zero_le {σ : ℕ → Bool} {η ν : ℝ} (hσ : HasOutageRatioBound σ η ν)
    (k : ℕ) :
    (outageCount σ 0 k : ℝ) ≤ η + ν * (k : ℝ) := by
  simpa using hσ.outageCount_le (Nat.zero_le k)

/-- Under `PaperLib.Dynamics.HasOutageRatioBound`, the active count on $[k_1, k_2)$ ($k_1 \le k_2$)
satisfies $(1 - \nu)(k_2 - k_1) - \eta \le \mathrm{activeCount}\,\sigma\,k_1\,k_2$. -/
theorem HasOutageRatioBound.activeCount_ge {σ : ℕ → Bool} {η ν : ℝ}
    (hσ : HasOutageRatioBound σ η ν) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (1 - ν) * ((k₂ : ℝ) - (k₁ : ℝ)) - η ≤ (activeCount σ k₁ k₂ : ℝ) := by
  have hsum : (activeCount σ k₁ k₂ : ℝ) + (outageCount σ k₁ k₂ : ℝ) =
      (k₂ : ℝ) - (k₁ : ℝ) := by
    have hnat := activeCount_add_outageCount_eq σ k₁ k₂
    have hcast : ((activeCount σ k₁ k₂ + outageCount σ k₁ k₂ : ℕ) : ℝ) =
        ((k₂ - k₁ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub hk] at hcast
    exact hcast
  linarith [hσ.outageCount_le hk]

/-- General two-mode switched Lyapunov bound starting at $k_0 \le k$: if $0 \le \beta$,
$0 \le \gamma$, and $V(j + 1) \le (\text{if }\sigma(j)\text{ then }\beta\text{ else }\gamma) V(j)$
for all $j \ge k_0$, then
$V(k) \le \beta^{\mathrm{activeCount}\,\sigma\,k_0\,k}
\gamma^{\mathrm{outageCount}\,\sigma\,k_0\,k} V(k_0)$. -/
theorem le_pow_mul_pow_of_switched_lyapunov {V : ℕ → ℝ} {σ : ℕ → Bool} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hstep : ∀ j, V (j + 1) ≤ (if σ j then β else γ) * V j)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    V k ≤ β ^ activeCount σ k₀ k * γ ^ outageCount σ k₀ k * V k₀ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hfac_nonneg : 0 ≤ (if σ j then β else γ) := by
      cases σ j <;> simp [hβ, hγ]
    calc
      V (j + 1) ≤ (if σ j then β else γ) * V j := hstep j
      _ ≤ (if σ j then β else γ) * (β ^ activeCount σ k₀ j * γ ^ outageCount σ k₀ j * V k₀) :=
          mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ = β ^ activeCount σ k₀ (j + 1) * γ ^ outageCount σ k₀ (j + 1) * V k₀ := by
          rw [activeCount_succ σ hj, outageCount_succ σ hj]
          cases σ j
          · simp [pow_succ']
            ring
          · simp [pow_succ']
            ring

/-- Switched Lyapunov power bound from $k_0 \le k$ when outage steps are nonexpansive
($\gamma = 1$). -/
theorem le_pow_of_switched_lyapunov_from {V : ℕ → ℝ} {σ : ℕ → Bool} {β : ℝ} (hβ : 0 ≤ β)
    (hstep : ∀ j, V (j + 1) ≤ (if σ j then β else 1) * V j) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    V k ≤ β ^ ((k - k₀) - outageCount σ k₀ k) * V k₀ := by
  have h := le_pow_mul_pow_of_switched_lyapunov hβ zero_le_one hstep hk
  rw [activeCount_eq_sub_outageCount] at h
  simpa only [one_pow, mul_one] using h

/-- Switched Lyapunov power bound from $k_0 = 0$: if $0 \le \beta$ and
$V(j + 1) \le (\text{if }\sigma(j)\text{ then }\beta\text{ else }1) V(j)$, then
$V(k) \le \beta^{k - \mathrm{outageCount}\,\sigma\,0\,k} V(0)$. -/
theorem le_pow_of_switched_lyapunov {V : ℕ → ℝ} {σ : ℕ → Bool} {β : ℝ} (hβ : 0 ≤ β)
    (hstep : ∀ j, V (j + 1) ≤ (if σ j then β else 1) * V j) (k : ℕ) :
    V k ≤ β ^ (k - outageCount σ 0 k) * V 0 := by
  simpa using le_pow_of_switched_lyapunov_from hβ hstep (Nat.zero_le k)

/-- Switched exponential contraction bound under `PaperLib.Dynamics.HasOutageRatioBound`: if
$0 < \beta \le 1$, $0 \le V(0)$, and
$V(j + 1) \le (\text{if }\sigma(j)\text{ then }\beta\text{ else }1) V(j)$,
and $\sigma$ has outage ratio bound $(\eta, \nu)$, then
$V(k) \le \beta^{-\eta} \exp((\ln \beta)(1 - \nu) k) V(0)$. -/
theorem le_exp_of_switched_lyapunov {V : ℕ → ℝ} {σ : ℕ → Bool} {β η ν : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hV₀ : 0 ≤ V 0)
    (hstep : ∀ j, V (j + 1) ≤ (if σ j then β else 1) * V j)
    (hσ : HasOutageRatioBound σ η ν) (k : ℕ) :
    V k ≤ β ^ (-η) * Real.exp (Real.log β * (1 - ν) * k) * V 0 := by
  have hpow := le_pow_of_switched_lyapunov hβ₀.le hstep k
  have hact_ge : (1 - ν) * (k : ℝ) - η ≤ ((k - outageCount σ 0 k : ℕ) : ℝ) := by
    have hact := hσ.activeCount_ge (Nat.zero_le k)
    rw [activeCount_eq_sub_outageCount] at hact
    simpa using hact
  have hlog_nonpos : Real.log β ≤ 0 := Real.log_nonpos hβ₀.le hβ₁
  have hexp_le :
      Real.log β * ((k - outageCount σ 0 k : ℕ) : ℝ) ≤
        Real.log β * (-η) + Real.log β * (1 - ν) * (k : ℝ) := by
    have hmul : Real.log β * ((k - outageCount σ 0 k : ℕ) : ℝ) ≤
        Real.log β * ((1 - ν) * (k : ℝ) - η) :=
      mul_le_mul_of_nonpos_left hact_ge hlog_nonpos
    linarith
  have hpow_le : β ^ (k - outageCount σ 0 k) ≤
      β ^ (-η) * Real.exp (Real.log β * (1 - ν) * k) := by
    calc
      β ^ (k - outageCount σ 0 k)
        = Real.exp (Real.log β * ((k - outageCount σ 0 k : ℕ) : ℝ)) := by
          rw [← Real.exp_log (pow_pos hβ₀ _), Real.log_pow]
          ring_nf
      _ ≤ Real.exp (Real.log β * (-η) + Real.log β * (1 - ν) * (k : ℝ)) :=
          Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (Real.log β * (-η)) * Real.exp (Real.log β * (1 - ν) * (k : ℝ)) :=
          Real.exp_add _ _
      _ = β ^ (-η) * Real.exp (Real.log β * (1 - ν) * k) := by
          rw [Real.rpow_def_of_pos hβ₀]
  exact hpow.trans (mul_le_mul_of_nonneg_right hpow_le hV₀)

/-- Asymptotic convergence $V(k) \to 0$ when $0 < \beta < 1$, $V \ge 0$, and the outage ratio
bound satisfies $\nu < 1$. -/
theorem tendsto_zero_of_switched_lyapunov {V : ℕ → ℝ} {σ : ℕ → Bool} {β η ν : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hV : ∀ k, 0 ≤ V k)
    (hstep : ∀ j, V (j + 1) ≤ (if σ j then β else 1) * V j)
    (hσ : HasOutageRatioBound σ η ν) (hν : ν < 1) :
    Filter.Tendsto V Filter.atTop (nhds 0) := by
  have hrate : Real.log β * (1 - ν) < 0 :=
    mul_neg_of_neg_of_pos (Real.log_neg hβ₀ hβ₁) (sub_pos.mpr hν)
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ β ^ (-η) * Real.exp (Real.log β * (1 - ν) * k) * V 0)
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (Real.log β * (1 - ν) * k))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun k : ℕ ↦ (Real.log β * (1 - ν)) * (k : ℝ))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg hrate tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp hlin
    simpa using (hexp.const_mul (β ^ (-η))).mul_const (V 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hV
    (fun k ↦ le_exp_of_switched_lyapunov hβ₀ hβ₁.le (hV 0) hstep hσ k)

end SwitchedOutage

/-! ### 3. Discrete Gronwall and Affine Contractive Perturbation Bounds -/

section DiscreteGronwallBounds

/-- Classical exponential discrete Grönwall bound over `Finset.range n`: if $e(0) \ge 0$,
$c(k) \ge 0$, $d(k) \ge 0$, and $e(k + 1) \le (1 + c(k)) e(k) + d(k)$ for all $k$, then
$e(n) \le \exp(\sum_{k=0}^{n-1} c(k)) (e(0) + \sum_{k=0}^{n-1} d(k))$. -/
theorem le_of_discrete_gronwall {e c d : ℕ → ℝ} (he₀ : 0 ≤ e 0) (hc : ∀ k, 0 ≤ c k)
    (hd : ∀ k, 0 ≤ d k) (hstep : ∀ k, e (k + 1) ≤ (1 + c k) * e k + d k) (n : ℕ) :
    e n ≤ Real.exp (∑ k ∈ Finset.range n, c k) * (e 0 + ∑ k ∈ Finset.range n, d k) := by
  have hgron := discrete_gronwall he₀ (fun k _ ↦ hstep k) (fun k _ ↦ hc k) (fun k _ ↦ hd k)
    (Nat.zero_le n)
  rw [Nat.Ico_zero_eq_range, mul_comm] at hgron
  exact hgron

/-- Interval form of the discrete Grönwall bound starting from $k_0 \le n$ over
`Finset.Ico k₀ n`. -/
theorem le_of_discrete_gronwall_Ico {e c d : ℕ → ℝ} {k₀ n : ℕ} (hk : k₀ ≤ n)
    (he₀ : 0 ≤ e k₀) (hc : ∀ k ≥ k₀, 0 ≤ c k) (hd : ∀ k ≥ k₀, 0 ≤ d k)
    (hstep : ∀ k ≥ k₀, e (k + 1) ≤ (1 + c k) * e k + d k) :
    e n ≤ Real.exp (∑ k ∈ Finset.Ico k₀ n, c k) * (e k₀ + ∑ k ∈ Finset.Ico k₀ n, d k) := by
  have hgron := discrete_gronwall he₀ hstep hc hd hk
  rw [mul_comm] at hgron
  exact hgron

/-- Shifted-horizon form of the discrete Grönwall bound at $k_0 + n$. -/
theorem le_of_discrete_gronwall_shift {e c d : ℕ → ℝ} (k₀ n : ℕ) (he₀ : 0 ≤ e k₀)
    (hc : ∀ j, 0 ≤ c (k₀ + j)) (hd : ∀ j, 0 ≤ d (k₀ + j))
    (hstep : ∀ j, e (k₀ + j + 1) ≤ (1 + c (k₀ + j)) * e (k₀ + j) + d (k₀ + j)) :
    e (k₀ + n) ≤ Real.exp (∑ j ∈ Finset.range n, c (k₀ + j)) *
      (e k₀ + ∑ j ∈ Finset.range n, d (k₀ + j)) := by
  have hstep' : ∀ j, e (k₀ + (j + 1)) ≤ (1 + c (k₀ + j)) * e (k₀ + j) + d (k₀ + j) := by
    intro j
    simpa [Nat.add_assoc] using hstep j
  simpa using le_of_discrete_gronwall (e := fun j ↦ e (k₀ + j))
    (c := fun j ↦ c (k₀ + j)) (d := fun j ↦ d (k₀ + j)) he₀ hc hd hstep' n

/-- Product of the two-mode switching factor `if σ i then q else 1` over `Finset.Ico k₁ k₂`
equals $q^{\mathrm{activeCount}\,\sigma\,k_1\,k_2}$. -/
theorem prod_ite_eq_pow_activeCount (σ : ℕ → Bool) (q : ℝ) (k₁ k₂ : ℕ) :
    ∏ i ∈ Finset.Ico k₁ k₂, (if σ i then q else 1) = q ^ activeCount σ k₁ k₂ := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  rfl

/-- Exact switched contractive perturbation bound: if $0 \le q$ and
$e(k + 1) \le (\text{if }\sigma(k)\text{ then }q\text{ else }1) e(k) + d(k)$, then
$e(n) \le q^{\mathrm{activeCount}\,\sigma\,0\,n} e(0) +
\sum_{k=0}^{n-1} q^{\mathrm{activeCount}\,\sigma\,(k+1)\,n} d(k)$. -/
theorem le_of_contractive_perturbation {e d : ℕ → ℝ} {σ : ℕ → Bool} {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ k, e (k + 1) ≤ (if σ k then q else 1) * e k + d k) (n : ℕ) :
    e n ≤ q ^ activeCount σ 0 n * e 0 +
      ∑ k ∈ Finset.range n, q ^ activeCount σ (k + 1) n * d k := by
  have hc : ∀ k ≥ 0, 0 ≤ (if σ k then q else (1 : ℝ)) := fun k _ ↦ by
    cases σ k <;> simp [hq]
  have hgron := discrete_gronwall_prod_general (n₀ := 0) (fun k _ ↦ hstep k) hc (Nat.zero_le n)
  rw [prod_ite_eq_pow_activeCount, Nat.Ico_zero_eq_range] at hgron
  have hsum :
      ∑ k ∈ Finset.range n, d k * ∏ i ∈ Finset.Ico (k + 1) n, (if σ i then q else 1) =
        ∑ k ∈ Finset.range n, q ^ activeCount σ (k + 1) n * d k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prod_ite_eq_pow_activeCount, mul_comm]
  rw [hsum, mul_comm (e 0)] at hgron
  exact hgron

/-- Simplified switched contractive perturbation bound when $0 \le q \le 1$ and $d \ge 0$,
bounding the forced sum by $\sum_{k=0}^{n-1} d(k)$. -/
theorem le_of_contractive_perturbation_le_sum {e d : ℕ → ℝ} {σ : ℕ → Bool} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, e (k + 1) ≤ (if σ k then q else 1) * e k + d k) (n : ℕ) :
    e n ≤ q ^ activeCount σ 0 n * e 0 + ∑ k ∈ Finset.range n, d k := by
  refine (le_of_contractive_perturbation hq₀ hstep n).trans ?_
  gcongr with k _
  calc
    q ^ activeCount σ (k + 1) n * d k ≤ 1 * d k :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀ hq₁) (hd k)
    _ = d k := one_mul _

private lemma pow_activeCount_le_exp {σ : ℕ → Bool} {q η ν : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hσ : HasOutageRatioBound σ η ν) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    q ^ activeCount σ k₁ k₂ ≤
      q ^ (-η) * Real.exp (Real.log q * (1 - ν) * ((k₂ : ℝ) - (k₁ : ℝ))) := by
  have hact_ge := hσ.activeCount_ge hk
  have hlog_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq₀.le hq₁
  have hexp_le :
      Real.log q * (activeCount σ k₁ k₂ : ℝ) ≤
        Real.log q * (-η) + Real.log q * (1 - ν) * ((k₂ : ℝ) - (k₁ : ℝ)) := by
    have hmul := mul_le_mul_of_nonpos_left hact_ge hlog_nonpos
    linarith
  calc
    q ^ activeCount σ k₁ k₂
      = Real.exp (Real.log q * (activeCount σ k₁ k₂ : ℝ)) := by
        rw [← Real.exp_log (pow_pos hq₀ _), Real.log_pow, mul_comm]
    _ ≤ Real.exp (Real.log q * (-η) + Real.log q * (1 - ν) * ((k₂ : ℝ) - (k₁ : ℝ))) :=
        Real.exp_le_exp.mpr hexp_le
    _ = q ^ (-η) * Real.exp (Real.log q * (1 - ν) * ((k₂ : ℝ) - (k₁ : ℝ))) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hq₀]

/-- Exponential discrete-convolution bound for contractive affine perturbations under an outage
ratio bound: if $0 < q \le 1$, $e(0) \ge 0$, $d(k) \ge 0$, and $\sigma$ satisfies
`HasOutageRatioBound σ η ν`, then
$e(n) \le q^{-\eta} (\exp((\ln q)(1 - \nu)n) e(0) +
\sum_{k=0}^{n-1} \exp((\ln q)(1 - \nu)(n - k - 1)) d(k))$. -/
theorem le_of_contractive_perturbation_exp {e d : ℕ → ℝ} {σ : ℕ → Bool} {q η ν : ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (he₀ : 0 ≤ e 0) (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, e (k + 1) ≤ (if σ k then q else 1) * e k + d k)
    (hσ : HasOutageRatioBound σ η ν) (n : ℕ) :
    e n ≤ q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0 +
      ∑ k ∈ Finset.range n, Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k) := by
  have hbase := le_of_contractive_perturbation hq₀.le hstep n
  have h0 : q ^ activeCount σ 0 n * e 0 ≤
      q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0) := by
    have hpow := pow_activeCount_le_exp hq₀ hq₁ hσ (Nat.zero_le n)
    simp only [Nat.cast_zero, sub_zero] at hpow
    calc
      q ^ activeCount σ 0 n * e 0
        ≤ (q ^ (-η) * Real.exp (Real.log q * (1 - ν) * n)) * e 0 :=
          mul_le_mul_of_nonneg_right hpow he₀
      _ = q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0) := mul_assoc _ _ _
  have hsum :
      ∑ k ∈ Finset.range n, q ^ activeCount σ (k + 1) n * d k ≤
        q ^ (-η) * ∑ k ∈ Finset.range n,
          Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k + 1 ≤ n := Finset.mem_range.mp hk
    have hpow := pow_activeCount_le_exp hq₀ hq₁ hσ hk_le
    push_cast at hpow
    calc
      q ^ activeCount σ (k + 1) n * d k
        ≤ (q ^ (-η) * Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ)))) * d k :=
          mul_le_mul_of_nonneg_right hpow (hd k)
      _ = q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k) :=
          mul_assoc _ _ _
  calc
    e n ≤ q ^ activeCount σ 0 n * e 0 + ∑ k ∈ Finset.range n, q ^ activeCount σ (k + 1) n * d k :=
        hbase
    _ ≤ q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0) +
          q ^ (-η) * ∑ k ∈ Finset.range n,
            Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k :=
        add_le_add h0 hsum
    _ = q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0 +
          ∑ k ∈ Finset.range n,
            Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k) := by ring

/-- Uniform input-to-state stability (ISS) bound for contractive affine perturbations with bounded
forcing $0 \le d(k) \le D$ when $0 < q < 1$ and $\nu < 1$. -/
theorem le_of_contractive_perturbation_const_forcing {e d : ℕ → ℝ} {σ : ℕ → Bool}
    {q η ν D : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (he₀ : 0 ≤ e 0) (hD : 0 ≤ D)
    (hd : ∀ k, 0 ≤ d k) (hd_le : ∀ k, d k ≤ D)
    (hstep : ∀ k, e (k + 1) ≤ (if σ k then q else 1) * e k + d k)
    (hσ : HasOutageRatioBound σ η ν) (hν : ν < 1) (n : ℕ) :
    e n ≤ q ^ (-η) * (Real.exp (Real.log q * (1 - ν) * n) * e 0 +
      D / (1 - Real.exp (Real.log q * (1 - ν)))) := by
  let a : ℝ := Real.exp (Real.log q * (1 - ν))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := by
    rw [show a = Real.exp (Real.log q * (1 - ν)) from rfl, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (Real.log_neg hq₀ hq₁) (sub_pos.mpr hν)
  have hsum_le :
      ∑ k ∈ Finset.range n, Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k ≤
        D / (1 - a) := by
    have hterm :
        ∑ k ∈ Finset.range n, Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k ≤
          ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * D := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hcast : ((n : ℝ) - (k + 1 : ℝ)) = ((n - 1 - k : ℕ) : ℝ) := by
        have hle : k + 1 ≤ n := hk_lt
        have hsub : (n - 1 - k : ℕ) = n - (k + 1) := by omega
        rw [hsub, Nat.cast_sub hle]
        push_cast
        ring
      have hexp_pow : Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) =
          a ^ (n - 1 - k) := by
        rw [hcast, mul_comm (Real.log q * (1 - ν)), Real.exp_nat_mul]
      rw [hexp_pow]
      exact mul_le_mul_of_nonneg_left (hd_le k) (pow_nonneg ha_pos.le _)
    have hgeom : ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * D = (∑ j ∈ Finset.range n, a ^ j) * D := by
      rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j ↦ a ^ j) n]
    have hsum_geom : ∑ j ∈ Finset.range n, a ^ j ≤ 1 / (1 - a) := by
      rw [geom_sum_eq ha_lt.ne]
      have hden : 0 < 1 - a := sub_pos.mpr ha_lt
      have hnum : a ^ n - 1 ≥ -1 := by linarith [pow_nonneg ha_pos.le n]
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ha_pos.le n]) hden.le
    calc
      ∑ k ∈ Finset.range n, Real.exp (Real.log q * (1 - ν) * ((n : ℝ) - (k + 1 : ℝ))) * d k
        ≤ ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * D := hterm
      _ = (∑ j ∈ Finset.range n, a ^ j) * D := hgeom
      _ ≤ (1 / (1 - a)) * D := mul_le_mul_of_nonneg_right hsum_geom hD
      _ = D / (1 - a) := by ring
  have hexp_bound := le_of_contractive_perturbation_exp hq₀ hq₁.le he₀ hd hstep hσ n
  have hrpow_nn : 0 ≤ q ^ (-η) := Real.rpow_nonneg hq₀.le _
  exact hexp_bound.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsum_le _) hrpow_nn)

end DiscreteGronwallBounds

/-! ### 4. Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Alternating switching signal active at even steps and in outage at odd steps. -/
@[expose] def altSwitch (k : ℕ) : Bool := decide (k % 2 = 0)

/-- Definitional unfolding of `PaperLib.Dynamics.altSwitch`. -/
lemma altSwitch_def (k : ℕ) : altSwitch k = decide (k % 2 = 0) := rfl

/-- Evaluation of `PaperLib.Dynamics.altSwitch`. -/
@[simp, grind =]
lemma altSwitch_apply (k : ℕ) : altSwitch k = decide (k % 2 = 0) := rfl

/-- Every length-$2$ interval $[m, m + 2)$ contains exactly one outage step of
`PaperLib.Dynamics.altSwitch`. -/
theorem outageCount_altSwitch_two (m : ℕ) : outageCount altSwitch m (m + 2) = 1 := by
  have hIco : Finset.Ico m (m + 2) = insert m {m + 1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [outageCount_def, outageFinset_def, hIco, Finset.filter_insert, Finset.filter_singleton]
  have hm_or : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm_or with hm0 | hm1
  · have hm1' : (m + 1) % 2 = 1 := by omega
    simp [hm0, hm1']
  · have hm0' : (m + 1) % 2 = 0 := by omega
    simp [hm1, hm0']

/-- Sharp integer outage bound for `PaperLib.Dynamics.altSwitch`:
$2 \cdot \mathrm{outageCount}\,\mathrm{altSwitch}\,k_1\,k_2 \le (k_2 - k_1) + 1$. -/
theorem two_mul_outageCount_altSwitch_le (k₁ k₂ : ℕ) :
    2 * outageCount altSwitch k₁ k₂ ≤ (k₂ - k₁) + 1 := by
  by_cases hle : k₁ ≤ k₂
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | d
      · simp
      · have h1 := outageCount_le altSwitch k₁ (k₁ + 1)
        rw [zero_add]
        omega
      · have hsplit := outageCount_add altSwitch (k₁ := k₁) (k₂ := k₁ + d) (k₃ := k₁ + d + 2)
          (by omega) (by omega)
        have htwo := outageCount_altSwitch_two (k₁ + d)
        have hrec := ih d (by omega)
        rw [show k₁ + (d + 2) = k₁ + d + 2 by omega, hsplit, htwo]
        omega
  · have hk : k₂ ≤ k₁ := Nat.le_of_not_ge hle
    rw [outageCount_eq_zero_of_le altSwitch hk]
    omega

/-- `PaperLib.Dynamics.altSwitch` satisfies `PaperLib.Dynamics.HasOutageRatioBound` with
$\eta = 1/2$ and $\nu = 1/2$. -/
theorem hasOutageRatioBound_altSwitch : HasOutageRatioBound altSwitch (1 / 2) (1 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun k₁ k₂ hk ↦ ?_⟩
  have hnat : (2 * outageCount altSwitch k₁ k₂ : ℝ) ≤ ((k₂ - k₁ + 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_outageCount_altSwitch_le k₁ k₂
  rw [Nat.cast_add, Nat.cast_sub hk.le, Nat.cast_one] at hnat
  linarith

/-- Concrete alternating switched Lyapunov trajectory $V(k) = (1/2)^{\lfloor (k + 1) / 2 \rfloor}$
decaying at active even steps and constant across outage odd steps. -/
@[expose] noncomputable def altLyapunov (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((k + 1) / 2)

/-- Definitional unfolding of `PaperLib.Dynamics.altLyapunov`. -/
lemma altLyapunov_def (k : ℕ) : altLyapunov k = (1 / 2 : ℝ) ^ ((k + 1) / 2) := rfl

/-- Evaluation of `PaperLib.Dynamics.altLyapunov`. -/
@[simp, grind =]
lemma altLyapunov_apply (k : ℕ) : altLyapunov k = (1 / 2 : ℝ) ^ ((k + 1) / 2) := rfl

/-- Step law for `PaperLib.Dynamics.altLyapunov` under `PaperLib.Dynamics.altSwitch` with
contraction factor $\beta = 1 / 2$. -/
theorem altLyapunov_step (k : ℕ) :
    altLyapunov (k + 1) = (if altSwitch k then (1 / 2 : ℝ) else 1) * altLyapunov k := by
  simp only [altLyapunov_def, altSwitch_def]
  have hk_or : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk_or with hk0 | hk1
  · have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
    simp [hk0, hdiv, pow_succ']
  · have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
    simp [hk1, hdiv]

/-- Explicit exponential upper bound for `PaperLib.Dynamics.altLyapunov` obtained from
`PaperLib.Dynamics.le_exp_of_switched_lyapunov`. -/
theorem altLyapunov_le_exp (k : ℕ) :
    altLyapunov k ≤
      (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log (1 / 2) * (1 - 1 / 2) * k) := by
  have h0 : altLyapunov 0 = 1 := by simp
  have h := le_exp_of_switched_lyapunov (V := altLyapunov) (σ := altSwitch)
    (β := 1 / 2) (η := 1 / 2) (ν := 1 / 2) (by norm_num) (by norm_num)
    (by rw [h0]; norm_num) (fun j ↦ (altLyapunov_step j).le) hasOutageRatioBound_altSwitch k
  simpa [h0] using h

/-- Concrete contraction to $0$ of `PaperLib.Dynamics.altLyapunov` via
`PaperLib.Dynamics.tendsto_zero_of_switched_lyapunov`. -/
theorem tendsto_altLyapunov_zero : Filter.Tendsto altLyapunov Filter.atTop (nhds 0) :=
  tendsto_zero_of_switched_lyapunov (V := altLyapunov) (σ := altSwitch)
    (β := 1 / 2) (η := 1 / 2) (ν := 1 / 2) (by norm_num) (by norm_num)
    (fun k ↦ pow_nonneg (by norm_num) _) (fun j ↦ (altLyapunov_step j).le)
    hasOutageRatioBound_altSwitch (by norm_num)

/-- The constant-outage signal `fun _ ↦ false` has outage count equal to $k_2 - k_1$. -/
theorem outageCount_const_false (k₁ k₂ : ℕ) :
    outageCount (fun _ ↦ false) k₁ k₂ = k₂ - k₁ := by
  simp

/-- The constant-outage signal satisfies `PaperLib.Dynamics.HasOutageRatioBound` at the threshold
$\nu = 1$. -/
theorem hasOutageRatioBound_const_false :
    HasOutageRatioBound (fun _ ↦ false) 0 1 := by
  refine ⟨le_rfl, zero_le_one, le_rfl, fun k₁ k₂ hk ↦ ?_⟩
  rw [outageCount_const_false, Nat.cast_sub hk.le, zero_add, one_mul]

/-- Sharpness of $\nu < 1$: the constant-outage signal fails `PaperLib.Dynamics.HasOutageRatioBound`
for every $\eta \in \mathbb{R}$ and every $\nu < 1$. -/
theorem not_hasOutageRatioBound_const_false_of_lt_one {η ν : ℝ} (hν : ν < 1) :
    ¬ HasOutageRatioBound (fun _ ↦ false) η ν := by
  intro hσ
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν
  obtain ⟨k, hk⟩ := exists_nat_gt (η / (1 - ν))
  have hk_pos : 0 < k := by
    by_contra hk0
    have hle : (k : ℝ) ≤ 0 := by
      have hk_eq : k = 0 := by omega
      simp [hk_eq]
    have hnn : 0 ≤ η / (1 - ν) := div_nonneg hσ.1 h1ν.le
    linarith
  have hbound := hσ.2.2.2 0 k hk_pos
  rw [outageCount_const_false, Nat.sub_zero, Nat.cast_zero, sub_zero] at hbound
  have hmul : η < (1 - ν) * (k : ℝ) := (div_lt_iff₀' h1ν).mp hk
  linarith

/-- Sharpness of $\nu < 1$ for Lyapunov contraction: when $\sigma \equiv \text{false}$ ($\nu = 1$),
the constant trajectory $V \equiv 1$ satisfies the switched Lyapunov inequality for every
$\beta \in \mathbb{R}$ (in particular $0 < \beta < 1$) yet does not converge to $0$. -/
theorem not_tendsto_const_one_switched (β : ℝ) :
    let V : ℕ → ℝ := fun _ ↦ 1
    let σ : ℕ → Bool := fun _ ↦ false
    HasOutageRatioBound σ 0 1 ∧ (∀ k, 0 ≤ V k) ∧
      (∀ k, V (k + 1) ≤ (if σ k then β else 1) * V k) ∧
      ¬ Filter.Tendsto V Filter.atTop (nhds 0) := by
  refine ⟨hasOutageRatioBound_const_false, fun _ ↦ zero_le_one, fun _ ↦ by simp, ?_⟩
  intro htend
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at heq

/-- Period-$4$ witness: full-period sum of $\sin(2\pi r / 4)$ vanishes. -/
theorem sum_range_sin_four_eq_zero :
    ∑ r ∈ Finset.range 4, Real.sin (2 * Real.pi / (4 : ℕ) * r) = 0 :=
  sum_range_sin_period_eq_zero (by decide)

/-- Period-$4$ witness: full-period sum of $\cos(2\pi r / 4)$ vanishes. -/
theorem sum_range_cos_four_eq_zero :
    ∑ r ∈ Finset.range 4, Real.cos (2 * Real.pi / (4 : ℕ) * r) = 0 :=
  sum_range_cos_period_eq_zero (by decide)

/-- Period-$4$ witness: full-period sum of $\sin^2(2\pi r / 4)$ equals $2$. -/
theorem sum_range_sin_sq_four_eq :
    ∑ r ∈ Finset.range 4, Real.sin (2 * Real.pi / (4 : ℕ) * r) ^ 2 = 2 := by
  simpa using (sum_range_sin_sq_period_eq (m := 4) (by decide)).trans (by norm_num)

/-- Period-$4$ witness: full-period sum of $\sin^3(2\pi r / 4)$ vanishes. -/
theorem sum_range_sin_cube_four_eq_zero :
    ∑ r ∈ Finset.range 4, Real.sin (2 * Real.pi / (4 : ℕ) * r) ^ 3 = 0 :=
  sum_range_sin_cube_period_eq_zero (by decide)

/-- Period-$4$ partial-sum witness: the length-$1$ interval `Finset.Ico 1 (1 + 1)` has nonzero
sine sum equal to $1$. -/
theorem sum_Ico_sin_four_one_eq_one :
    ∑ k ∈ Finset.Ico (1 : ℕ) (1 + 1), Real.sin (2 * Real.pi / (4 : ℕ) * k) = 1 := by
  have hIco : Finset.Ico (1 : ℕ) (1 + 1) = {1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton]
  have harg : 2 * Real.pi / ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.sin_pi_div_two]

/-- Period-$4$ partial-sum witness: on `Finset.Ico 1 (1 + 1)`, the deviation of $\sin^2$ from
$1/2$ attains $1/2 \ne 0$. -/
theorem abs_sum_Ico_sin_sq_sub_half_four_one_eq :
    |∑ k ∈ Finset.Ico (1 : ℕ) (1 + 1), (Real.sin (2 * Real.pi / (4 : ℕ) * k) ^ 2 - 1 / 2)| =
      (1 / 2 : ℝ) := by
  have hIco : Finset.Ico (1 : ℕ) (1 + 1) = {1} := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton]
  have harg : 2 * Real.pi / ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- Sharpness witness for `PaperLib.Dynamics.abs_sum_range_sin_le`: at $a = \pi / 2$, $b = \pi / 4$,
and $n = 2$, the Dirichlet bound $1 / |\sin(\pi / 4)| = \sqrt{2}$ is attained with equality. -/
theorem abs_sum_range_sin_sharp_pi_div_two :
    |∑ i ∈ Finset.range 2, Real.sin (Real.pi / 2 * i + Real.pi / 4)| =
      1 / |Real.sin (Real.pi / 2 / 2)| := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Real.pi / 2 * ((0 : ℕ) : ℝ) + Real.pi / 4 = Real.pi / 4 := by simp
  have h1 : Real.pi / 2 * ((1 : ℕ) : ℝ) + Real.pi / 4 = 3 * (Real.pi / 4) := by
    push_cast
    ring
  have hsin3 : Real.sin (3 * (Real.pi / 4)) = Real.sin (Real.pi / 4) := by
    rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
  rw [h0, h1, hsin3, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Witnesses

end PaperLib.Dynamics
