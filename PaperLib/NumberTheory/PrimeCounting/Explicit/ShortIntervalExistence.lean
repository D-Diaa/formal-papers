module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.PrimeCounting.Explicit.ExplicitTheta
public import Mathlib.Tactic

@[expose] public section

/-!
# Explicit Short-Interval Prime Existence

This module formalizes explicit short-interval prime existence theorems derived from explicit
bounds on Chebyshev's functions `θ(x)` and `ψ(x)`, together with a finite-range prime-chain
framework for closing asymptotic thresholds down to small `x ≥ 1`.

## Main Results

- `exists_prime_Ioc_of_theta_lt`: Any strict increase `θ(x) < θ(y)` yields a prime in `(x, y]`.
- `exists_prime_short_interval_of_theta_asymmetric`,
  `exists_prime_short_interval_of_theta_bound`: Explicit bounds on `θ(t) - t` of order
  `ε * t / (log t) ^ k` yield a prime in `(x, x + x / (c * (log x) ^ k)]` for all `x ≥ x₀`.
- `exists_prime_short_interval_of_psi_bound`, `exists_prime_short_interval_of_psi_exp_bound`:
  Direct bridges from explicit `ψ(x)` bounds via `ExplicitTheta`.
- `exists_prime_Ioc_of_isPrimeStepChain`, `exists_prime_Ioc_close_to_one_of_bertrand_and_chain`,
  `exists_prime_short_interval_all_gt_one_of_theta_and_chain`,
  `exists_prime_short_interval_all_ge_one_with_cushion`: Finite-range prime-chain verification
  closing asymptotic thresholds down to `x ≥ 1`.
-/

namespace PaperLib.NumberTheory.PrimeCounting.Explicit.ShortIntervalExistence

open Real Finset
open PaperLib.NumberTheory.PrimeCounting.Explicit

/-! ### Section 1: Prime Existence from Chebyshev's θ-Difference -/

/-- For `0 ≤ x ≤ y`, the difference `θ(y) - θ(x)` equals the sum of `log p` over all primes `p`
in `(⌊x⌋₊, ⌊y⌋₊]`. -/
lemma theta_sub_eq_sum_primes_Ioc (x y : ℝ) (_hx : 0 ≤ x) (hxy : x ≤ y) :
    Chebyshev.theta y - Chebyshev.theta x =
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p := by
  have hle : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hsplit : Finset.Icc 0 ⌊y⌋₊ = Finset.Icc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint ((Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, hsplit, Finset.filter_union,
    Finset.sum_union hdisj, add_sub_cancel_left]

/-- Any strict increase `θ(x) < θ(y)` with `0 ≤ x ≤ y` guarantees a prime `p ∈ (x, y]`. -/
lemma exists_prime_Ioc_of_theta_lt (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  have hpos : 0 < ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p := by
    rw [← theta_sub_eq_sum_primes_Ioc x y hx hxy]
    linarith
  have hne : ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, hp.2, Nat.lt_of_floor_lt hp.1.1, (Nat.le_floor_iff (hx.trans hxy)).mp hp.1.2⟩

/-- Closed-interval corollary of `exists_prime_Ioc_of_theta_lt`. -/
lemma exists_prime_Icc_of_theta_lt (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y := by
  obtain ⟨p, hp, hxp, hpy⟩ := exists_prime_Ioc_of_theta_lt x y hx hxy hθ
  exact ⟨p, hp, le_of_lt hxp, hpy⟩

/-- Upper bound on `θ(y) - θ(x)` in terms of the prime count in `(⌊x⌋₊, ⌊y⌋₊]`. -/
lemma theta_sub_le_card_primes_mul_log (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) :
    Chebyshev.theta y - Chebyshev.theta x ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) * Real.log y := by
  rw [theta_sub_eq_sum_primes_Ioc x y hx hxy]
  calc
    ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p
        ≤ ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).card • Real.log y := by
          refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.2.pos
          have hp_le : (p : ℝ) ≤ y :=
            le_trans (Nat.cast_le.mpr hp.1.2) (Nat.floor_le (by linarith))
          exact Real.log_le_log hp_pos hp_le
    _ = (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) * Real.log y := by
          rw [nsmul_eq_mul]

/-- Lower bound on the prime count in `(⌊x⌋₊, ⌊y⌋₊]` from `θ(y) - θ(x)`. -/
lemma card_primes_Ioc_ge_of_theta_sub (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 < y) :
    (Chebyshev.theta y - Chebyshev.theta x) / Real.log y ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime).card : ℝ) := by
  rw [div_le_iff₀ (Real.log_pos hy)]
  exact theta_sub_le_card_primes_mul_log x y hx hxy (le_of_lt hy)

/-! ### Section 2: Short-Interval Lower Bounds on θ(x + Δ) - θ(x) -/

/-- Monotonicity of `(log x) ^ k` under nonnegative shifts for `x > 1`. -/
lemma log_pow_mono_add (x Δ : ℝ) (k : ℕ) (hx : 1 < x) (hΔ : 0 ≤ Δ) :
    (Real.log x) ^ k ≤ (Real.log (x + Δ)) ^ k := by
  exact pow_le_pow_left₀ (Real.log_nonneg (le_of_lt hx))
    (Real.log_le_log (by linarith) (by linarith)) k

/-- Quantitative lower bound on `θ(x + Δ) - θ(x)` from asymmetric `θ`-bounds at `x` and
`x + Δ`. -/
lemma theta_add_sub_theta_ge_of_asymmetric_bounds (x Δ ε₁ ε₂ : ℝ) (k : ℕ)
    (hx : 1 < x) (hΔ : 0 ≤ Δ) (hε₂ : 0 ≤ ε₂)
    (hupper : Chebyshev.theta x ≤ x + ε₁ * x / (Real.log x) ^ k)
    (hlower : (x + Δ) - ε₂ * (x + Δ) / (Real.log (x + Δ)) ^ k ≤ Chebyshev.theta (x + Δ)) :
    Δ * (1 - ε₂ / (Real.log x) ^ k) - (ε₁ + ε₂) * x / (Real.log x) ^ k ≤
      Chebyshev.theta (x + Δ) - Chebyshev.theta x := by
  have hdiv : ε₂ * (x + Δ) / (Real.log (x + Δ)) ^ k ≤ ε₂ * (x + Δ) / (Real.log x) ^ k :=
    div_le_div_of_nonneg_left (mul_nonneg hε₂ (by linarith)) (pow_pos (Real.log_pos hx) k)
      (log_pow_mono_add x Δ k hx hΔ)
  have hring : Δ * (1 - ε₂ / (Real.log x) ^ k) - (ε₁ + ε₂) * x / (Real.log x) ^ k =
      (x + Δ) - ε₂ * (x + Δ) / (Real.log x) ^ k - (x + ε₁ * x / (Real.log x) ^ k) := by
    ring
  linarith

/-- Quantitative lower bound on `θ(x + x / (c * (log x) ^ k)) - θ(x)` from asymmetric
`θ`-bounds. -/
lemma theta_add_div_log_pow_sub_theta_ge (x c ε₁ ε₂ : ℝ) (k : ℕ)
    (hx : 1 < x) (hc : 0 < c) (hε₂ : 0 ≤ ε₂)
    (hupper : Chebyshev.theta x ≤ x + ε₁ * x / (Real.log x) ^ k)
    (hlower :
      (x + x / (c * (Real.log x) ^ k)) -
        ε₂ * (x + x / (c * (Real.log x) ^ k)) /
          (Real.log (x + x / (c * (Real.log x) ^ k))) ^ k ≤
        Chebyshev.theta (x + x / (c * (Real.log x) ^ k))) :
    (1 - c * (ε₁ + ε₂) - ε₂ / (Real.log x) ^ k) * x / (c * (Real.log x) ^ k) ≤
      Chebyshev.theta (x + x / (c * (Real.log x) ^ k)) - Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlogk : 0 < (Real.log x) ^ k := pow_pos hlog k
  have hΔ : 0 ≤ x / (c * (Real.log x) ^ k) := by positivity
  have h := theta_add_sub_theta_ge_of_asymmetric_bounds x (x / (c * (Real.log x) ^ k)) ε₁ ε₂ k
    hx hΔ hε₂ hupper hlower
  refine le_trans (le_of_eq ?_) h
  have hc0 : c ≠ 0 := hc.ne'
  have hlogk0 : (Real.log x) ^ k ≠ 0 := hlogk.ne'
  field_simp
  ring

/-- Strict positivity of `θ(x + x / (c * (log x) ^ k)) - θ(x)` under the threshold condition
`c * (ε₁ + ε₂) + ε₂ / (log x₀) ^ k < 1`. -/
lemma theta_lt_theta_add_div_log_pow_of_asymmetric (x x₀ c ε₁ ε₂ : ℝ) (k : ℕ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hc : 0 < c) (hε₂ : 0 ≤ ε₂)
    (hcond : c * (ε₁ + ε₂) + ε₂ / (Real.log x₀) ^ k < 1)
    (hupper : Chebyshev.theta x ≤ x + ε₁ * x / (Real.log x) ^ k)
    (hlower :
      (x + x / (c * (Real.log x) ^ k)) -
        ε₂ * (x + x / (c * (Real.log x) ^ k)) /
          (Real.log (x + x / (c * (Real.log x) ^ k))) ^ k ≤
        Chebyshev.theta (x + x / (c * (Real.log x) ^ k))) :
    Chebyshev.theta x < Chebyshev.theta (x + x / (c * (Real.log x) ^ k)) := by
  have hx1 : 1 < x := lt_of_lt_of_le hx₀ hx
  have hx_pos : 0 < x := by linarith
  have hdiff := theta_add_div_log_pow_sub_theta_ge x c ε₁ ε₂ k hx1 hc hε₂ hupper hlower
  have hlogx₀ : 0 < Real.log x₀ := Real.log_pos hx₀
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog_le : (Real.log x₀) ^ k ≤ (Real.log x) ^ k :=
    pow_le_pow_left₀ hlogx₀.le (Real.log_le_log (by linarith) hx) k
  have hdiv_le : ε₂ / (Real.log x) ^ k ≤ ε₂ / (Real.log x₀) ^ k :=
    div_le_div_of_nonneg_left hε₂ (pow_pos hlogx₀ k) hlog_le
  have hpos_coeff : 0 < 1 - c * (ε₁ + ε₂) - ε₂ / (Real.log x) ^ k := by linarith
  have hpos_lhs :
      0 < (1 - c * (ε₁ + ε₂) - ε₂ / (Real.log x) ^ k) * x / (c * (Real.log x) ^ k) := by
    positivity
  linarith

/-! ### Section 3: Explicit Short-Interval Prime Existence from θ-Bounds -/

/-- Explicit short-interval prime existence from asymmetric `θ`-bounds:
if `t - ε₂ t / (log t)^k ≤ θ(t) ≤ t + ε₁ t / (log t)^k` for all `t ≥ x₀ > 1` and
`c * (ε₁ + ε₂) + ε₂ / (log x₀)^k < 1`, then `(x, x + x / (c * (log x)^k)]` contains a prime
for every `x ≥ x₀`. -/
theorem exists_prime_short_interval_of_theta_asymmetric (x x₀ c ε₁ ε₂ : ℝ) (k : ℕ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hc : 0 < c) (hε₂ : 0 ≤ ε₂)
    (hcond : c * (ε₁ + ε₂) + ε₂ / (Real.log x₀) ^ k < 1)
    (hupper : ∀ t : ℝ, x₀ ≤ t → Chebyshev.theta t ≤ t + ε₁ * t / (Real.log t) ^ k)
    (hlower : ∀ t : ℝ, x₀ ≤ t → t - ε₂ * t / (Real.log t) ^ k ≤ Chebyshev.theta t) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  have hx1 : 1 < x := lt_of_lt_of_le hx₀ hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hΔ : 0 ≤ x / (c * (Real.log x) ^ k) := div_nonneg (by linarith) (by positivity)
  have hxy : x ≤ x + x / (c * (Real.log x) ^ k) := le_add_of_nonneg_right hΔ
  have hθ : Chebyshev.theta x < Chebyshev.theta (x + x / (c * (Real.log x) ^ k)) :=
    theta_lt_theta_add_div_log_pow_of_asymmetric x x₀ c ε₁ ε₂ k hx₀ hx hc hε₂ hcond
      (hupper x hx) (hlower _ (le_trans hx hxy))
  exact exists_prime_Ioc_of_theta_lt x (x + x / (c * (Real.log x) ^ k)) (by linarith) hxy hθ

/-- Explicit short-interval prime existence from a symmetric `θ`-bound:
if `|θ(t) - t| ≤ ε t / (log t)^k` for all `t ≥ x₀ > 1` and
`2 * c * ε + ε / (log x₀)^k < 1`, then `(x, x + x / (c * (log x)^k)]` contains a prime
for every `x ≥ x₀`. -/
theorem exists_prime_short_interval_of_theta_bound (x x₀ c ε : ℝ) (k : ℕ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hc : 0 < c) (hε : 0 ≤ ε)
    (hcond : 2 * c * ε + ε / (Real.log x₀) ^ k < 1)
    (hθ : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.theta t - t| ≤ ε * t / (Real.log t) ^ k) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  refine exists_prime_short_interval_of_theta_asymmetric x x₀ c ε ε k hx₀ hx hc hε
    (by linarith) ?_ ?_
  · intro t ht
    linarith [(abs_le.mp (hθ t ht)).2]
  · intro t ht
    linarith [(abs_le.mp (hθ t ht)).1]

/-- Closed-interval form of `exists_prime_short_interval_of_theta_bound`:
`[x, x + x / (c * (log x)^k)]` contains a prime for every `x ≥ x₀`. -/
theorem exists_prime_short_interval_Icc_of_theta_bound (x x₀ c ε : ℝ) (k : ℕ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hc : 0 < c) (hε : 0 ≤ ε)
    (hcond : 2 * c * ε + ε / (Real.log x₀) ^ k < 1)
    (hθ : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.theta t - t| ≤ ε * t / (Real.log t) ^ k) :
    ∃ p : ℕ, p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  obtain ⟨p, hp, hxp, hpy⟩ :=
    exists_prime_short_interval_of_theta_bound x x₀ c ε k hx₀ hx hc hε hcond hθ
  exact ⟨p, hp, le_of_lt hxp, hpy⟩

/-- Proportional short-interval prime existence `(x, (1 + δ) x]` from a linear `θ`-bound
`|θ(t) - t| ≤ ε t` for `t ≥ x₀ > 1`, when `2 * ε + ε * δ < δ`. -/
theorem exists_prime_Ioc_mul_of_theta_bound (x x₀ δ ε : ℝ)
    (hx₀ : 1 < x₀) (hx : x₀ ≤ x) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hcond : 2 * ε + ε * δ < δ)
    (hθ : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.theta t - t| ≤ ε * t) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * x := by
  have hcond' : 2 * δ⁻¹ * ε + ε / (Real.log x₀) ^ 0 < 1 := by
    rw [pow_zero, div_one]
    have h : (2 * ε + ε * δ) / δ < δ / δ := div_lt_div_of_pos_right hcond hδ
    rw [div_self hδ.ne'] at h
    have h_eq : (2 * ε + ε * δ) / δ = 2 * δ⁻¹ * ε + ε := by
      field_simp [hδ.ne']
    linarith
  obtain ⟨p, hp, hxp, hpy⟩ :=
    exists_prime_short_interval_of_theta_bound x x₀ δ⁻¹ ε 0 hx₀ hx (inv_pos.mpr hδ) hε hcond'
      (fun t ht => by simpa only [pow_zero, div_one] using hθ t ht)
  refine ⟨p, hp, hxp, ?_⟩
  rw [pow_zero, mul_one, div_inv_eq_mul] at hpy
  linarith

/-- Consecutive prime gap bound deduced from a short-interval prime existence witness at `p_n`. -/
lemma nth_prime_succ_sub_le_of_short_interval (n : ℕ) (Δ : ℝ)
    (h : ∃ p : ℕ, p.Prime ∧
      (Nat.nth Nat.Prime n : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) + Δ) :
    (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) ≤ Δ := by
  obtain ⟨p, hp, hlt, hle⟩ := h
  have hlt_nat : Nat.nth Nat.Prime n < p := Nat.cast_lt.mp hlt
  have hcount : n < Nat.count Nat.Prime p := by
    rw [← Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n]
    exact Nat.count_strict_mono (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n) hlt_nat
  have hsucc_le : Nat.nth Nat.Prime (n + 1) ≤ p := by
    calc Nat.nth Nat.Prime (n + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hcount
      _ = p := Nat.nth_count hp
  have hsucc_le_real : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hsucc_le
  linarith

/-! ### Section 4: Direct Bridges from Upstream `ExplicitTheta` -/

/-- Nonnegativity of `ExplicitTheta.thetaLogPowEps` for nonnegative parameters and `x₀ ≥ 1`. -/
lemma thetaLogPowEps_nonneg (ε C x₀ : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hx₀ : 1 ≤ x₀) :
    0 ≤ ExplicitTheta.thetaLogPowEps ε C x₀ k := by
  unfold ExplicitTheta.thetaLogPowEps
  have hlog : 0 ≤ Real.log x₀ := Real.log_nonneg hx₀
  positivity

/-- Explicit short-interval prime existence from a `ψ`-bound and a `ψ - θ ≤ C √t` bound,
via `ExplicitTheta.abs_theta_sub_self_le_div_log_pow_of_psi_and_diff`. -/
theorem exists_prime_short_interval_of_psi_and_diff (x x₀ c ε C : ℝ) (k : ℕ)
    (hx₀_one : 1 < x₀) (hx₀_exp : Real.exp (2 * (k : ℝ)) ≤ x₀) (hx : x₀ ≤ x)
    (hc : 0 < c) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hcond :
      2 * c * ExplicitTheta.thetaLogPowEps ε C x₀ k +
        ExplicitTheta.thetaLogPowEps ε C x₀ k / (Real.log x₀) ^ k < 1)
    (hpsi : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.psi t - t| ≤ ε * t / (Real.log t) ^ k)
    (hdiff : ∀ t : ℝ, x₀ ≤ t → Chebyshev.psi t - Chebyshev.theta t ≤ C * Real.sqrt t) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  exact exists_prime_short_interval_of_theta_bound x x₀ c
    (ExplicitTheta.thetaLogPowEps ε C x₀ k) k hx₀_one hx hc
    (thetaLogPowEps_nonneg ε C x₀ k hε hC (le_of_lt hx₀_one)) hcond
    (fun t ht =>
      ExplicitTheta.abs_theta_sub_self_le_div_log_pow_of_psi_and_diff t x₀ ε C k
        hx₀_exp ht hC (hpsi t ht) (hdiff t ht))

/-- Explicit short-interval prime existence from a `ψ`-bound alone, using the unconditional
`ψ(t) - θ(t) ≤ 18 √t` bound from `ExplicitTheta`. -/
theorem exists_prime_short_interval_of_psi_bound (x x₀ c ε : ℝ) (k : ℕ)
    (hx₀_one : 1 < x₀) (hx₀_exp : Real.exp (2 * (k : ℝ)) ≤ x₀) (hx : x₀ ≤ x)
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hcond :
      2 * c * ExplicitTheta.thetaLogPowEps ε 18 x₀ k +
        ExplicitTheta.thetaLogPowEps ε 18 x₀ k / (Real.log x₀) ^ k < 1)
    (hpsi : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.psi t - t| ≤ ε * t / (Real.log t) ^ k) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  refine exists_prime_short_interval_of_theta_bound x x₀ c
    (ExplicitTheta.thetaLogPowEps ε 18 x₀ k) k hx₀_one hx hc
    (thetaLogPowEps_nonneg ε 18 x₀ k hε (by norm_num) (le_of_lt hx₀_one)) hcond ?_
  intro t ht
  exact ExplicitTheta.abs_theta_sub_self_le_div_log_pow_of_psi_bound t x₀ ε k hx₀_exp ht (hpsi t ht)

/-- Explicit short-interval prime existence from an exponential de la Vallée Poussin bound on
`ψ(t) - t`, via `ExplicitTheta.abs_theta_sub_self_le_div_log_pow_of_exp_bound`. -/
theorem exists_prime_short_interval_of_psi_exp_bound (x x₀ c A c₁ ε : ℝ) (k : ℕ)
    (hA : 0 < A) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hx₀_one : 1 < x₀) (hx₀_exp : Real.exp (2 * (k : ℝ)) ≤ x₀)
    (hx₀_thresh : ExplicitTheta.expToLogPowThreshold A c₁ ε k ≤ x₀)
    (hx : x₀ ≤ x) (hc : 0 < c)
    (hcond :
      2 * c * ExplicitTheta.thetaLogPowEps ε 18 x₀ k +
        ExplicitTheta.thetaLogPowEps ε 18 x₀ k / (Real.log x₀) ^ k < 1)
    (hexp :
      ∀ t : ℝ, x₀ ≤ t →
        |Chebyshev.psi t - t| ≤ A * t * Real.exp (-c₁ * Real.sqrt (Real.log t))) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  refine exists_prime_short_interval_of_psi_bound x x₀ c ε k hx₀_one hx₀_exp hx hc hε.le hcond ?_
  intro t ht
  exact (hexp t ht).trans
    (ExplicitTheta.exp_error_le_div_log_pow t A c₁ ε k hA hc₁ hε (hx₀_thresh.trans ht))

/-! ### Section 5: Monotonicity of Short-Interval Endpoints -/

/-- The function `x ↦ x / (log x) ^ k` is monotone increasing on `[e ^ k, ∞)`. -/
lemma monotoneOn_self_div_log_pow (k : ℕ) :
    MonotoneOn (fun x : ℝ => x / (Real.log x) ^ k) (Set.Ici (Real.exp (k : ℝ))) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, Real.exp_zero, pow_zero, div_one]
    exact monotoneOn_id
  · intro x hx y hy hxy
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have ha_ge : (k : ℝ) ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    have ha_pos : 0 < Real.log x := lt_of_lt_of_le hk_pos ha_ge
    have hab : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
    have hb_pos : 0 < Real.log y := lt_of_lt_of_le ha_pos hab
    have h1 : Real.log y / Real.log x ≤ Real.exp ((Real.log y - Real.log x) / Real.log x) := by
      have heq : Real.log y / Real.log x = (Real.log y - Real.log x) / Real.log x + 1 := by
        field_simp [ne_of_gt ha_pos]
        ring
      rw [heq]
      exact Real.add_one_le_exp _
    have h2 : (Real.log y / Real.log x) ^ k ≤
        Real.exp ((k : ℝ) * ((Real.log y - Real.log x) / Real.log x)) := by
      calc (Real.log y / Real.log x) ^ k
          ≤ (Real.exp ((Real.log y - Real.log x) / Real.log x)) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * ((Real.log y - Real.log x) / Real.log x)) := by
            rw [← Real.exp_nat_mul]
    have h3 : (k : ℝ) * ((Real.log y - Real.log x) / Real.log x) ≤ Real.log y - Real.log x := by
      rw [mul_div_assoc', div_le_iff₀ ha_pos]
      nlinarith
    have h4 : (Real.log y / Real.log x) ^ k ≤ Real.exp (Real.log y - Real.log x) :=
      h2.trans (Real.exp_le_exp.mpr h3)
    rw [div_pow, Real.exp_sub, Real.exp_log hy_pos, Real.exp_log hx_pos,
      div_le_div_iff₀ (pow_pos ha_pos k) hx_pos] at h4
    rw [div_le_div_iff₀ (pow_pos ha_pos k) (pow_pos hb_pos k)]
    linarith

/-- For `c > 0`, the short-interval upper endpoint `x ↦ x + x / (c * (log x) ^ k)` is monotone
increasing on `[e ^ k, ∞)`. -/
lemma monotoneOn_shortIntervalUpper (c : ℝ) (k : ℕ) (hc : 0 < c) :
    MonotoneOn (fun x : ℝ => x + x / (c * (Real.log x) ^ k)) (Set.Ici (Real.exp (k : ℝ))) := by
  intro x hx y hy hxy
  have hdiv : x / (Real.log x) ^ k ≤ y / (Real.log y) ^ k :=
    monotoneOn_self_div_log_pow k hx hy hxy
  have hscaled : x / (c * (Real.log x) ^ k) ≤ y / (c * (Real.log y) ^ k) := by
    rw [mul_comm c, ← div_div, mul_comm c, ← div_div]
    exact div_le_div_of_nonneg_right hdiv hc.le
  linarith

/-- On `(1, e ^ k]` with `k ≥ 1`, the short-interval upper endpoint dominates the linear function
`(1 + 1 / (c * k ^ k)) * x`. -/
lemma shortIntervalUpper_ge_mul_of_le_exp (x c : ℝ) (k : ℕ)
    (hx₁ : 1 < x) (hx₂ : x ≤ Real.exp (k : ℝ)) (hc : 0 < c) (_hk : 1 ≤ k) :
    (1 + 1 / (c * (k : ℝ) ^ k)) * x ≤ x + x / (c * (Real.log x) ^ k) := by
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx₁
  have hlog_le : Real.log x ≤ (k : ℝ) := (Real.log_le_iff_le_exp hx0).2 hx₂
  have hden : c * Real.log x ^ k ≤ c * (k : ℝ) ^ k := by
    gcongr
  have hdiv : x / (c * (k : ℝ) ^ k) ≤ x / (c * Real.log x ^ k) :=
    div_le_div_of_nonneg_left (le_of_lt hx0) (by positivity) hden
  calc
    (1 + 1 / (c * (k : ℝ) ^ k)) * x = x + x / (c * (k : ℝ) ^ k) := by ring
    _ ≤ x + x / (c * Real.log x ^ k) := by linarith

/-- Whenever `c * (log x) ^ k ≤ 1` for `x > 1`, the short-interval upper endpoint is at least
`2 * x`. -/
lemma two_mul_le_shortIntervalUpper (x c : ℝ) (k : ℕ)
    (hx : 1 < x) (hc : 0 < c) (h : c * (Real.log x) ^ k ≤ 1) :
    2 * x ≤ x + x / (c * (Real.log x) ^ k) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hpos : 0 < c * (Real.log x) ^ k := by positivity
  have hx_le : x ≤ x / (c * (Real.log x) ^ k) := (le_div_iff₀ hpos).mpr (by nlinarith)
  linarith

/-! ### Section 6: Finite-Range Prime Chains and Closing Thresholds to x ≥ 1 -/

/-- Real-variable form of Bertrand's postulate: for every `x ≥ 1`, there is a prime in
`(x, 2 * x]`. -/
lemma exists_prime_Ioc_two_mul (x : ℝ) (hx : 1 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x := by
  have hn : ⌊x⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr hx)
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hn
  refine ⟨p, hp, ?_, ?_⟩
  · have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnp
    linarith [Nat.lt_floor_add_one x]
  · have h2 : (p : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hp2n
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ x)]

/-- A finite prime chain for a target upper-endpoint function `g : ℝ → ℝ`: every entry is prime,
the sequence is nondecreasing, and each consecutive pair satisfies `q ≤ g p`. -/
def IsPrimeStepChain (g : ℝ → ℝ) : List ℕ → Prop
  | [] => True
  | [p] => p.Prime
  | p :: q :: rest => p.Prime ∧ p ≤ q ∧ (q : ℝ) ≤ g p ∧ IsPrimeStepChain g (q :: rest)

/-- The head of a nonempty `IsPrimeStepChain` is prime. -/
lemma IsPrimeStepChain.head_prime {g : ℝ → ℝ} {p : ℕ} {rest : List ℕ}
    (h : IsPrimeStepChain g (p :: rest)) : p.Prime := by
  cases rest with
  | nil => exact h
  | cons q tl => exact h.1

/-- Inductive step for a prime chain: if `p ≤ x ≤ b` and `x` is strictly below the last element
of a prime chain starting at `p ≥ a`, and `g` is monotone on `[a, b]`, then `(x, g x]` contains
a prime. -/
lemma exists_prime_Ioc_of_isPrimeStepChain_ge (g : ℝ → ℝ) (a b x : ℝ) (p : ℕ) (rest : List ℕ)
    (hchain : IsPrimeStepChain g (p :: rest))
    (hmono : MonotoneOn g (Set.Icc a b))
    (hap : a ≤ (p : ℝ))
    (hpx : (p : ℝ) ≤ x) (hxb : x ≤ b)
    (hxlast : x < ((p :: rest).getLast (List.cons_ne_nil p rest) : ℝ)) :
    ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ g x := by
  induction rest generalizing p with
  | nil =>
    change x < (p : ℝ) at hxlast
    linarith
  | cons q tl ih =>
    rcases hchain with ⟨_, hpq, hqg, hrest⟩
    by_cases hxq : x < (q : ℝ)
    · refine ⟨q, hrest.head_prime, hxq, ?_⟩
      exact le_trans hqg (hmono ⟨hap, le_trans hpx hxb⟩ ⟨le_trans hap hpx, hxb⟩ hpx)
    · push Not at hxq
      exact ih q hrest (le_trans hap (Nat.cast_le.mpr hpq)) hxq hxlast

/-- Finite-range prime existence on `[a, b]` from a prime chain: if `g` is monotone on `[a, b]`,
`a < p ≤ g a`, and `b < last`, then every `x ∈ [a, b]` admits a prime in `(x, g x]`. -/
theorem exists_prime_Ioc_of_isPrimeStepChain (g : ℝ → ℝ) (a b : ℝ) (p : ℕ) (rest : List ℕ)
    (hchain : IsPrimeStepChain g (p :: rest))
    (hmono : MonotoneOn g (Set.Icc a b))
    (hap : a < (p : ℝ)) (hpa : (p : ℝ) ≤ g a)
    (hblast : b < ((p :: rest).getLast (List.cons_ne_nil p rest) : ℝ)) :
    ∀ x : ℝ, a ≤ x → x ≤ b → ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ g x := by
  intro x hax hxb
  by_cases hxp : x < (p : ℝ)
  · exact ⟨p, hchain.head_prime, hxp,
      le_trans hpa (hmono ⟨le_rfl, le_trans hax hxb⟩ ⟨hax, hxb⟩ hax)⟩
  · exact exists_prime_Ioc_of_isPrimeStepChain_ge g a b x p rest hchain hmono
      (le_of_lt hap) (le_of_not_gt hxp) hxb (lt_of_le_of_lt hxb hblast)

/-- Closed-interval finite-range prime existence on `[a, b]` from a prime chain. -/
theorem exists_prime_Icc_of_isPrimeStepChain (g : ℝ → ℝ) (a b : ℝ) (p : ℕ) (rest : List ℕ)
    (hchain : IsPrimeStepChain g (p :: rest))
    (hmono : MonotoneOn g (Set.Icc a b))
    (hap : a ≤ (p : ℝ)) (hpa : (p : ℝ) ≤ g a)
    (hblast : b ≤ ((p :: rest).getLast (List.cons_ne_nil p rest) : ℝ)) :
    ∀ x : ℝ, a ≤ x → x ≤ b → ∃ q : ℕ, q.Prime ∧ x ≤ (q : ℝ) ∧ (q : ℝ) ≤ g x := by
  intro x hax hxb
  by_cases hxp : x ≤ (p : ℝ)
  · refine ⟨p, hchain.head_prime, hxp, ?_⟩
    exact le_trans hpa (hmono ⟨le_rfl, le_trans hax hxb⟩ ⟨hax, hxb⟩ hax)
  · push Not at hxp
    have hgt : ∀ (l : List ℕ) (p₀ : ℕ),
        IsPrimeStepChain g (p₀ :: l) →
        a ≤ (p₀ : ℝ) →
        (p₀ : ℝ) < x →
        x ≤ ((p₀ :: l).getLast (List.cons_ne_nil p₀ l) : ℝ) →
        ∃ q : ℕ, q.Prime ∧ x ≤ (q : ℝ) ∧ (q : ℝ) ≤ g x := by
      intro l
      induction l with
      | nil =>
        intro p₀ _ _ hp₀x hxlast
        simp only [List.getLast_singleton] at hxlast
        linarith
      | cons r tl ih =>
        intro p₀ hch hap₀ hp₀x hxlast
        rcases hch with ⟨_, hp₀r, hr_le, hch'⟩
        by_cases hxr : x ≤ (r : ℝ)
        · refine ⟨r, hch'.head_prime, hxr, ?_⟩
          exact le_trans hr_le
            (hmono ⟨hap₀, le_trans (le_of_lt hp₀x) hxb⟩ ⟨hax, hxb⟩ (le_of_lt hp₀x))
        · push Not at hxr
          simp only [List.getLast_cons (List.cons_ne_nil r tl)] at hxlast
          exact ih r hch' (le_trans hap₀ (Nat.cast_le.mpr hp₀r)) hxr hxlast
    exact hgt rest p hchain hap hxp (le_trans hxb hblast)

/-- Full-range threshold closure to `x ≥ 1`: combines Bertrand's postulate on `[1, a]`,
a finite prime chain on `[a, x₀]`, and an asymptotic prime-existence theorem on `[x₀, ∞)`. -/
theorem exists_prime_Ioc_close_to_one_of_bertrand_and_chain
    (g : ℝ → ℝ) (a x₀ : ℝ) (p : ℕ) (rest : List ℕ)
    (_ha : 1 ≤ a) (_hax₀ : a ≤ x₀)
    (hlow : ∀ x : ℝ, 1 ≤ x → x ≤ a → 2 * x ≤ g x)
    (hchain : IsPrimeStepChain g (p :: rest))
    (hmono : MonotoneOn g (Set.Icc a x₀))
    (hap : a < (p : ℝ)) (hpa : (p : ℝ) ≤ g a)
    (hx₀last : x₀ < ((p :: rest).getLast (List.cons_ne_nil p rest) : ℝ))
    (hhigh : ∀ x : ℝ, x₀ ≤ x → ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ g x) :
    ∀ x : ℝ, 1 ≤ x → ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ g x := by
  intro x hx
  by_cases hxa : x ≤ a
  · obtain ⟨q, hq, hxq, hq2x⟩ := exists_prime_Ioc_two_mul x hx
    exact ⟨q, hq, hxq, hq2x.trans (hlow x hx hxa)⟩
  · by_cases hxx₀ : x ≤ x₀
    · exact exists_prime_Ioc_of_isPrimeStepChain g a x₀ p rest hchain hmono hap hpa hx₀last
        x (le_of_not_ge hxa) hxx₀
    · exact hhigh x (le_of_not_ge hxx₀)

/-- Full-range short-interval prime existence for all `x > 1`: combines an explicit `θ`-bound
on `[x₀, ∞)`, a prime chain on `[e ^ k, x₀]`, and Bertrand's postulate on `(1, e ^ k]` (when
`c * k ^ k ≤ 1`). -/
theorem exists_prime_short_interval_all_gt_one_of_theta_and_chain
    (x₀ c ε : ℝ) (k : ℕ) (p : ℕ) (rest : List ℕ)
    (hx₀_one : 1 < x₀) (_hx₀_exp : Real.exp (k : ℝ) ≤ x₀)
    (hc : 0 < c) (hε : 0 ≤ ε)
    (hsmall : c * (k : ℝ) ^ k ≤ 1)
    (hcond : 2 * c * ε + ε / (Real.log x₀) ^ k < 1)
    (hθ : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.theta t - t| ≤ ε * t / (Real.log t) ^ k)
    (hchain : IsPrimeStepChain (fun t : ℝ => t + t / (c * (Real.log t) ^ k)) (p :: rest))
    (hap : Real.exp (k : ℝ) < (p : ℝ))
    (hpa : (p : ℝ) ≤ Real.exp (k : ℝ) + Real.exp (k : ℝ) / (c * (Real.log (Real.exp (k : ℝ))) ^ k))
    (hx₀last : x₀ < ((p :: rest).getLast (List.cons_ne_nil p rest) : ℝ)) :
    ∀ x : ℝ, 1 < x →
      ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧ (q : ℝ) ≤ x + x / (c * (Real.log x) ^ k) := by
  intro x hx
  by_cases hx_exp : x ≤ Real.exp (k : ℝ)
  · obtain ⟨q, hq, hxq, hq2x⟩ := exists_prime_Ioc_two_mul x (le_of_lt hx)
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hlog_le : Real.log x ≤ (k : ℝ) :=
      (Real.log_le_iff_le_exp (by linarith)).mpr hx_exp
    have hpow : (Real.log x) ^ k ≤ (k : ℝ) ^ k :=
      pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_le k
    have hc_le : c * (Real.log x) ^ k ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hc)) hsmall
    exact ⟨q, hq, hxq, le_trans hq2x (two_mul_le_shortIntervalUpper x c k hx hc hc_le)⟩
  · by_cases hx_x₀ : x ≤ x₀
    · exact exists_prime_Ioc_of_isPrimeStepChain
        (fun t : ℝ => t + t / (c * (Real.log t) ^ k)) (Real.exp (k : ℝ)) x₀ p rest
        hchain
        ((monotoneOn_shortIntervalUpper c k hc).mono Set.Icc_subset_Ici_self)
        hap hpa hx₀last x (le_of_not_ge hx_exp) hx_x₀
    · exact exists_prime_short_interval_of_theta_bound
        x x₀ c ε k hx₀_one (le_of_not_ge hx_x₀) hc hε hcond hθ

/-- Full-range threshold closure to `x ≥ 1` with an additive gap cushion `G`:
combines an explicit `θ`-bound on `[x₀, ∞)` with a finite prime chain of step size at most `G`
covering `[1, x₀]`, yielding a prime in `(x, x + max (x / (c * (log x) ^ k)) G]` for every
`x ≥ 1`. -/
theorem exists_prime_short_interval_all_ge_one_with_cushion
    (x₀ c ε G : ℝ) (k : ℕ) (p : ℕ) (rest : List ℕ)
    (hx₀ : 1 < x₀) (hc : 0 < c) (hε : 0 ≤ ε)
    (hcond : 2 * c * ε + ε / (Real.log x₀) ^ k < 1)
    (hθ : ∀ t : ℝ, x₀ ≤ t → |Chebyshev.theta t - t| ≤ ε * t / (Real.log t) ^ k)
    (hchain : IsPrimeStepChain (fun t : ℝ => t + G) (p :: rest))
    (h1p : 1 < (p : ℝ)) (hpG : (p : ℝ) ≤ 1 + G)
    (hx₀last : x₀ < ((p :: rest).getLast (List.cons_ne_nil p rest) : ℝ)) :
    ∀ x : ℝ, 1 ≤ x →
      ∃ q : ℕ, q.Prime ∧ x < (q : ℝ) ∧
        (q : ℝ) ≤ x + max (x / (c * (Real.log x) ^ k)) G := by
  intro x hx
  rcases le_total x x₀ with hxx₀ | hx₀x
  · have hmono : MonotoneOn (fun t : ℝ => t + G) (Set.Icc 1 x₀) := by
      intro a _ b _ hab
      linarith
    obtain ⟨q, hq, hxq, hqG⟩ :=
      exists_prime_Ioc_of_isPrimeStepChain (fun t : ℝ => t + G) 1 x₀ p rest
        hchain hmono h1p hpG hx₀last x hx hxx₀
    exact ⟨q, hq, hxq, by linarith [le_max_right (x / (c * (Real.log x) ^ k)) G]⟩
  · obtain ⟨q, hq, hxq, hqlog⟩ :=
      exists_prime_short_interval_of_theta_bound x x₀ c ε k hx₀ hx₀x hc hε hcond hθ
    exact ⟨q, hq, hxq, by linarith [le_max_left (x / (c * (Real.log x) ^ k)) G]⟩

/-- Concrete finite-range prime-chain verification: for every `x ∈ [8, 126]`, the interval
`(x, 3 / 2 * x]` contains a prime, certified by the chain
`[11, 13, 19, 23, 31, 43, 61, 89, 127]`. -/
theorem exists_prime_Ioc_three_halves_mul_Icc (x : ℝ) (hx₁ : 8 ≤ x) (hx₂ : x ≤ 126) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (3 / 2 : ℝ) * x := by
  refine exists_prime_Ioc_of_isPrimeStepChain (fun t : ℝ => (3 / 2 : ℝ) * t) 8 126
    11 [13, 19, 23, 31, 43, 61, 89, 127] ?_ ?_ ?_ ?_ ?_ x hx₁ hx₂
  · simp only [IsPrimeStepChain]
    norm_num
  · intro u _ v _ huv
    linarith
  · norm_num
  · norm_num
  · simp only [List.getLast_cons_cons, List.getLast_singleton]
    norm_num

end PaperLib.NumberTheory.PrimeCounting.Explicit.ShortIntervalExistence
