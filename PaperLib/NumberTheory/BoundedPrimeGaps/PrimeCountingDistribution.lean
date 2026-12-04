module

public import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam
public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient

/-!
# Mertens Geometric Windows and Cross-Coprime Selberg Error Bounds under Distribution Level

This module develops two analytic number theory ingredients for unweighted progression sieves under
standard Lean axioms, avoiding the Prime Number Theorem:

* **Mertens geometric-window prime-counting lower bound
  (`Nat.exists_primeCounting_geom_window_ge`)**: along $x_m = (200001 / 200000)^m$, infinitely many
  indices $m \ge M_0$ satisfy
  $\pi(\lfloor x_{m + 1} \rfloor_+) - \pi(\lfloor x_m \rfloor_+) \ge
  (99999 / 100000) \cdot (x_m / (200000 \log x_m))$, deduced by telescoping prime reciprocals
  against `Nat.abs_sum_primesLE_one_div_sub_log_log_le`.
* **Trivial pointwise bound on `Nat.maxPrimeCountingModError`
  (`Nat.totient_mul_maxPrimeCountingModError_le`)**: $\varphi(q)\, E_\pi(x; q) \le 4 x$ for
  $1 \le q$, $2 \le x$, and $(q : \mathbb{R}) \le x$, together with concrete evaluations
  `Nat.maxPrimeCountingModError_three_two` and `Nat.maxPrimeCountingModError_five_two`.
* **Cross-coprime Selberg double-sum error bound
  (`Nat.exists_sum_selbergSupport_maxPrimeCountingModError_le`)**: combines fiberwise divisor
  counting, Landau's squarefree moment bound, and Cauchy–Schwarz to bound the cross-coprime
  $4$-tuple error sum under `Nat.HasPrimeDistributionLevel θ'` ($\theta' \le 1$).

## Main declarations

* `Nat.exists_primeCounting_geom_window_ge`: Mertens pigeonhole lower bound for prime counts in
  short geometric windows.
* `Nat.totient_mul_maxPrimeCountingModError_le`: pointwise upper bound
  $\varphi(q)\, E_\pi(x; q) \le 4 x$.
* `Nat.exists_sum_selbergSupport_maxPrimeCountingModError_le`: cross-coprime $4$-tuple progression
  error bound under `Nat.HasPrimeDistributionLevel`.
* `Nat.maxPrimeCountingModError_three_two`, `Nat.maxPrimeCountingModError_five_two`: concrete
  evaluation witnesses $E_\pi(3; 2) = 1$ and $E_\pi(5; 2) = 1$.
-/

public section

namespace Nat

/-! ### 1. Geometric-Window Prime-Counting Lower Bound via Mertens' Second Theorem -/

private lemma log_geom_step_bounds :
    let δ : ℝ := 1 / 200000
    let γ : ℝ := 200001 / 200000
    0 < Real.log γ ∧ δ / γ ≤ Real.log γ ∧ Real.log γ ≤ δ := by
  intro δ γ
  have hγ_gt1 : 1 < γ := by dsimp [γ]; norm_num
  have hγ_pos : 0 < γ := by dsimp [γ]; norm_num
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ_gt1
  have hhi : Real.log γ ≤ δ := by
    have h := Real.log_le_sub_one_of_pos hγ_pos
    have : γ - 1 = δ := by dsimp [γ, δ]; norm_num
    linarith
  have hlo : δ / γ ≤ Real.log γ := by
    have h := Real.log_le_sub_one_of_pos (_root_.inv_pos.mpr hγ_pos)
    rw [Real.log_inv] at h
    have : γ⁻¹ - 1 = -(δ / γ) := by dsimp [γ, δ]; norm_num
    linarith
  exact ⟨hlog_pos, hlo, hhi⟩

private lemma sum_Ico_inv_le_log_sub {m₀ : ℕ} (hm₀ : 2 ≤ m₀) :
    ∀ d : ℕ, ∑ m ∈ Finset.Ico m₀ (m₀ + d), (1 / (m : ℝ)) ≤
      Real.log (((m₀ + d - 1 : ℕ) : ℝ)) - Real.log (((m₀ - 1 : ℕ) : ℝ))
  | 0 => by simp
  | d + 1 => by
    have hIco : Finset.Ico m₀ (m₀ + (d + 1)) =
        insert (m₀ + d) (Finset.Ico m₀ (m₀ + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have ih := sum_Ico_inv_le_log_sub hm₀ d
    set M : ℕ := m₀ + d
    have hM2 : 2 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
      have : 1 ≤ M - 1 := by omega
      exact_mod_cast this
    have hdiv_pos : 0 < ((M - 1 : ℕ) : ℝ) / (M : ℝ) := _root_.div_pos hM1_pos hM_pos
    have hlog_div := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hM1_pos.ne' hM_pos.ne'] at hlog_div
    have hcast_sub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hsub_eq : ((M - 1 : ℕ) : ℝ) / (M : ℝ) - 1 = -(1 / (M : ℝ)) := by
      rw [hcast_sub]; field_simp [hM_pos.ne']; ring
    have hstep : 1 / (M : ℝ) ≤ Real.log (M : ℝ) - Real.log (((M - 1 : ℕ) : ℝ)) := by linarith
    rw [show m₀ + (d + 1) - 1 = M by omega]; linarith

private lemma telescope_primesLE_one_div (F : ℕ → Finset ℕ) (hmono : ∀ m, F m ⊆ F (m + 1))
    (m₀ : ℕ) :
    ∀ d : ℕ, ∑ p ∈ F (m₀ + d), (1 / (p : ℝ)) =
      (∑ p ∈ F m₀, (1 / (p : ℝ))) +
        ∑ m ∈ Finset.Ico m₀ (m₀ + d), ∑ p ∈ F (m + 1) \ F m, (1 / (p : ℝ))
  | 0 => by simp
  | d + 1 => by
    have hIco : Finset.Ico m₀ (m₀ + (d + 1)) =
        insert (m₀ + d) (Finset.Ico m₀ (m₀ + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsdiff := Finset.sum_sdiff (f := fun p : ℕ ↦ (1 / (p : ℝ))) (hmono (m₀ + d))
    rw [hIco, Finset.sum_insert (by simp), show m₀ + (d + 1) = (m₀ + d) + 1 by omega,
      ← hsdiff, telescope_primesLE_one_div F hmono m₀ d]
    ring

/-- **Mertens Geometric-Window Prime-Counting Lower Bound**: along the geometric progression
$x_m = (200001 / 200000)^m$, for every threshold $M_0 \in \mathbb{N}$ there exists $m \ge M_0$
such that
\[
  \Bigl(1 - \frac{1}{100000}\Bigr) \frac{(1 / 200000)\, x_m}{\log x_m}
  \le \pi(\lfloor x_{m + 1} \rfloor_+) - \pi(\lfloor x_m \rfloor_+).
\] -/
theorem exists_primeCounting_geom_window_ge (M₀ : ℕ) :
    ∃ m : ℕ, M₀ ≤ m ∧
      (99999 / 100000 : ℝ) *
        ((1 / 200000 : ℝ) * ((200001 / 200000 : ℝ) ^ m) /
          Real.log (((200001 / 200000 : ℝ) ^ m))) ≤
      (Nat.primeCounting ⌊((200001 / 200000 : ℝ) ^ (m + 1))⌋₊ : ℝ) -
        (Nat.primeCounting ⌊((200001 / 200000 : ℝ) ^ m)⌋₊ : ℝ) := by
  by_contra hnone; push Not at hnone
  set δ : ℝ := 1 / 200000
  set γ : ℝ := 200001 / 200000
  obtain ⟨hlogγ_pos, hlogγ_lo, _hlogγ_hi⟩ := log_geom_step_bounds
  have hγ_pos : 0 < γ := by dsimp [γ]; norm_num
  have hγ_ge1 : 1 ≤ γ := by dsimp [γ]; norm_num
  let m₀ : ℕ := max M₀ 1000000
  have hm₀_M₀ : M₀ ≤ m₀ := le_max_left M₀ 1000000
  have hm₀_big : 1000000 ≤ m₀ := le_max_right M₀ 1000000
  let F : ℕ → Finset ℕ := fun m ↦ Nat.primesLE ⌊γ ^ m⌋₊
  have hF_mono : ∀ m, F m ⊆ F (m + 1) := fun m p hp ↦ by
    rcases Nat.mem_primesLE.mp hp with ⟨hp_le, hpr⟩
    exact Nat.mem_primesLE.mpr
      ⟨hp_le.trans (Nat.floor_mono (pow_le_pow_right₀ hγ_ge1 (Nat.le_succ m))), hpr⟩
  have hslice_le : ∀ m : ℕ, m₀ ≤ m →
      (∑ p ∈ F (m + 1) \ F m, (1 / (p : ℝ))) ≤ (249999 / 250000 : ℝ) * (1 / (m : ℝ)) := by
    intro m hm
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < γ ^ m := pow_pos hγ_pos m
    have hpt : ∀ p ∈ F (m + 1) \ F m, (1 / (p : ℝ)) ≤ 1 / (γ ^ m) := fun p hp ↦ by
      rcases Finset.mem_sdiff.mp hp with ⟨hp_in, hp_not⟩
      have hpr : p.Prime := (Nat.mem_primesLE.mp hp_in).2
      have hgt : ¬ p ≤ ⌊γ ^ m⌋₊ := fun hle ↦ hp_not (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
      have hfl_lt : (⌊γ ^ m⌋₊ : ℝ) + 1 ≤ (p : ℝ) :=
        by exact_mod_cast (by omega : ⌊γ ^ m⌋₊ + 1 ≤ p)
      exact one_div_le_one_div_of_le hpow_pos ((Nat.lt_floor_add_one (γ ^ m)).le.trans hfl_lt)
    have hcard_eq : (((F (m + 1) \ F m).card : ℕ) : ℝ) =
        (Nat.primeCounting ⌊γ ^ (m + 1)⌋₊ : ℝ) - (Nat.primeCounting ⌊γ ^ m⌋₊ : ℝ) := by
      have hadd := Finset.card_sdiff_add_card_eq_card (hF_mono m)
      rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hadd
      have hcast : (((F (m + 1) \ F m).card : ℕ) : ℝ) + (Nat.primeCounting ⌊γ ^ m⌋₊ : ℝ) =
          (Nat.primeCounting ⌊γ ^ (m + 1)⌋₊ : ℝ) := by exact_mod_cast hadd
      linarith
    have hbad := (hnone m (hm₀_M₀.trans hm)).le
    rw [Real.log_pow] at hbad
    have hratio_γ : (99999 / 100000 : ℝ) * (δ / Real.log γ) ≤ 249999 / 250000 := by
      have h1 : δ / Real.log γ ≤ γ := by
        rw [div_le_iff₀ hlogγ_pos]
        have h2 := (div_le_iff₀ hγ_pos).mp hlogγ_lo
        dsimp [δ, γ] at h2 ⊢; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (by dsimp [γ]; norm_num)
    calc ∑ p ∈ F (m + 1) \ F m, (1 / (p : ℝ))
        ≤ ∑ _p ∈ F (m + 1) \ F m, (1 / (γ ^ m)) := Finset.sum_le_sum hpt
      _ = (((F (m + 1) \ F m).card : ℕ) : ℝ) * (1 / (γ ^ m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((99999 / 100000 : ℝ) * (δ * γ ^ m / ((m : ℝ) * Real.log γ))) * (1 / (γ ^ m)) := by
          rw [hcard_eq]; exact mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = ((99999 / 100000 : ℝ) * (δ / Real.log γ)) * (1 / (m : ℝ)) := by
          field_simp [hpow_pos.ne', hm_pos.ne', hlogγ_pos.ne']
      _ ≤ (249999 / 250000 : ℝ) * (1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio_γ (by positivity)
  let C₀ : ℝ := ∑ p ∈ F m₀, (1 / (p : ℝ))
  let target_log : ℝ := 250000 * (C₀ + 24 - Real.log (Real.log γ)) + 10
  let d : ℕ := ⌈Real.exp (max 1 target_log)⌉₊ + 1
  let K : ℕ := m₀ + d
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hQK_ge2 : 2 ≤ γ ^ K := by
    have hK_big : 1000000 ≤ K := by dsimp [K]; omega
    have hbern : 1 + (K : ℝ) * δ ≤ (1 + δ) ^ K := one_add_mul_le_pow (by dsimp [δ]; norm_num) K
    have hγ_eq : 1 + δ = γ := by dsimp [δ, γ]; norm_num
    have hK_real : (1000000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_big
    rw [hγ_eq] at hbern; dsimp [δ] at hbern; linarith
  have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hQK_ge2)).1
  have hlog_QK : Real.log (Real.log (γ ^ K)) = Real.log (K : ℝ) + Real.log (Real.log γ) := by
    rw [Real.log_pow, Real.log_mul hK_pos.ne' hlogγ_pos.ne']
  rw [hlog_QK] at hmertens
  have htel := telescope_primesLE_one_div F hF_mono m₀ d
  have hsum_hi : ∑ p ∈ F K, (1 / (p : ℝ)) ≤ C₀ + (249999 / 250000 : ℝ) * Real.log (K : ℝ) := by
    dsimp [K]; rw [htel]
    have h1 : (∑ m ∈ Finset.Ico m₀ (m₀ + d), ∑ p ∈ F (m + 1) \ F m, (1 / (p : ℝ))) ≤
        (249999 / 250000 : ℝ) * ∑ m ∈ Finset.Ico m₀ (m₀ + d), (1 / (m : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m hm ↦ hslice_le m (Finset.mem_Ico.mp hm).1
    have h2 := sum_Ico_inv_le_log_sub (by omega : 2 ≤ m₀) d
    have hlog_m₀_nn : 0 ≤ Real.log (((m₀ - 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₀ - 1))
    have hlog_le_K : Real.log (((m₀ + d - 1 : ℕ) : ℝ)) ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m₀ + d - 1))
        (by exact_mod_cast (by dsimp [K]; omega : m₀ + d - 1 ≤ K))
    have h3 : ∑ m ∈ Finset.Ico m₀ (m₀ + d), (1 / (m : ℝ)) ≤ Real.log (K : ℝ) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 249999 / 250000)
    dsimp [C₀]; linarith
  have hexp_lt : Real.exp (max 1 target_log) < (K : ℝ) := by
    have hd_le : d ≤ K := by dsimp [K]; omega
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr ((Nat.lt_succ_self _).trans_le hd_le))
  have hlogK_gt : target_log ≤ Real.log (K : ℝ) :=
    (le_max_right 1 target_log).trans
      (Real.log_exp (max 1 target_log) ▸ Real.log_lt_log (Real.exp_pos _) hexp_lt).le
  change _ ≤ ∑ p ∈ F K, (1 / (p : ℝ)) - _ at hmertens
  dsimp [target_log] at hlogK_gt; linarith

/-! ### 2. Pointwise `maxPrimeCountingModError` Bound and Cross-Coprime Cauchy–Schwarz Estimate -/

private lemma card_Icc_prime_modEq_le (K q a : ℕ) :
    (((Finset.Icc 1 K).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])).card) ≤ K / q + 1 := by
  set S := (Finset.Icc 1 K).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])
  have hinj : Set.InjOn (fun p : ℕ ↦ p / q) (S : Set ℕ) := fun p₁ hp₁ p₂ hp₂ hdiv ↦ by
    have hm₁ : p₁ % q = a % q := Int.natCast_modEq_iff.mp (Finset.mem_filter.mp hp₁).2.2
    have hm₂ : p₂ % q = a % q := Int.natCast_modEq_iff.mp (Finset.mem_filter.mp hp₂).2.2
    have hdiv' : p₁ / q = p₂ / q := hdiv
    calc p₁ = q * (p₁ / q) + p₁ % q := (Nat.div_add_mod p₁ q).symm
      _ = q * (p₂ / q) + p₂ % q := by rw [hdiv', hm₁, hm₂]
      _ = p₂ := Nat.div_add_mod p₂ q
  have hsub : S.image (fun p : ℕ ↦ p / q) ⊆ Finset.range (K / q + 1) := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2))
  calc S.card = (S.image (fun p : ℕ ↦ p / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (K / q + 1)).card := Finset.card_le_card hsub
    _ = K / q + 1 := Finset.card_range _

/-- Pointwise trivial bound on `Nat.maxPrimeCountingModError`: for $1 \le q$, $2 \le x$, and
$(q : \mathbb{R}) \le x$, one has $\varphi(q)\, E_\pi(x; q) \le 4 x$. -/
theorem totient_mul_maxPrimeCountingModError_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : 2 ≤ x)
    (hqx : (q : ℝ) ≤ x) :
    (q.totient : ℝ) * Nat.maxPrimeCountingModError x q ≤ 4 * x := by
  have hx_nn : 0 ≤ x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have htot_le_q : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  have hpi_le_x : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x := by
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
    have hcard : Nat.primeCounting ⌊x⌋₊ ≤ ⌊x⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx_nn)
  have hmax_le : Nat.maxPrimeCountingModError x q ≤ (4 * x) / (q.totient : ℝ) := by
    refine Nat.maxPrimeCountingModError_le (by positivity) fun a _ ↦ ?_
    rw [le_div_iff₀ htot_pos]
    have hdiv_le : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ x / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      calc ((⌊x⌋₊ / q : ℕ) : ℝ) * (q : ℝ) = ((⌊x⌋₊ / q * q : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self ⌊x⌋₊ q)
        _ ≤ x := Nat.floor_le hx_nn
    have hmod_le : (Nat.primeCountingMod x q a : ℝ) ≤ x / (q : ℝ) + 1 := by
      rw [Nat.primeCountingMod_def]
      have hnat : (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (q : ℤ)])).card : ℝ) ≤
          ((⌊x⌋₊ / q + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_Icc_prime_modEq_le ⌊x⌋₊ q a)
      push_cast at hnat; linarith
    have htot_mod : (q.totient : ℝ) * (Nat.primeCountingMod x q a : ℝ) ≤ 2 * x := by
      have hratio : (q.totient : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr htot_le_q
      calc (q.totient : ℝ) * (Nat.primeCountingMod x q a : ℝ)
          ≤ (q.totient : ℝ) * (x / (q : ℝ) + 1) := mul_le_mul_of_nonneg_left hmod_le htot_pos.le
        _ = x * ((q.totient : ℝ) / (q : ℝ)) + (q.totient : ℝ) := by ring
        _ ≤ x * 1 + x := _root_.add_le_add (mul_le_mul_of_nonneg_left hratio hx_nn)
            (htot_le_q.trans hqx)
        _ = 2 * x := by ring
    have hU_nn : 0 ≤ (Nat.primeCountingMod x q a : ℝ) := Nat.cast_nonneg _
    have hV_nn : 0 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ) := by positivity
    have habs : |(Nat.primeCountingMod x q a : ℝ) -
        (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)| ≤
        (Nat.primeCountingMod x q a : ℝ) + (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(Nat.primeCountingMod x q a : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)| *
          (q.totient : ℝ)
        ≤ ((Nat.primeCountingMod x q a : ℝ) + (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)) *
            (q.totient : ℝ) := mul_le_mul_of_nonneg_right habs htot_pos.le
      _ = (q.totient : ℝ) * (Nat.primeCountingMod x q a : ℝ) + (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
          rw [add_mul, div_mul_cancel₀ _ htot_pos.ne', mul_comm]
      _ ≤ 2 * x + x := _root_.add_le_add htot_mod hpi_le_x
      _ ≤ 4 * x := by linarith
  calc (q.totient : ℝ) * Nat.maxPrimeCountingModError x q
      ≤ (q.totient : ℝ) * ((4 * x) / (q.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left hmax_le htot_pos.le
    _ = 4 * x := mul_div_cancel₀ _ htot_pos.ne'

/-- Concrete evaluation witness: at cutoff $x = 3$ and modulus $q = 2$,
`Nat.maxPrimeCountingModError 3 2 = 1`. -/
theorem maxPrimeCountingModError_three_two : Nat.maxPrimeCountingModError 3 2 = 1 := by
  rw [Nat.maxPrimeCountingModError_def]
  have hfilt : (Finset.range 2).filter (·.Coprime 2) = {1} := by decide
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hmod : Nat.primeCountingMod 3 2 ((1 : ℕ) : ℤ) = 1 := by
    rw [Nat.primeCountingMod_def, hfl]; decide
  have hpi : Nat.primeCounting 3 = 2 := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]; decide
  have htot : (2 : ℕ).totient = 1 := by decide
  rw [hfilt, Finset.sup_singleton, hfl, Real.coe_toNNReal _ (abs_nonneg _), hmod, hpi, htot]
  norm_num

/-- Concrete evaluation witness: at cutoff $x = 5$ and modulus $q = 2$,
`Nat.maxPrimeCountingModError 5 2 = 1`. -/
theorem maxPrimeCountingModError_five_two : Nat.maxPrimeCountingModError 5 2 = 1 := by
  rw [Nat.maxPrimeCountingModError_def]
  have hfilt : (Finset.range 2).filter (·.Coprime 2) = {1} := by decide
  have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  have hmod : Nat.primeCountingMod 5 2 ((1 : ℕ) : ℤ) = 2 := by
    rw [Nat.primeCountingMod_def, hfl]; decide
  have hpi : Nat.primeCounting 5 = 3 := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one]; decide
  have htot : (2 : ℕ).totient = 1 := by decide
  rw [hfilt, Finset.sup_singleton, hfl, Real.coe_toNNReal _ (abs_nonneg _), hmod, hpi, htot]
  norm_num

private lemma pow_succ_card_primeFactors_eq_sum_divisors (m : ℕ) {M : ℕ} (hM : Squarefree M) :
    ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card =
      ∑ a ∈ M.divisors, (m : ℝ) ^ a.primeFactors.card := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun a ↦ if a = 0 then 0 else (m : ℝ) ^ a.primeFactors.card, rfl⟩
  have hf_mult : f.IsMultiplicative := by
    refine ⟨by simp [f], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [f]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [f]
    have hdisj : Disjoint a.primeFactors b.primeFactors :=
      Finset.disjoint_left.mpr fun p hpa hpb ↦
        (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
          (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
            (Nat.dvd_of_mem_primeFactors hpb))
    have hpf : (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
      rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint hdisj]
    simp only [f, ArithmeticFunction.coe_mk, ha0, hb0, mul_ne_zero ha0 hb0,
      ↓reduceIte, hpf, _root_.pow_add]
  have hprod : ∏ p ∈ M.primeFactors, (1 + f p) = ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card := by
    have hp_eq : ∀ p ∈ M.primeFactors, 1 + f p = ((m + 1 : ℕ) : ℝ) := fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [f, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte,
        hpp.primeFactors, Finset.card_singleton, pow_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.prod_congr rfl hp_eq, Finset.prod_const]
  rw [← hprod, hf_mult.prodPrimeFactors_one_add_of_squarefree hM]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [f, (Nat.pos_of_mem_divisors ha).ne']

private lemma sum_Icc_squarefree_pow_card_primeFactors_div_totient_le (m : ℕ) {Q : ℕ}
    (hQ : 1 ≤ Q) :
    ∑ M ∈ (Finset.Icc 1 Q).filter Squarefree,
      (m : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) ≤
      (4 * (1 + Real.log (Q : ℝ))) ^ m := by
  set S_Q := (Finset.Icc 1 Q).filter Squarefree
  induction m with
  | zero =>
    rw [pow_zero]
    have h1_mem : 1 ∈ S_Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩
    have hterm : ∀ M ∈ S_Q, ((0 : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) =
        if M = 1 then 1 else 0 := fun M hM ↦ by
      rcases eq_or_ne M 1 with rfl | hne
      · simp
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hM0 : M ≠ 0 := (Finset.mem_filter.mp hM).2.ne_zero
        have hcard_ne : M.primeFactors.card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hM0⟩⟩
        simp [hne, zero_pow hcard_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S_Q 1 (fun _ ↦ (1 : ℝ)),
      ite_eq_left h1_mem]
  | succ m ih =>
    let f : ℕ → ℝ := fun a ↦ (m : ℝ) ^ a.primeFactors.card / (a.totient : ℝ)
    let g : ℕ → ℝ := fun b ↦ 1 / (b.totient : ℝ)
    have hexpand : ∀ M ∈ S_Q, ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) =
        ∑ a ∈ M.divisors, f a * g (M / a) := fun M hM ↦ by
      have hM_sq : Squarefree M := (Finset.mem_filter.mp hM).2
      rw [pow_succ_card_primeFactors_eq_sum_divisors m hM_sq, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdvd : a ∣ M := Nat.dvd_of_mem_divisors ha
      have hmul : a * (M / a) = M := Nat.mul_div_cancel' hdvd
      have hcop : a.Coprime (M / a) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hM_sq)).1
      have htot : (M.totient : ℝ) = (a.totient : ℝ) * ((M / a).totient : ℝ) := by
        conv_lhs => rw [← hmul]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
      dsimp [f, g]; rw [htot]; ring
    let T := S_Q.sigma (fun M ↦ M.divisors)
    let ψ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 / p.2)
    have hψ_maps : ∀ p ∈ T, ψ p ∈ S_Q ×ˢ Finset.Icc 1 Q := fun p hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hM_mem, ha_div⟩
      rcases Finset.mem_filter.mp hM_mem with ⟨hM_Icc, hM_sq⟩
      rcases Finset.mem_Icc.mp hM_Icc with ⟨hM1, hMQ⟩
      have hdvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors ha_div
      have ha_pos : 0 < p.2 := Nat.pos_of_mem_divisors ha_div
      have ha_le : p.2 ≤ p.1 := Nat.le_of_dvd hM1 hdvd
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le.trans hMQ⟩,
          hM_sq.squarefree_of_dvd hdvd⟩,
         Finset.mem_Icc.mpr ⟨Nat.div_pos ha_le ha_pos, (Nat.div_le_self p.1 p.2).trans hMQ⟩⟩
    have hψ_inj : Set.InjOn ψ (T : Set (Σ _ : ℕ, ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hd₁ : p₁.2 ∣ p₁.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₁).2
      have hd₂ : p₂.2 ∣ p₂.1 := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₂).2
      have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have h1 : p₁.1 = p₂.1 := by rw [← Nat.mul_div_cancel' hd₁, hq, h2, Nat.mul_div_cancel' hd₂]
      cases p₁; cases p₂; simp only at h1 h2; subst h1 h2; rfl
    have hconv : ∑ M ∈ S_Q, ∑ a ∈ M.divisors, f a * g (M / a) ≤
        (∑ a ∈ S_Q, f a) * reciprocalTotientSum Q := by
      calc ∑ M ∈ S_Q, ∑ a ∈ M.divisors, f a * g (M / a)
          = ∑ p ∈ T, f (ψ p).1 * g (ψ p).2 := by rw [Finset.sum_sigma']
        _ = ∑ q ∈ T.image ψ, f q.1 * g q.2 := by rw [Finset.sum_image hψ_inj]
        _ ≤ ∑ q ∈ S_Q ×ˢ Finset.Icc 1 Q, f q.1 * g q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun q hq ↦ by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact hψ_maps p hp)
              (fun _ _ _ ↦ by dsimp [f, g]; positivity)
        _ = (∑ a ∈ S_Q, f a) * reciprocalTotientSum Q := by
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, reciprocalTotientSum_def]
    have hrec_le : reciprocalTotientSum Q ≤ 4 * (1 + Real.log (Q : ℝ)) := reciprocalTotientSum_le hQ
    have hbase_nn : 0 ≤ 4 * (1 + Real.log (Q : ℝ)) := by
      have := Real.log_natCast_nonneg Q; positivity
    calc ∑ M ∈ S_Q, ((m + 1 : ℕ) : ℝ) ^ M.primeFactors.card / (M.totient : ℝ)
        = ∑ M ∈ S_Q, ∑ a ∈ M.divisors, f a * g (M / a) := Finset.sum_congr rfl hexpand
      _ ≤ (∑ a ∈ S_Q, f a) * reciprocalTotientSum Q := hconv
      _ ≤ (4 * (1 + Real.log (Q : ℝ))) ^ m * (4 * (1 + Real.log (Q : ℝ))) :=
          mul_le_mul ih hrec_le (reciprocalTotientSum_nonneg Q) (pow_nonneg hbase_nn m)
      _ = (4 * (1 + Real.log (Q : ℝ))) ^ (m + 1) := by ring

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero)
  have hgb_dvd : g ∣ b := Nat.gcd_dvd_right a b
  have hb_mul : g * (b / g) = b := Nat.mul_div_cancel' hgb_dvd
  have hsq_b := Nat.squarefree_mul_iff.mp (hb_mul.symm ▸ hb)
  have hlcm_eq : Nat.lcm a b = a * (b / g) := by
    refine mul_left_cancel₀ hg_pos.ne' ?_
    calc g * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      _ = a * (g * (b / g)) := by rw [hb_mul]
      _ = g * (a * (b / g)) := by ring
  have hcop_aq : a.Coprime (b / g) := Nat.coprime_of_dvd fun p hp hpa hpq ↦ by
    have hpb : p ∣ b := hpq.trans (Nat.div_dvd_of_dvd hgb_dvd)
    exact hp.not_dvd_one (hsq_b.1.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpq)
  rw [hlcm_eq]; exact Nat.squarefree_mul_iff.mpr ⟨hcop_aq, ha, hsq_b.2.2⟩

private lemma nat_coprime_prod_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) {a : ℕ}
    (h : ∀ b ∈ s, a.Coprime (f b)) : a.Coprime (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x t)).mul_right
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma squarefree_finset_prod {ι : Type*} (s : Finset ι) (u : ι → ℕ)
    (hsq : ∀ i ∈ s, Squarefree (u i))
    (hcop : (s : Set ι).Pairwise fun i j ↦ (u i).Coprime (u j)) :
    Squarefree (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact squarefree_one
  | @insert i₀ t hi₀ ih =>
    rw [Finset.prod_insert hi₀]
    exact Nat.squarefree_mul_iff.mpr
      ⟨nat_coprime_prod_right t u fun j hj ↦
        hcop (Finset.mem_insert_self i₀ t) (Finset.mem_insert_of_mem hj) (fun h ↦ hi₀ (h ▸ hj)),
       hsq i₀ (Finset.mem_insert_self i₀ t),
       ih (fun j hj ↦ hsq j (Finset.mem_insert_of_mem hj))
         (hcop.mono (Finset.subset_insert i₀ t))⟩

private lemma pairwise_coprime_of_squarefree_univ_prod {d : ℕ} {v : Fin d → ℕ}
    (hsq : Squarefree (∏ i, v i)) : Pairwise fun i j ↦ (v i).Coprime (v j) := fun i j hij ↦
  Nat.coprime_of_dvd fun p hp hpi hpj ↦ by
    have hdvd_pair : v i * v j ∣ ∏ l, v l := by
      simpa [Finset.prod_pair hij] using
        Finset.prod_dvd_prod_of_subset ({i, j} : Finset (Fin d)) Finset.univ v
          (Finset.subset_univ _)
    exact hp.not_isUnit (hsq p ((mul_dvd_mul hpi hpj).trans hdvd_pair))

private lemma prod_lcm_mem_sqfreeCoprimeFinset {d W R : ℕ} {v₁' v₂' : Fin d → ℕ}
    (hv₁ : v₁' ∈ selbergSupportFinset d W R) (hv₂ : v₂' ∈ selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) ∈ sqfreeCoprimeFinset W (R ^ 2) := by
  rcases mem_selbergSupportFinset_iff.mp hv₁ with ⟨hlt₁, hsq₁, hcopW₁⟩
  rcases mem_selbergSupportFinset_iff.mp hv₂ with ⟨hlt₂, hsq₂, hcopW₂⟩
  have hpair₁ := pairwise_coprime_of_squarefree_univ_prod hsq₁
  have hpair₂ := pairwise_coprime_of_squarefree_univ_prod hsq₂
  let u : Fin d → ℕ := fun i ↦ Nat.lcm (v₁' i) (v₂' i)
  have hu_sq : ∀ i : Fin d, Squarefree (u i) := fun i ↦
    squarefree_lcm (hsq₁.squarefree_of_dvd (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i)))
      (hsq₂.squarefree_of_dvd (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i)))
  have hu_pair : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      fun i₁ i₂ ↦ (u i₁).Coprime (u i₂) := fun i₁ _ i₂ _ hne ↦ by
    have hmul_cop : (v₁' i₁ * v₂' i₁).Coprime (v₁' i₂ * v₂' i₂) :=
      ((hpair₁ hne).mul_right (hcross i₁ i₂ hne)).mul_left
        (((hcross i₂ i₁ hne.symm).symm).mul_right (hpair₂ hne))
    exact (hmul_cop.coprime_dvd_left (lcm_dvd_mul _ _)).coprime_dvd_right (lcm_dvd_mul _ _)
  have hM_sq : Squarefree (∏ i : Fin d, u i) :=
    squarefree_finset_prod Finset.univ u (fun i _ ↦ hu_sq i) hu_pair
  have hM_cop : (∏ i : Fin d, u i).Coprime W :=
    (nat_coprime_prod_right Finset.univ u fun i _ ↦ by
      have hc₁ := hcopW₁.coprime_dvd_left (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))
      have hc₂ := hcopW₂.coprime_dvd_left (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i))
      exact ((hc₁.mul_left hc₂).coprime_dvd_left (lcm_dvd_mul _ _)).symm).symm
  have hM_le : (∏ i : Fin d, u i) ≤ R ^ 2 := by
    have hu_le : ∀ i : Fin d, u i ≤ v₁' i * v₂' i := fun i ↦
      Nat.le_of_dvd (Nat.mul_pos
        (Nat.pos_of_ne_zero
          (hsq₁.squarefree_of_dvd (Finset.dvd_prod_of_mem v₁' (Finset.mem_univ i))).ne_zero)
        (Nat.pos_of_ne_zero
          (hsq₂.squarefree_of_dvd (Finset.dvd_prod_of_mem v₂' (Finset.mem_univ i))).ne_zero))
        (lcm_dvd_mul _ _)
    calc ∏ i : Fin d, u i ≤ ∏ i : Fin d, (v₁' i * v₂' i) := Finset.prod_le_prod fun i _ ↦ hu_le i
      _ = (∏ i : Fin d, v₁' i) * (∏ i : Fin d, v₂' i) := Finset.prod_mul_distrib
      _ ≤ R * R := Nat.mul_le_mul hlt₁.le hlt₂.le
      _ = R ^ 2 := (sq R).symm
  exact mem_sqfreeCoprimeFinset_iff.mpr ⟨Nat.pos_of_ne_zero hM_sq.ne_zero, hM_le, hM_sq, hM_cop⟩

private lemma sum_selbergSupport_le_sum_sqfreeCoprimeFinset (d W R : ℕ) {f : ℕ → ℝ}
    (hf : ∀ M, 0 ≤ f M) :
    (∑ v₁' ∈ selbergSupportFinset d W R,
      ∑ v₂' ∈ selbergSupportFinset d W R,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          f (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
        else 0) ≤
      ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2), ((M.divisors.card : ℝ) ^ (2 * d)) * f M := by
  set S := selbergSupportFinset d W R
  set P := (S ×ˢ S).filter (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (p.1 i₁).Coprime (p.2 i₂))
  let lcmProd : (Fin d → ℕ) × (Fin d → ℕ) → ℕ := fun p ↦ ∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)
  have hmaps : ∀ p ∈ P, lcmProd p ∈ sqfreeCoprimeFinset W (R ^ 2) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_prod, hcross⟩
    exact prod_lcm_mem_sqfreeCoprimeFinset (Finset.mem_product.mp hp_prod).1
      (Finset.mem_product.mp hp_prod).2 hcross
  have hfiber_eq :
      (∑ v₁' ∈ S, ∑ v₂' ∈ S,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          f (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
        else 0) =
      ∑ M ∈ sqfreeCoprimeFinset W (R ^ 2),
        ((P.filter (fun p ↦ lcmProd p = M)).card : ℝ) * f M := by
    rw [← Finset.sum_product', ← Finset.sum_filter,
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ f (lcmProd p))]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfiber_eq]
  refine Finset.sum_le_sum fun M hM ↦ ?_
  have hM0 : M ≠ 0 := (mem_sqfreeCoprimeFinset_iff.mp hM).2.2.1.ne_zero
  let D_pi := Fintype.piFinset (fun _ : Fin d ↦ M.divisors)
  have hsub : P.filter (fun p ↦ lcmProd p = M) ⊆ D_pi ×ˢ D_pi := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans
        (Finset.dvd_prod_of_mem (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i)), hM0⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans
        (Finset.dvd_prod_of_mem (fun j ↦ Nat.lcm (p.1 j) (p.2 j)) (Finset.mem_univ i)), hM0⟩
  have hcard : (P.filter (fun p ↦ lcmProd p = M)).card ≤ M.divisors.card ^ (2 * d) := by
    calc (P.filter (fun p ↦ lcmProd p = M)).card
        ≤ (D_pi ×ˢ D_pi).card := Finset.card_le_card hsub
      _ = M.divisors.card ^ d * M.divisors.card ^ d := by
          simp [D_pi, Finset.card_product, Fintype.card_piFinset]
      _ = M.divisors.card ^ (2 * d) := by rw [← _root_.pow_add, two_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf M)

/-- **Cross-Coprime Selberg Double-Sum Bound for `Nat.maxPrimeCountingModError`**: if
`Nat.HasPrimeDistributionLevel θ'` holds with $\theta' \le 1$, then for every $1 \le W$ and $A > 0$
there exists $C > 0$ such that whenever $2 \le R$, $4 \le x$, and $W R^2 \le x^{\theta'}$, the
cross-coprime $4$-tuple error sum is bounded by $C x / (\log x)^A$. -/
theorem exists_sum_selbergSupport_maxPrimeCountingModError_le {θ' : ℝ}
    (hθ'_le : θ' ≤ 1) (hlev : Nat.HasPrimeDistributionLevel θ') {W : ℕ} (hW : 1 ≤ W)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ} {x : ℝ}, 2 ≤ R → 4 ≤ x →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ x ^ θ' →
      (∑ v₁' ∈ selbergSupportFinset 4 W R,
        ∑ v₂' ∈ selbergSupportFinset 4 W R,
          if ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.maxPrimeCountingModError x (W * ∏ i : Fin 4, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C * x / (Real.log x) ^ A := by
  let K : ℕ := 2 ^ 16
  let A_EH : ℝ := 2 * A + (K : ℝ)
  have hA_EH_pos : 0 < A_EH := by dsimp [A_EH]; positivity
  obtain ⟨C_EH, hC_EH_pos, hEH_bd⟩ := Nat.hasPrimeDistributionLevel_iff.mp hlev A_EH hA_EH_pos
  have h8K_pos : 0 < (8 : ℝ) ^ K := pow_pos (by norm_num) K
  let C : ℝ := Real.sqrt (4 * (8 : ℝ) ^ K * C_EH)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun {R x} hR hx hWR ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hWR_le_x : ((W * R ^ 2 : ℕ) : ℝ) ≤ x :=
    hWR.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) hθ'_le).trans_eq (Real.rpow_one x))
  set S_M := sqfreeCoprimeFinset W (R ^ 2)
  let f : ℕ → ℝ := fun M ↦ ((M.divisors.card : ℝ) ^ 8) / Real.sqrt (((W * M).totient : ℝ))
  let g : ℕ → ℝ := fun M ↦ Real.sqrt (Nat.maxPrimeCountingModError x (W * M))
  have hstep1 := sum_selbergSupport_le_sum_sqfreeCoprimeFinset 4 W R
    (f := fun M ↦ Nat.maxPrimeCountingModError x (W * M))
    (fun M ↦ Nat.maxPrimeCountingModError_nonneg x (W * M))
  have hptwise : ∀ M ∈ S_M,
      ((M.divisors.card : ℝ) ^ 8) * Nat.maxPrimeCountingModError x (W * M) ≤
        Real.sqrt (4 * x) * (f M * g M) := fun M hM ↦ by
    rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, _, _⟩
    have hWM1 : 1 ≤ W * M := Nat.mul_pos hW hM1
    have hWM_le_x : ((W * M : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_left W hM_le)).trans hWR_le_x
    let φ_M : ℝ := ((W * M).totient : ℝ)
    let E_M : ℝ := Nat.maxPrimeCountingModError x (W * M)
    have htot_pos : 0 < φ_M := Nat.cast_pos.mpr (Nat.totient_pos.mpr hWM1)
    have hsqrt_tot_ne : Real.sqrt φ_M ≠ 0 := (Real.sqrt_pos.mpr htot_pos).ne'
    have hsqrt_triv : Real.sqrt (φ_M * E_M) ≤ Real.sqrt (4 * x) :=
      Real.sqrt_le_sqrt (totient_mul_maxPrimeCountingModError_le hWM1 (by linarith) hWM_le_x)
    have hsplit : ((M.divisors.card : ℝ) ^ 8) * E_M =
        Real.sqrt (φ_M * E_M) * (f M * g M) := by
      dsimp [f, g, φ_M, E_M]
      rw [Real.sqrt_mul htot_pos.le]
      calc ((M.divisors.card : ℝ) ^ 8) * Nat.maxPrimeCountingModError x (W * M)
          = (((M.divisors.card : ℝ) ^ 8) * (Real.sqrt φ_M / Real.sqrt φ_M)) *
              (Real.sqrt E_M * Real.sqrt E_M) := by
            rw [div_self hsqrt_tot_ne, mul_one,
              Real.mul_self_sqrt (Nat.maxPrimeCountingModError_nonneg x (W * M))]
        _ = Real.sqrt (((W * M).totient : ℝ)) * Real.sqrt (Nat.maxPrimeCountingModError x (W * M)) *
              (((M.divisors.card : ℝ) ^ 8) / Real.sqrt (((W * M).totient : ℝ)) *
                Real.sqrt (Nat.maxPrimeCountingModError x (W * M))) := by
            dsimp [φ_M, E_M]; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hsqrt_triv (by dsimp [f, g]; positivity)
  have hcs : ∑ M ∈ S_M, f M * g M ≤
      Real.sqrt ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) := by
    have hnn : 0 ≤ ∑ M ∈ S_M, f M * g M :=
      Finset.sum_nonneg fun M _ ↦ by dsimp [f, g]; positivity
    simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S_M f g)
  have hf_sum : ∑ M ∈ S_M, f M ^ 2 ≤ (8 : ℝ) ^ K * (Real.log x) ^ K := by
    have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
    have hsub : S_M ⊆ (Finset.Icc 1 (R ^ 2)).filter Squarefree := fun M hM ↦ by
      rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨h1, hle, hsq, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hsq⟩
    have hterm : ∀ M ∈ S_M, f M ^ 2 ≤ (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) :=
      fun M hM ↦ by
        rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, _, hM_sq, _⟩
        have hM_tot_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM1)
        have hWM_tot_ge : (M.totient : ℝ) ≤ ((W * M).totient : ℝ) := by
          exact_mod_cast (Nat.le_mul_of_pos_left M.totient (Nat.totient_pos.mpr hW)).trans
            (totient_mul_le W M)
        have hdiv_card : (M.divisors.card : ℝ) = (2 : ℝ) ^ M.primeFactors.card := by
          have h := pow_succ_card_primeFactors_eq_sum_divisors 1 hM_sq
          norm_num at h; exact h.symm
        have hnum_eq : (((M.divisors.card : ℝ) ^ 8) ^ 2) = (K : ℝ) ^ M.primeFactors.card := by
          rw [hdiv_card, ← pow_mul, ← pow_mul,
            show M.primeFactors.card * (8 * 2) = 16 * M.primeFactors.card by ring, pow_mul]
          dsimp [K]; norm_cast
        dsimp [f]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnum_eq]
        exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg K) _) hM_tot_pos hWM_tot_ge
    have hR2_le_x : ((R ^ 2 : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left (R ^ 2) hW)).trans hWR_le_x
    have hlog_R2 : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr hR2_ge1) hR2_le_x
    have hbase_nn : 0 ≤ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) := by
      have := Real.log_natCast_nonneg (R ^ 2); positivity
    calc ∑ M ∈ S_M, f M ^ 2
        ≤ ∑ M ∈ S_M, (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ M ∈ (Finset.Icc 1 (R ^ 2)).filter Squarefree,
            (K : ℝ) ^ M.primeFactors.card / (M.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            div_nonneg (pow_nonneg (Nat.cast_nonneg K) _) (Nat.cast_nonneg _)
      _ ≤ (4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ))) ^ K :=
          sum_Icc_squarefree_pow_card_primeFactors_div_totient_le K hR2_ge1
      _ ≤ (8 * Real.log x) ^ K := pow_le_pow_left₀ hbase_nn (by linarith) K
      _ = (8 : ℝ) ^ K * (Real.log x) ^ K := mul_pow 8 (Real.log x) K
  have hg_sum : ∑ M ∈ S_M, g M ^ 2 ≤ C_EH * x / (Real.log x) ^ A_EH := by
    have hsq : ∀ M ∈ S_M, g M ^ 2 = Nat.maxPrimeCountingModError x (W * M) := fun M _ ↦
      Real.sq_sqrt (Nat.maxPrimeCountingModError_nonneg x (W * M))
    have hinj : Set.InjOn (fun M : ℕ ↦ W * M) (S_M : Set ℕ) :=
      fun _ _ _ _ h ↦ mul_right_injective₀ (by omega : W ≠ 0) h
    have hWR_fl : W * R ^ 2 ≤ ⌊x ^ θ'⌋₊ := Nat.le_floor hWR
    have hsub : S_M.image (fun M : ℕ ↦ W * M) ⊆ Finset.Icc 1 ⌊x ^ θ'⌋₊ := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨M, hM, rfl⟩
      rcases mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, _, _⟩
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hW hM1, (Nat.mul_le_mul_left W hM_le).trans hWR_fl⟩
    rw [Finset.sum_congr rfl hsq,
      ← Finset.sum_image (f := fun q ↦ Nat.maxPrimeCountingModError x q) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      Nat.maxPrimeCountingModError_nonneg x _).trans (hEH_bd x (by linarith))
  have hA_EH_pow : (Real.log x) ^ A_EH = ((Real.log x) ^ A) ^ 2 * (Real.log x) ^ K := by
    have h2A : (Real.log x) ^ (2 * A) = ((Real.log x) ^ A) ^ 2 := by
      rw [show (2 : ℝ) * A = A * ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hlog_pos.le, Real.rpow_natCast]
    dsimp only [A_EH]; rw [Real.rpow_add hlog_pos, Real.rpow_natCast, h2A]
  have hlogK_ne : (Real.log x) ^ K ≠ 0 := (pow_pos hlog_pos K).ne'
  have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlog_pos A
  have hprod_le : (4 * x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) ≤
      (C * x / (Real.log x) ^ A) ^ 2 := by
    have hfg := mul_le_mul hf_sum hg_sum
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    calc (4 * x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2))
        ≤ (4 * x) * (((8 : ℝ) ^ K * (Real.log x) ^ K) * (C_EH * x / (Real.log x) ^ A_EH)) :=
          mul_le_mul_of_nonneg_left hfg (by positivity)
      _ = (4 * (8 : ℝ) ^ K * C_EH) * x ^ 2 / ((Real.log x) ^ A) ^ 2 := by
          rw [hA_EH_pow]; field_simp [hlogK_ne, hlogA_pos.ne']
      _ = (C * x / (Real.log x) ^ A) ^ 2 := by
          dsimp [C]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h2_8_eq : 2 * 4 = 8 := rfl
  rw [h2_8_eq] at hstep1
  refine hstep1.trans ?_
  calc ∑ M ∈ S_M, ((M.divisors.card : ℝ) ^ 8) * Nat.maxPrimeCountingModError x (W * M)
      ≤ ∑ M ∈ S_M, Real.sqrt (4 * x) * (f M * g M) := Finset.sum_le_sum hptwise
    _ = Real.sqrt (4 * x) * ∑ M ∈ S_M, f M * g M := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt (4 * x) * Real.sqrt ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((4 * x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt ((C * x / (Real.log x) ^ A) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = C * x / (Real.log x) ^ A := Real.sqrt_sq (by dsimp [C]; positivity)

end Nat
