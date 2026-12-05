module

public import PaperLib.NumberTheory.BoundedPrimeGaps.ElliottHalberstam
public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion
public import PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeightsCore1

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalTotient
import PaperLib.NumberTheory.BoundedPrimeGaps.PrimeCountingDistribution
import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import PaperLib.NumberTheory.CongruentPrimes.SelbergMatrix
import PaperLib.NumberTheory.CongruentPrimes.SquarefreeReciprocal
import PaperLib.NumberTheory.CongruentPrimes.WeightedThetaBombieri
import PaperLib.NumberTheory.Sieve.BombieriVinogradovLi
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Primorial
/-!
# Prime Distribution Bridge and Grid-Weighted Multidimensional Sieve

Analytic prime-distribution bridge and grid-weighted multidimensional Selberg sieve under
standard Lean axioms:
* `hasPrimeDistributionLevel_of_lt_half`: unconditional `Nat.HasPrimeDistributionLevel θ` for
  $\theta < 1 / 2$ via composite-modulus Bombieri–Vinogradov against $\mathrm{Li}(y) / \varphi(q)$.
* `exists_primeCounting_dyadic_sub_ge`: dyadic bound $\pi(2N)-\pi(N)\ge(1-\varepsilon)N/\log N$.
* `exists_sum_selbergSupport_maxPrimeCountingModError_le_dim`: $d$-dimensional cross-coprime
  Selberg progression error bound under `Nat.HasPrimeDistributionLevel θ` ($\theta \le 1$).
* `sieve_prime_clusters_of_grid_table`: grid-weighted Maynard–Tao sieve turning any symmetric
  grid table with ratio $> 2m/\theta'$ into $(m+1)$-prime clusters ($\theta' < \theta \le 1$).

## References
* J. Maynard, *Small gaps between primes*, Annals of Mathematics **181** (2015), no. 1, 383–413.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006.
-/

public section
namespace PaperLib.NumberTheory.Sieve.MaynardTaoFdn.DistributionBridge
open Filter Finset
/-! ### 1. Unconditional Distribution Level $\theta < 1 / 2$ and Dyadic Prime Counts -/
private lemma primeCountingMod_one_zero (x : ℝ) :
    Nat.primeCountingMod x 1 0 = Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting]; congr 1; ext p
  simp only [mem_filter, mem_Icc, Nat.mem_primesLE, Nat.cast_one, Int.modEq_one, and_true]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_lt.le, hle⟩, hp⟩⟩

private lemma maxPrimeCountingModError_le_li_add {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    Nat.maxPrimeCountingModError x q ≤
      Nat.maxPrimeCountingLiModError x q +
        (q.totient : ℝ)⁻¹ * Nat.maxPrimeCountingLiModError x 1 := by
  refine Nat.maxPrimeCountingModError_le (add_nonneg (Nat.maxPrimeCountingLiModError_nonneg x q)
      (mul_nonneg (by positivity) (Nat.maxPrimeCountingLiModError_nonneg x 1))) fun a ha ↦ ?_
  have h1 := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
    hx le_rfl hq (Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2)
  have h2 := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
    hx le_rfl le_rfl (a := 0) isCoprime_one_right
  rw [primeCountingMod_one_zero, Nat.totient_one, Nat.cast_one, div_one] at h2
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [show (Nat.primeCountingMod x q (a : ℤ) : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ) =
      ((Nat.primeCountingMod x q (a : ℤ) : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)) -
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x) / (q.totient : ℝ) by
      field_simp [hphi_pos.ne']; ring]
  exact (abs_sub _ _).trans (add_le_add h1 (by rw [abs_div, abs_of_pos hphi_pos, div_eq_inv_mul]
                                               exact mul_le_mul_of_nonneg_left h2 (by positivity)))

private lemma exists_log_rpow_le_rpow (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (Real.log x) ^ B ≤ x ^ δ := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp <|
    ((isLittleO_log_rpow_rpow_atTop B hδ).tendsto_div_nhds_zero.eventually
      (Metric.ball_mem_nhds 0 zero_lt_one)).mono fun x hx ↦ by rwa [Real.dist_eq, sub_zero] at hx
  refine ⟨max 3 M, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left 3 M).trans hx
  have hxd_pos : 0 < x ^ δ := Real.rpow_pos_of_pos (by linarith) δ
  have hlt := hM x ((le_max_right 3 M).trans hx)
  rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B) hxd_pos)] at hlt
  exact (div_le_one hxd_pos).mp hlt.le

/-- **Unconditional level of distribution $\theta < 1 / 2$**: every exponent $\theta < 1 / 2$ is
an unconditional prime distribution level under standard Lean axioms. -/
theorem hasPrimeDistributionLevel_of_lt_half {θ : ℝ} (hθ : θ < 1 / 2) :
    Nat.HasPrimeDistributionLevel θ := by
  by_cases hθ0 : θ ≤ 0
  · exact Nat.hasPrimeDistributionLevel_of_nonpos hθ0
  push Not at hθ0; rw [Nat.hasPrimeDistributionLevel_iff]; intro A hA
  obtain ⟨B, _, C₁, hC₁_pos, hBV⟩ :=
    Nat.exists_sum_Icc_maxPrimeCountingLiModError_le (A + 1) (by positivity)
  obtain ⟨x₀, hx₀3, hx₀_bd⟩ := exists_log_rpow_le_rpow B (by linarith : 0 < 1 / 2 - θ)
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos (by linarith)
  refine ⟨max (9 * C₁) (4 * x₀ * (Real.log x₀) ^ A),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlog_pos A
  set Q : ℕ := ⌊x ^ θ⌋₊; have hQ_le_real : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (by positivity)
  have hQ_le_x : (Q : ℝ) ≤ x := hQ_le_real.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : θ ≤ 1)).trans_eq
      (Real.rpow_one x))
  by_cases hx_hi : x₀ ≤ x
  · have hx3 : 3 ≤ x := hx₀3.trans hx_hi
    have hlog1 : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le hx_pos).mpr (Real.exp_one_lt_three.le.trans hx3)
    have hQ_ge1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow (by linarith) hθ0.le)
    have hBV_Q := hBV x hx3 Q (hQ_le_real.trans (by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B), Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left (hx₀_bd x hx_hi) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hx_pos]; ring_nf)))
    have htot_sum : ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 8 * Real.log x := by
      rw [show ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ = Nat.reciprocalTotientSum Q by
        rw [Nat.reciprocalTotientSum_def]; exact sum_congr rfl fun _ _ ↦ (one_div _).symm]
      linarith [Nat.reciprocalTotientSum_le hQ_ge1,
        Real.log_le_log (Nat.cast_pos.mpr hQ_ge1) hQ_le_x]
    have hlog_pow : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
    have hmain : ∑ q ∈ Icc 1 Q, Nat.maxPrimeCountingModError x q ≤
        9 * C₁ * x / (Real.log x) ^ A := by
      have := ((sum_le_sum fun q hq ↦ maxPrimeCountingModError_le_li_add hx2
        (mem_Icc.mp hq).1).trans_eq (by rw [sum_add_distrib, ← sum_mul])).trans
        (add_le_add hBV_Q (mul_le_mul htot_sum ((single_le_sum
          (fun q _ ↦ Nat.maxPrimeCountingLiModError_nonneg x q)
          (mem_Icc.mpr ⟨le_rfl, hQ_ge1⟩)).trans hBV_Q)
          (Nat.maxPrimeCountingLiModError_nonneg x 1) (by positivity)))
      have h1 : C₁ * x / (Real.log x) ^ (A + 1) ≤ C₁ * x / (Real.log x) ^ A := by
        rw [hlog_pow, ← div_div]; exact div_le_self (by positivity) hlog1
      linarith [show (8 * Real.log x) * (C₁ * x / (Real.log x) ^ (A + 1)) =
          8 * C₁ * x / (Real.log x) ^ A by rw [hlog_pow]; field_simp [hlog_pos.ne'],
        show C₁ * x / (Real.log x) ^ A + 8 * C₁ * x / (Real.log x) ^ A =
          9 * C₁ * x / (Real.log x) ^ A by ring]
    exact hmain.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) hlogA_pos.le)
  · push Not at hx_hi
    exact (((show ∑ q ∈ Icc 1 Q, Nat.maxPrimeCountingModError x q ≤ (Q : ℝ) * (4 * x) from
      (sum_le_sum (g := fun _ ↦ 4 * x) fun q hq ↦ by
        rcases mem_Icc.mp hq with ⟨hq1, hqQ⟩
        have : (1 : ℝ) ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1)
        have := Nat.totient_mul_maxPrimeCountingModError_le hq1 hx2
          ((Nat.cast_le.mpr hqQ).trans hQ_le_x)
        have := Nat.maxPrimeCountingModError_nonneg x q; nlinarith).trans_eq (by simp)).trans
      ((le_div_iff₀ hlogA_pos).mpr ((mul_le_mul (mul_le_mul_of_nonneg_right
        (hQ_le_x.trans hx_hi.le) (by positivity)) (Real.rpow_le_rpow hlog_pos.le
          (Real.log_le_log hx_pos hx_hi.le) hA.le) hlogA_pos.le (by positivity)).trans_eq
        (by ring)))).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le) hlogA_pos.le))

private lemma logIntegral_two_mul_sub_ge {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) / Real.log ((2 * N : ℕ) : ℝ) ≤
      TauCeti.Real.logIntegral ((2 * N : ℕ) : ℝ) - TauCeti.Real.logIntegral (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N : (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Set.uIcc (2 : ℝ) ((2 * N : ℕ) : ℝ)) :=
    ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact ne_of_gt (by linarith [ht.1])) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact (Real.log_pos (by linarith [ht.1])).ne'
  have hint₂ := (hcont.mono (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hN2 h2N))
    ).intervalIntegrable (μ := MeasureTheory.volume)
  rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.mono (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hN2 h2N))).intervalIntegrable
      hint₂, add_sub_cancel_left]
  have hmono := intervalIntegral.integral_mono_on h2N
    (intervalIntegrable_const (c := (Real.log ((2 * N : ℕ) : ℝ))⁻¹)) hint₂ fun t ht ↦
      inv_anti₀ (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (show (N : ℝ) / Real.log ((2 * N : ℕ) : ℝ) = (((2 * N : ℕ) : ℝ) - (N : ℝ)) *
    (Real.log ((2 * N : ℕ) : ℝ))⁻¹ by push_cast; rw [div_eq_mul_inv]; ring).trans_le hmono

/-- **Dyadic prime-counting lower bound**: for every $\varepsilon > 0$, there exists $N_0 \ge 3$
such that for all $N \ge N_0$, $(1 - \varepsilon) N / \log N \le \pi(2N) - \pi(N)$. -/
theorem exists_primeCounting_dyadic_sub_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1 - ε) * ((N : ℝ) / Real.log (N : ℝ)) ≤
        (Nat.primeCounting (2 * N) : ℝ) - (Nat.primeCounting N : ℝ) := by
  obtain ⟨B, _, C, hC_pos, hBV⟩ := Nat.exists_sum_Icc_maxPrimeCountingLiModError_le 2 (by norm_num)
  obtain ⟨z₁, hz₁3, hz₁_bd⟩ := exists_log_rpow_le_rpow B (by norm_num : (0 : ℝ) < 1 / 2)
  have hli_err : ∀ z : ℝ, z₁ ≤ z →
      |(Nat.primeCounting ⌊z⌋₊ : ℝ) - TauCeti.Real.logIntegral z| ≤ C * z / (Real.log z) ^ 2 := by
    intro z hz
    have hsum := hBV z (hz₁3.trans hz) 1 (by
      rw [Nat.cast_one, one_le_div (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B),
        Real.sqrt_eq_rpow]; exact hz₁_bd z hz)
    simp only [Icc_self, sum_singleton] at hsum
    have hpt := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
      (by linarith : (2 : ℝ) ≤ z) le_rfl le_rfl (a := 0) isCoprime_one_right
    rw [primeCountingMod_one_zero, Nat.totient_one, Nat.cast_one, div_one] at hpt
    exact hpt.trans (by simpa [Real.rpow_two] using hsum)
  let M_exp : ℝ := Real.exp ((Real.log 2 + 3 * C) / ε)
  refine ⟨max 3 (max ⌈z₁⌉₊ ⌈M_exp⌉₊), le_max_left _ _, fun N hN ↦ ?_⟩
  have hNz₁ : z₁ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈z₁⌉₊ ≤ N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega); set lN := Real.log (N : ℝ)
  have hlN_pos : 0 < lN := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2N_eq : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + lN := by
    push_cast; exact Real.log_mul (by norm_num) hN_pos.ne'
  have herr_N := hli_err (N : ℝ) hNz₁
  have herr_2N := (hli_err ((2 * N : ℕ) : ℝ) (hNz₁.trans (by push_cast; linarith))).trans
    ((show C * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ 2 =
        2 * C * (N : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ 2 by push_cast; ring).trans_le
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hlN_pos 2)
        (pow_le_pow_left₀ hlN_pos.le (by linarith) 2)))
  rw [Nat.floor_natCast] at herr_N herr_2N
  have hmain_sub : (N : ℝ) / Real.log ((2 * N : ℕ) : ℝ) - 3 * C * (N : ℝ) / lN ^ 2 ≤
      (Nat.primeCounting (2 * N) : ℝ) - (Nat.primeCounting N : ℝ) := by
    have := (abs_le.mp herr_2N).1; have := (abs_le.mp herr_N).2
    linarith [logIntegral_two_mul_sub_ge (by omega : 2 ≤ N),
      show 2 * C * (N : ℝ) / lN ^ 2 + C * (N : ℝ) / lN ^ 2 = 3 * C * (N : ℝ) / lN ^ 2 by ring]
  have hfrac_ge :
      (1 - Real.log 2 / lN) * ((N : ℝ) / lN) ≤ (N : ℝ) / Real.log ((2 * N : ℕ) : ℝ) := by
    rw [hlog2N_eq]; have hd : 0 < Real.log 2 + lN := by linarith
    linarith [show (N : ℝ) / (Real.log 2 + lN) - (1 - Real.log 2 / lN) * ((N : ℝ) / lN) =
        (N : ℝ) * (Real.log 2) ^ 2 / (lN ^ 2 * (Real.log 2 + lN)) by
      field_simp [hlN_pos.ne', hd.ne']; ring,
      show 0 ≤ (N : ℝ) * (Real.log 2) ^ 2 / (lN ^ 2 * (Real.log 2 + lN)) by positivity]
  have heps : (Real.log 2 + 3 * C) / lN ≤ ε := (div_le_iff₀ hlN_pos).mpr
    (((div_le_iff₀ hε).mp ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈M_exp⌉₊ ≤ N)))))).trans_eq
      (mul_comm _ _))
  exact (show (1 - ε) * ((N : ℝ) / lN) ≤ (1 - (Real.log 2 + 3 * C) / lN) * ((N : ℝ) / lN) from
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (by
      linarith [show (1 - (Real.log 2 + 3 * C) / lN) * ((N : ℝ) / lN) =
        (1 - Real.log 2 / lN) * ((N : ℝ) / lN) - 3 * C * (N : ℝ) / lN ^ 2 by
        field_simp [hlN_pos.ne']; ring])

/-! ### 2. Arbitrary-Dimension Cross-Coprime Selberg Error Bound -/

private noncomputable def crossSum (k W R : ℕ) (F : (Fin k → ℕ) → (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ v₁ ∈ Nat.selbergSupportFinset k W R, ∑ v₂ ∈ Nat.selbergSupportFinset k W R,
    if ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then F v₁ v₂ else 0

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)]
  intro p; rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p)

private lemma prod_lcm_mem_sqfreeCoprimeFinset {d W R : ℕ} {v₁' v₂' : Fin d → ℕ}
    (hv₁ : v₁' ∈ Nat.selbergSupportFinset d W R) (hv₂ : v₂' ∈ Nat.selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) ∈ Nat.sqfreeCoprimeFinset W (R ^ 2) := by
  rcases Nat.mem_selbergSupportFinset_iff.mp hv₁ with ⟨hlt₁, hsq₁, hcopW₁⟩
  rcases Nat.mem_selbergSupportFinset_iff.mp hv₂ with ⟨hlt₂, hsq₂, hcopW₂⟩
  have hsp₁ := (MultidimSelbergWeights.squarefree_prod_iff v₁').mp hsq₁
  have hsp₂ := (MultidimSelbergWeights.squarefree_prod_iff v₂').mp hsq₂
  have hM_sq : Squarefree (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)) :=
    (MultidimSelbergWeights.squarefree_prod_iff _).mpr
      ⟨fun i ↦ squarefree_lcm (hsp₁.1 i) (hsp₂.1 i), fun i₁ i₂ hne ↦
        ((((hsp₁.2 hne).mul_right (hcross i₁ i₂ hne)).mul_left
          (((hcross i₂ i₁ hne.symm).symm).mul_right (hsp₂.2 hne))).coprime_dvd_left
            (Nat.lcm_dvd_mul _ _)).coprime_dvd_right (Nat.lcm_dvd_mul _ _)⟩
  exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨Nat.pos_of_ne_zero hM_sq.ne_zero,
    (prod_le_prod fun i _ ↦ Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (hsp₁.1 i).ne_zero)
      (Nat.pos_of_ne_zero (hsp₂.1 i).ne_zero)) (Nat.lcm_dvd_mul _ _)).trans
      (by rw [prod_mul_distrib, sq]; exact Nat.mul_le_mul hlt₁.le hlt₂.le), hM_sq,
    (Nat.coprime_prod_right_iff.mpr fun i _ ↦
      (((hcopW₁.coprime_dvd_left (dvd_prod_of_mem v₁' (mem_univ i))).mul_left
        (hcopW₂.coprime_dvd_left (dvd_prod_of_mem v₂' (mem_univ i)))).coprime_dvd_left
          (Nat.lcm_dvd_mul _ _)).symm).symm⟩

private lemma sum_selbergSupport_le_sum_sqfreeCoprimeFinset (d W R : ℕ) {f : ℕ → ℝ}
    (hf : ∀ M, 0 ≤ f M) :
    crossSum d W R (fun v₁' v₂' ↦ f (∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))) ≤
      ∑ M ∈ Nat.sqfreeCoprimeFinset W (R ^ 2), ((M.divisors.card : ℝ) ^ (2 * d)) * f M := by
  set S := Nat.selbergSupportFinset d W R
  set P := (S ×ˢ S).filter (fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (p.1 i₁).Coprime (p.2 i₂))
  let lcmProd : (Fin d → ℕ) × (Fin d → ℕ) → ℕ := fun p ↦ ∏ i : Fin d, Nat.lcm (p.1 i) (p.2 i)
  unfold crossSum; rw [← sum_product', ← sum_filter, ← sum_fiberwise_of_maps_to
    (t := Nat.sqfreeCoprimeFinset W (R ^ 2)) (fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hp_p, hc⟩
      exact prod_lcm_mem_sqfreeCoprimeFinset (mem_product.mp hp_p).1 (mem_product.mp hp_p).2 hc)
    (fun p ↦ f (lcmProd p))]
  refine sum_le_sum fun M hM ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ f M) fun p hp ↦ by dsimp [lcmProd]; rw [(mem_filter.mp hp).2],
    sum_const, nsmul_eq_mul]
  have hM0 : M ≠ 0 := (Nat.mem_sqfreeCoprimeFinset_iff.mp hM).2.2.1.ne_zero
  let D_pi := Fintype.piFinset (fun _ : Fin d ↦ M.divisors)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (t := D_pi ×ˢ D_pi) fun p hp ↦
      by rcases mem_filter.mp hp with ⟨_, rfl⟩
         exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr
            ⟨(Nat.dvd_lcm_left _ _).trans (dvd_prod_of_mem _ (mem_univ i)), hM0⟩,
          Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr
            ⟨(Nat.dvd_lcm_right _ _).trans (dvd_prod_of_mem _ (mem_univ i)), hM0⟩⟩).trans_eq (by
      simp [D_pi, card_product, Fintype.card_piFinset, ← _root_.pow_add, two_mul])) (hf M)

/-- **Arbitrary-dimension cross-coprime progression error bound**: if
`Nat.HasPrimeDistributionLevel θ` holds with $\theta \le 1$, then for every $d \ge 1$, $W \ge 1$,
and $A > 0$, there exists $C > 0$ such that whenever $R \ge 2$, $x \ge 4$, and
$W R^2 \le x^\theta$, the $d$-dimensional cross-coprime Selberg support sum of
`Nat.maxPrimeCountingModError` is bounded by $C x / (\log x)^A$. -/
theorem exists_sum_selbergSupport_maxPrimeCountingModError_le_dim
    {d W : ℕ} (hd : 1 ≤ d) (hW : 1 ≤ W) {θ : ℝ} (hθ_le : θ ≤ 1)
    (hlev : Nat.HasPrimeDistributionLevel θ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ} {x : ℝ}, 2 ≤ R → 4 ≤ x →
      ((W * R ^ 2 : ℕ) : ℝ) ≤ x ^ θ →
      (∑ v₁' ∈ Nat.selbergSupportFinset d W R,
        ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Nat.maxPrimeCountingModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C * x / (Real.log x) ^ A := by
  let _ := hd; let K : ℕ := 2 ^ (4 * d); let A_EH : ℝ := 2 * A + (K : ℝ)
  obtain ⟨C_EH, hC_EH_pos, hEH_bd⟩ := Nat.hasPrimeDistributionLevel_iff.mp hlev A_EH (by positivity)
  let C : ℝ := Real.sqrt (4 * (8 : ℝ) ^ K * C_EH)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), fun {R x} hR hx hWR ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hWR_le_x : ((W * R ^ 2 : ℕ) : ℝ) ≤ x :=
    hWR.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_le).trans_eq (Real.rpow_one x))
  set S_M := Nat.sqfreeCoprimeFinset W (R ^ 2)
  let f : ℕ → ℝ := fun M ↦ ((M.divisors.card : ℝ) ^ (2 * d)) / Real.sqrt (((W * M).totient : ℝ))
  let g : ℕ → ℝ := fun M ↦ Real.sqrt (Nat.maxPrimeCountingModError x (W * M))
  have hptwise : ∀ M ∈ S_M,
      ((M.divisors.card : ℝ) ^ (2 * d)) * Nat.maxPrimeCountingModError x (W * M) ≤
        Real.sqrt (4 * x) * (f M * g M) := fun M hM ↦ by
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, _, _⟩
    have hWM1 : 1 ≤ W * M := Nat.mul_pos hW hM1
    have htot_pos : (0 : ℝ) < ((W * M).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hWM1)
    rw [show ((M.divisors.card : ℝ) ^ (2 * d)) * Nat.maxPrimeCountingModError x (W * M) =
        Real.sqrt (((W * M).totient : ℝ) * Nat.maxPrimeCountingModError x (W * M)) * (f M * g M)
      by dsimp [f, g]; rw [Real.sqrt_mul htot_pos.le]; field_simp [(Real.sqrt_pos.mpr htot_pos).ne']
         rw [Real.sq_sqrt (Nat.maxPrimeCountingModError_nonneg x (W * M))]]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (Nat.totient_mul_maxPrimeCountingModError_le hWM1 (by linarith)
        ((Nat.cast_le.mpr (Nat.mul_le_mul_left W hM_le)).trans hWR_le_x)))
      (by dsimp [f, g]; positivity)
  have hf_sum : ∑ M ∈ S_M, f M ^ 2 ≤ (8 : ℝ) ^ K * (Real.log x) ^ K := by
    have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
    have hlog_R2 : Real.log ((R ^ 2 : ℕ) : ℝ) ≤ Real.log x := Real.log_le_log
      (Nat.cast_pos.mpr hR2_ge1)
      ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left (R ^ 2) hW)).trans hWR_le_x)
    exact (((sum_le_sum fun M hM ↦ by
        rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, _, hM_sq, _⟩
        have hdiv : M.divisors.card = 2 ^ M.primeFactors.card := by
          rw [Nat.card_divisors hM_sq.ne_zero, prod_congr rfl (g := fun _ ↦ 2) fun p hp ↦ by
            have := (Nat.squarefree_iff_factorization_le_one hM_sq.ne_zero).mp hM_sq p
            have := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp)
              hM_sq.ne_zero).mp (Nat.dvd_of_mem_primeFactors hp); omega, prod_const]
        dsimp [f]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          show (((M.divisors.card : ℝ) ^ (2 * d)) ^ 2) = (K : ℝ) ^ M.primeFactors.card by
            rw [show (M.divisors.card : ℝ) = (2 : ℝ) ^ M.primeFactors.card by exact_mod_cast hdiv,
              ← pow_mul, ← pow_mul, show M.primeFactors.card * (2 * d * 2) =
                (4 * d) * M.primeFactors.card by ring, pow_mul]; dsimp [K]; norm_cast]
        exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg K) _)
          (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM1)) (by
            exact_mod_cast (Nat.le_mul_of_pos_left M.totient (Nat.totient_pos.mpr hW)).trans
              (Nat.totient_mul_le W M))).trans (sum_le_sum_of_subset_of_nonneg
      (t := (Icc 1 (R ^ 2)).filter Squarefree) (fun M hM ↦ by
        rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨h1, hle, hsq, _⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hle⟩, hsq⟩) fun _ _ _ ↦ by positivity)).trans
      (Nat.sum_Icc_squarefree_pow_card_primeFactors_div_totient_le K hR2_ge1)).trans
      ((pow_le_pow_left₀ (by have := Real.log_natCast_nonneg (R ^ 2); positivity)
        (by linarith) K).trans_eq (mul_pow 8 (Real.log x) K))
  have hg_sum : ∑ M ∈ S_M, g M ^ 2 ≤ C_EH * x / (Real.log x) ^ A_EH := by
    rw [sum_congr rfl fun M _ ↦ Real.sq_sqrt (Nat.maxPrimeCountingModError_nonneg x (W * M)),
      ← sum_image (f := fun q ↦ Nat.maxPrimeCountingModError x q)
        (fun _ _ _ _ h ↦ mul_right_injective₀ (by omega : W ≠ 0) h)]
    exact (sum_le_sum_of_subset_of_nonneg (t := Icc 1 ⌊x ^ θ⌋₊) (fun q hq ↦ by
      rcases mem_image.mp hq with ⟨M, hM, rfl⟩
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp hM with ⟨hM1, hM_le, _, _⟩
      exact mem_Icc.mpr ⟨Nat.mul_pos hW hM1,
        (Nat.mul_le_mul_left W hM_le).trans (Nat.le_floor hWR)⟩) fun _ _ _ ↦
      Nat.maxPrimeCountingModError_nonneg x _).trans (hEH_bd x (by linarith))
  have hprod_le : (4 * x) * ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) ≤
      (C * x / (Real.log x) ^ A) ^ 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hf_sum hg_sum
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) (by positivity)).trans_eq (by
        rw [show (Real.log x) ^ A_EH = ((Real.log x) ^ A) ^ 2 * (Real.log x) ^ K by
          dsimp only [A_EH]; rw [Real.rpow_add hlog_pos, Real.rpow_natCast,
            show (2 : ℝ) * A = A * ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul hlog_pos.le, Real.rpow_natCast]]
        dsimp [C]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [(pow_pos hlog_pos K).ne', (Real.rpow_pos_of_pos hlog_pos A).ne'])
  refine (sum_selbergSupport_le_sum_sqfreeCoprimeFinset d W R
    (fun M ↦ Nat.maxPrimeCountingModError_nonneg x (W * M))).trans ?_
  have hcs : ∑ M ∈ S_M, f M * g M ≤ Real.sqrt ((∑ M ∈ S_M, f M ^ 2) * (∑ M ∈ S_M, g M ^ 2)) := by
    have hnn : 0 ≤ ∑ M ∈ S_M, f M * g M := sum_nonneg fun M _ ↦ by dsimp [f, g]; positivity
    simpa [Real.sqrt_sq hnn] using Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq S_M f g)
  exact ((sum_le_sum hptwise).trans_eq (mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)).trans
      ((Real.sqrt_mul (by positivity) _).symm.trans_le
        ((Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by dsimp [C]; positivity)))))

/-! ### 3. Logarithmic Grid Selberg Weights and Diagonal Form Bounds -/

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have := sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := sum_nonneg fun x _ ↦ hf x; linarith

private noncomputable def logGridIdx (A R u : ℕ) : ℕ :=
  ⌊(A : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌋₊

private noncomputable def gridSelbergWeight (d W R A : ℕ) (c : (Fin (d + 1) → ℕ) → ℝ)
    (u : Fin (d + 1) → ℕ) : ℝ :=
  if u ∈ Nat.selbergSupportFinset (d + 1) W R then c (fun i ↦ logGridIdx A R (u i)) else 0

private noncomputable def gridUnsqWeight (d W R A : ℕ) (c : (Fin (d + 1) → ℕ) → ℝ)
    (u : Fin (d + 1) → ℕ) : ℝ :=
  if u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ Nat.sqfreeCoprimeFinset W R) then
    c (fun i ↦ logGridIdx A R (u i)) else 0

private lemma prod_lt_of_grid_sum_le {k A R : ℕ} (hA : 1 ≤ A) (hR : 2 ≤ R) {u : Fin k → ℕ}
    (hu : ∀ i, 1 ≤ u i) (hsum : ∑ i : Fin k, (logGridIdx A R (u i) + 1) ≤ A) :
    (∏ i : Fin k, u i) < R := by
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_lt : (A : ℝ) * (∑ i : Fin k, Real.log (u i : ℝ)) / Real.log (R : ℝ) < (A : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [univ_eq_empty, sum_empty, mul_zero, zero_div]; exact hA_pos
    · have h1 := sum_lt_sum_of_nonempty (⟨⟨0, hk⟩, mem_univ _⟩ : univ.Nonempty) fun i _ ↦
        (by push_cast; exact Nat.lt_floor_add_one _ :
          (A : ℝ) * Real.log (u i : ℝ) / Real.log (R : ℝ) < ((logGridIdx A R (u i) + 1 : ℕ) : ℝ))
      rw [← sum_div, ← mul_sum] at h1; exact h1.trans_le (by exact_mod_cast hsum)
  have hlog_prod : Real.log ((∏ i : Fin k, u i : ℕ) : ℝ) < Real.log (R : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (by have := hu i; omega)]
    have := (div_lt_iff₀ hlogR_pos).mp hsum_lt; nlinarith
  exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr (prod_pos fun i _ ↦ hu i))
    (by exact_mod_cast (by omega : 0 < R))).mp hlog_prod

private lemma gridSelbergWeight_insertNth {d W R A : ℕ} {c : (Fin (d + 1) → ℕ) → ℝ}
    (hc_symm : ∀ σ : Equiv.Perm (Fin (d + 1)), ∀ a, c (a ∘ σ) = c a)
    (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ) :
    gridSelbergWeight d W R A c (j.insertNth r₀ u') =
      gridSelbergWeight d W R A c (Fin.snoc u' r₀) := by
  let σ : Equiv.Perm (Fin (d + 1)) :=
    { toFun := j.insertNth (Fin.last d) Fin.castSucc, invFun := Fin.snoc j.succAbove j
      left_inv := fun x ↦ j.succAboveCases (by simp) (fun i ↦ by simp) x
      right_inv := fun x ↦ Fin.lastCases (by simp) (fun i ↦ by simp) x }
  have hcomp : j.insertNth r₀ u' = Fin.snoc u' r₀ ∘ σ := by
    ext x; refine j.succAboveCases ?_ (fun i ↦ ?_) x <;> simp [σ, Function.comp]
  have hmem : j.insertNth r₀ u' ∈ Nat.selbergSupportFinset (d + 1) W R ↔
      Fin.snoc u' r₀ ∈ Nat.selbergSupportFinset (d + 1) W R := by
    simp only [Nat.mem_selbergSupportFinset_iff, show ∏ i, j.insertNth r₀ u' i =
      ∏ i, Fin.snoc u' r₀ i from hcomp ▸ Equiv.prod_comp σ (Fin.snoc u' r₀)]
  unfold gridSelbergWeight; by_cases hm : Fin.snoc u' r₀ ∈ Nat.selbergSupportFinset (d + 1) W R
  · rw [ite_eq_left (hmem.mpr hm), ite_eq_left hm,
      show (fun i ↦ logGridIdx A R ((j.insertNth r₀ u' : Fin (d + 1) → ℕ) i)) =
        (fun i ↦ logGridIdx A R ((Fin.snoc u' r₀ : Fin (d + 1) → ℕ) i)) ∘ σ by rw [hcomp]; rfl,
      hc_symm σ]
  · rw [ite_eq_right (mt hmem.mp hm), ite_eq_right hm]

private lemma gridSelbergWeight_eq_unsq_of_sqfree {d W R A : ℕ} (hA : 1 ≤ A) (hR : 2 ≤ R)
    {c : (Fin (d + 1) → ℕ) → ℝ}
    (hc_supp : ∀ a, ¬ (∑ i : Fin (d + 1), (a i + 1) ≤ A) → c a = 0) {u : Fin (d + 1) → ℕ}
    (hu : u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ Nat.sqfreeCoprimeFinset W R))
    (hsq : Squarefree (∏ i : Fin (d + 1), u i)) :
    gridSelbergWeight d W R A c u = gridUnsqWeight d W R A c u := by
  unfold gridSelbergWeight gridUnsqWeight; rw [ite_eq_left hu]
  by_cases hsum : ∑ i : Fin (d + 1), (logGridIdx A R (u i) + 1) ≤ A
  · have hu_i : ∀ i, 1 ≤ u i ∧ (u i).Coprime W := fun i ↦
      let hi := Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu i); ⟨hi.1, hi.2.2.2⟩
    rw [ite_eq_left (Nat.mem_selbergSupportFinset_iff.mpr
      ⟨prod_lt_of_grid_sum_le hA hR (fun i ↦ (hu_i i).1) hsum, hsq,
       (Nat.coprime_prod_right_iff.mpr fun i _ ↦ (hu_i i).2.symm).symm⟩)]
  · rw [hc_supp _ hsum, ite_self]

private noncomputable def cellMass (W R A a : ℕ) : ℝ :=
  ∑ u ∈ (Nat.sqfreeCoprimeFinset W R).filter (fun u ↦ logGridIdx A R u = a), (u.totient : ℝ)⁻¹

private lemma abs_cellMass_sub_le {W R A a : ℕ} (hA : 1 ≤ A) (hR : 2 ≤ R) (ha : a < A)
    {K_W : ℝ} (hKW : ∀ x : ℝ, 1 ≤ x →
      |Nat.sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W) :
    |cellMass W R A a - ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (A : ℝ)| ≤
      2 * K_W + 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  let x₁ : ℝ := (R : ℝ) ^ ((a : ℝ) / (A : ℝ)); let x₂ : ℝ := (R : ℝ) ^ (((a : ℝ) + 1) / (A : ℝ))
  have hx₁_ge1 : 1 ≤ x₁ := Real.one_le_rpow hR1 (by positivity)
  have hx₂_ge1 : 1 ≤ x₂ := Real.one_le_rpow hR1 (by positivity)
  have hx₁_le_x₂ : x₁ ≤ x₂ :=
    Real.rpow_le_rpow_of_exponent_le hR1 (div_le_div_of_nonneg_right (by linarith) hA_pos.le)
  have hx₂_le_R : x₂ ≤ (R : ℝ) := (Real.rpow_le_rpow_of_exponent_le hR1
    ((div_le_one hA_pos).mpr (by exact_mod_cast (by omega : a + 1 ≤ A)))).trans_eq (Real.rpow_one _)
  set S₁ := Nat.sqfreeCoprimeFinset W ⌊x₁⌋₊; set S₂ := Nat.sqfreeCoprimeFinset W ⌊x₂⌋₊
  set Cell := (Nat.sqfreeCoprimeFinset W R).filter (fun u ↦ logGridIdx A R u = a)
  have hidx_iff : ∀ u : ℕ, 1 ≤ u → (logGridIdx A R u = a ↔ x₁ ≤ (u : ℝ) ∧ (u : ℝ) < x₂) :=
    fun u hu1 ↦ by
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
      have : 0 ≤ Real.log (u : ℝ) := Real.log_natCast_nonneg u
      rw [logGridIdx, Nat.floor_eq_iff (by positivity)]; refine and_congr ?_ ?_
      · rw [le_div_iff₀ hlogR_pos, ← Real.log_le_log_iff (by linarith) hu_pos,
          Real.log_rpow hR_pos, div_mul_eq_mul_div, div_le_iff₀ hA_pos]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · rw [div_lt_iff₀ hlogR_pos, ← Real.log_lt_log_iff hu_pos (by linarith),
          Real.log_rpow hR_pos, div_mul_eq_mul_div, lt_div_iff₀ hA_pos]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsub_bd : |cellMass W R A a - (Nat.sqfreeTotientSum W x₂ - Nat.sqfreeTotientSum W x₁)| ≤
      1 := by
    have hsub_one : ∀ A₁ A₂ : Finset ℕ, ∀ m : ℕ, A₁ \ A₂ ⊆ {m} →
        ∑ u ∈ A₁, (u.totient : ℝ)⁻¹ ≤ (∑ u ∈ A₂, (u.totient : ℝ)⁻¹) + 1 := fun A₁ A₂ m hm ↦ by
      have hm1 : (m.totient : ℝ)⁻¹ ≤ 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | hmp
        · simp
        · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hmp))
      linarith [(sum_le_sum_of_subset_of_nonneg (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹)
          (fun x hx ↦ (em (x ∈ A₂)).elim (mem_union_left _) fun h ↦ mem_union_right _
            (mem_sdiff.mpr ⟨hx, h⟩)) (fun _ _ _ ↦ by positivity)).trans
          (finset_sum_union_le A₂ (A₁ \ A₂) fun _ ↦ by positivity),
        (sum_le_sum_of_subset_of_nonneg (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹) hm
          (fun _ _ _ ↦ by positivity)).trans_eq (sum_singleton _ _)]
    rw [cellMass, show Nat.sqfreeTotientSum W x₂ - Nat.sqfreeTotientSum W x₁ =
        ∑ u ∈ S₂ \ S₁, (u.totient : ℝ)⁻¹ by
      rw [Nat.sqfreeTotientSum_def, Nat.sqfreeTotientSum_def,
        ← sum_sdiff (Nat.sqfreeCoprimeFinset_mono (Nat.floor_mono hx₁_le_x₂))]; ring, abs_le]
    have hd₂ : (S₂ \ S₁) \ Cell ⊆ {⌊x₂⌋₊} := fun u hu ↦ by
      rcases mem_sdiff.mp hu with ⟨huD, huNotC⟩; rcases mem_sdiff.mp huD with ⟨huS₂, huNotS₁⟩
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp huS₂ with ⟨hu1, hle₂, hsq, hcop⟩
      have huR : u ∈ Nat.sqfreeCoprimeFinset W R := Nat.mem_sqfreeCoprimeFinset_iff.mpr
        ⟨hu1, hle₂.trans ((Nat.floor_mono hx₂_le_R).trans_eq (Nat.floor_natCast R)), hsq, hcop⟩
      have hgt₁ : ⌊x₁⌋₊ < u := by
        by_contra hle
        exact huNotS₁ (Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨hu1, by omega, hsq, hcop⟩)
      have heq : (u : ℝ) = x₂ := le_antisymm
        ((Nat.cast_le.mpr hle₂).trans (Nat.floor_le (by linarith)))
        (not_lt.mp fun hlt ↦ huNotC (mem_filter.mpr ⟨huR, (hidx_iff u hu1).mpr
          ⟨((Nat.lt_floor_add_one x₁).trans_le (by exact_mod_cast hgt₁)).le, hlt⟩⟩))
      exact mem_singleton.mpr (by rw [← heq, Nat.floor_natCast])
    have hd₁ : Cell \ (S₂ \ S₁) ⊆ {⌊x₁⌋₊} := fun u hu ↦ by
      rcases mem_sdiff.mp hu with ⟨huC, huNot⟩; rcases mem_filter.mp huC with ⟨huS, hidx⟩
      rcases Nat.mem_sqfreeCoprimeFinset_iff.mp huS with ⟨hu1, _, hsq, hcop⟩
      rcases (hidx_iff u hu1).mp hidx with ⟨hge, hlt⟩; have huS₁ : u ∈ S₁ := by
        by_contra h; exact huNot (mem_sdiff.mpr ⟨Nat.mem_sqfreeCoprimeFinset_iff.mpr
          ⟨hu1, Nat.le_floor hlt.le, hsq, hcop⟩, h⟩)
      exact mem_singleton.mpr
        (le_antisymm (Nat.mem_sqfreeCoprimeFinset_iff.mp huS₁).2.1 (Nat.floor_le_of_le hge))
    exact ⟨by linarith [hsub_one (S₂ \ S₁) Cell ⌊x₂⌋₊ hd₂],
      by linarith [hsub_one Cell (S₂ \ S₁) ⌊x₁⌋₊ hd₁]⟩
  have htri : |(Nat.sqfreeTotientSum W x₂ - Nat.sqfreeTotientSum W x₁) -
      ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (A : ℝ)| ≤ 2 * K_W := by
    rw [show ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (A : ℝ) =
        (W.totient : ℝ) / (W : ℝ) * Real.log x₂ - (W.totient : ℝ) / (W : ℝ) * Real.log x₁ by
      rw [Real.log_rpow hR_pos, Real.log_rpow hR_pos]; field_simp [hA_pos.ne']; ring,
      show (Nat.sqfreeTotientSum W x₂ - Nat.sqfreeTotientSum W x₁) -
        ((W.totient : ℝ) / (W : ℝ) * Real.log x₂ - (W.totient : ℝ) / (W : ℝ) * Real.log x₁) =
        (Nat.sqfreeTotientSum W x₂ - (W.totient : ℝ) / (W : ℝ) * Real.log x₂) -
        (Nat.sqfreeTotientSum W x₁ - (W.totient : ℝ) / (W : ℝ) * Real.log x₁) by ring]
    exact (abs_sub _ _).trans (by linarith [hKW x₁ hx₁_ge1, hKW x₂ hx₂_ge1])
  exact (show _ = |(cellMass W R A a - (Nat.sqfreeTotientSum W x₂ - Nat.sqfreeTotientSum W x₁)) +
    ((Nat.sqfreeTotientSum W x₂ - Nat.sqfreeTotientSum W x₁) -
      ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (A : ℝ))| by ring_nf).trans_le
    ((abs_add_le _ _).trans (by linarith))

private lemma sum_sqfreeCoprimeFinset_dvd_inv_totient_le {W R p : ℕ} (hp : p.Prime) :
    (∑ u ∈ (Nat.sqfreeCoprimeFinset W R).filter (p ∣ ·), (u.totient : ℝ)⁻¹) ≤
      (p.totient : ℝ)⁻¹ * Nat.sqfreeTotientSum W (R : ℝ) := by
  set S := Nat.sqfreeCoprimeFinset W R; set Sp := S.filter (p ∣ ·)
  rw [sum_congr rfl fun u hu ↦ by
      rcases mem_filter.mp hu with ⟨huS, hdvd⟩; have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
      have hsq := (Nat.mem_sqfreeCoprimeFinset_iff.mp huS).2.2.1
      rw [show u.totient = (u / p).totient * p.totient by
        conv_lhs => rw [← hmul]
        exact Nat.totient_mul (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1,
        Nat.cast_mul, mul_inv, mul_comm],
    ← mul_sum, ← sum_image (f := fun a : ℕ ↦ (a.totient : ℝ)⁻¹) (fun a ha b hb hab ↦ by
      rw [← Nat.div_mul_cancel (mem_filter.mp ha).2, ← Nat.div_mul_cancel (mem_filter.mp hb).2,
        hab]),
    ← show ∑ a ∈ S, (a.totient : ℝ)⁻¹ = Nat.sqfreeTotientSum W (R : ℝ) by
      rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
    rcases mem_image.mp ha with ⟨u, hu, rfl⟩; rcases mem_filter.mp hu with ⟨huS, hdvd⟩
    rcases Nat.mem_sqfreeCoprimeFinset_iff.mp huS with ⟨hu1, huR, hsq, hcop⟩
    have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
    exact Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hp.pos,
      (Nat.div_le_self u p).trans huR, (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.1,
      (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcop)).1⟩) fun _ _ _ ↦ by positivity)
    (by positivity)

private lemma sum_not_squarefree_prod_inv_totient_le_dim {k B₀ W R : ℕ} (hk : 2 ≤ k) (hB₀ : 3 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ u ∈ (Fintype.piFinset (fun _ : Fin k ↦ Nat.sqfreeCoprimeFinset W R)).filter
        (fun u ↦ ¬ Squarefree (∏ i : Fin k, u i)),
      (∏ i : Fin k, ((u i).totient : ℝ))⁻¹) ≤
      (2 * (k : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k := by
  let _ := hk; set S := Nat.sqfreeCoprimeFinset W R; set Ω := Fintype.piFinset (fun _ : Fin k ↦ S)
  set PS := (S.erase 1).filter Nat.Prime
  set pairs := (univ : Finset (Fin k × Fin k)).filter (fun q ↦ q.1 ≠ q.2)
  have hf_nn : ∀ u : Fin k → ℕ, 0 ≤ (∏ i : Fin k, ((u i).totient : ℝ))⁻¹ := fun _ ↦
    inv_nonneg.mpr (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hsub : Ω.filter (fun u ↦ ¬ Squarefree (∏ i : Fin k, u i)) ⊆
      pairs.biUnion (fun q ↦ PS.biUnion (fun p ↦ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2))) := by
    intro u hu; rcases mem_filter.mp hu with ⟨huΩ, hnot⟩
    have hnot_pair : ¬ Pairwise (fun i₁ i₂ : Fin k ↦ (u i₁).Coprime (u i₂)) := fun hp ↦
      hnot ((MultidimSelbergWeights.squarefree_prod_iff u).mpr
        ⟨fun i ↦ (Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp huΩ i)).2.2.1, hp⟩)
    unfold Pairwise at hnot_pair; push Not at hnot_pair
    rcases hnot_pair with ⟨i₁, i₂, hne, hnot_cop⟩
    obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot_cop
    have hi₁ := Nat.mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp huΩ i₁)
    exact mem_biUnion.mpr ⟨(i₁, i₂), mem_filter.mpr ⟨mem_univ _, hne⟩,
      mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_erase.mpr ⟨hp.ne_one,
        Nat.mem_sqfreeCoprimeFinset_iff.mpr ⟨hp.one_lt.le, (Nat.le_of_dvd hi₁.1 hp₁).trans hi₁.2.1,
          hp.squarefree, hi₁.2.2.2.coprime_dvd_left hp₁⟩⟩, hp⟩, mem_filter.mpr ⟨huΩ, hp₁, hp₂⟩⟩⟩
  have hpair_bd : ∀ q ∈ pairs, ∀ p ∈ PS,
      (∑ u ∈ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2), (∏ i : Fin k, ((u i).totient : ℝ))⁻¹) ≤
        ((p.totient : ℝ)⁻¹) ^ 2 * (Nat.sqfreeTotientSum W (R : ℝ)) ^ k := fun q hq p hp ↦ by
    have hne : q.1 ≠ q.2 := (mem_filter.mp hq).2
    rw [show Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2) = Fintype.piFinset
        (fun i : Fin k ↦ if i = q.1 ∨ i = q.2 then S.filter (p ∣ ·) else S) by
      ext u; simp only [Ω, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨hu, h1, h2⟩ i ↦ by
          split_ifs with hi
          · rcases hi with rfl | rfl <;> exact mem_filter.mpr ⟨hu _, ‹_›⟩
          · exact hu i, fun h ↦ ⟨fun i ↦ by
            have hi := h i; split_ifs at hi <;> [exact (mem_filter.mp hi).1; exact hi],
            by have h1 := h q.1; simp only [true_or, ↓reduceIte, mem_filter] at h1; exact h1.2,
            by have h2 := h q.2; simp only [or_true, ↓reduceIte, mem_filter] at h2; exact h2.2⟩⟩]
    simp_rw [← prod_inv_distrib]
    rw [← prod_univ_sum (f := fun (_ : Fin k) (a : ℕ) ↦ (a.totient : ℝ)⁻¹)]
    have hdvd := sum_sqfreeCoprimeFinset_dvd_inv_totient_le (W := W) (R := R) (mem_filter.mp hp).2
    refine (prod_le_prod₀ (g := fun i ↦ (if i = q.1 ∨ i = q.2 then (p.totient : ℝ)⁻¹ else 1) *
        Nat.sqfreeTotientSum W (R : ℝ)) (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun i _ ↦ by
      split_ifs <;>
        [exact hdvd; rw [one_mul, Nat.sqfreeTotientSum_def, Nat.floor_natCast]]).trans_eq ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]; congr 1
    rw [← mul_prod_erase univ _ (mem_univ q.1),
      ← mul_prod_erase (univ.erase q.1) _ (mem_erase.mpr ⟨hne.symm, mem_univ q.2⟩),
      prod_eq_one fun i hi ↦ by
        rcases mem_erase.mp hi with ⟨h2, h1⟩; simp [(mem_erase.mp h1).1, h2]]; simp [sq]
  have hbi_le : ∀ {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β)
      {f : β → ℝ}, (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
    intro α β _ s t f hf; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [biUnion_insert, sum_insert has]
      exact (finset_sum_union_le _ _ hf).trans (add_le_add le_rfl ih)
  exact ((sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hf_nn u).trans
    ((hbi_le pairs _ hf_nn).trans (sum_le_sum fun _ _ ↦ hbi_le PS _ hf_nn))).trans <|
      ((sum_le_sum fun q hq ↦ (sum_le_sum fun p hp ↦ hpair_bd q hq p hp).trans_eq
        (sum_mul _ _ _).symm).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_assoc])).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul (show (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 by
            have h1 := card_filter_le (univ : Finset (Fin k × Fin k)) (fun q ↦ q.1 ≠ q.2)
            simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h1
            exact_mod_cast h1.trans_eq (sq k).symm)
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans
            (Nat.sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le hB₀ hW_primes))
          (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
          (pow_nonneg (Nat.sqfreeTotientSum_nonneg W _) k)).trans_eq (by ring)

private lemma piFinset_filter_idx {k : ℕ} (S : Finset ℕ) (idx : ℕ → ℕ)
    (T : Finset (Fin k → ℕ)) {a : Fin k → ℕ} (ha : a ∈ T) :
    ((Fintype.piFinset (fun _ : Fin k ↦ S)).filter (fun u ↦ (fun i ↦ idx (u i)) ∈ T)).filter
        (fun u ↦ (fun i ↦ idx (u i)) = a) =
      Fintype.piFinset (fun i : Fin k ↦ S.filter (fun x ↦ idx x = a i)) := by
  ext u; simp only [mem_filter, Fintype.mem_piFinset]
  exact ⟨fun ⟨⟨hu, _⟩, hgu⟩ i ↦ ⟨hu i, congr_fun hgu i⟩,
    fun h ↦ ⟨⟨fun i ↦ (h i).1, (funext fun i ↦ (h i).2).symm ▸ ha⟩, funext fun i ↦ (h i).2⟩⟩

private lemma grid_D_le {d W R A : ℕ} {c : (Fin (d + 1) → ℕ) → ℝ}
    (hc_supp : ∀ a, ¬ (∑ i : Fin (d + 1), (a i + 1) ≤ A) → c a = 0)
    {M_hi : ℝ} (hM_hi : ∀ a ∈ range A, cellMass W R A a ≤ M_hi) :
    (∑ u ∈ Fintype.piFinset (fun _ : Fin (d + 1) ↦ Nat.sqfreeCoprimeFinset W R),
      (gridSelbergWeight d W R A c u) ^ 2 / ∏ i : Fin (d + 1), ((u i).totient : ℝ)) ≤
      M_hi ^ (d + 1) * ∑ a ∈ (Fintype.piFinset (fun _ : Fin (d + 1) ↦ range A)).filter
          (fun a ↦ ∑ i : Fin (d + 1), (a i + 1) ≤ A), (c a) ^ 2 := by
  set S := Nat.sqfreeCoprimeFinset W R; set Ω := Fintype.piFinset (fun _ : Fin (d + 1) ↦ S)
  set Simp := (Fintype.piFinset (fun _ : Fin (d + 1) ↦ range A)).filter
    (fun a ↦ ∑ i : Fin (d + 1), (a i + 1) ≤ A)
  let g (u : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ := fun i ↦ logGridIdx A R (u i)
  refine (show ∑ u ∈ Ω, (gridSelbergWeight d W R A c u) ^ 2 / ∏ i, ((u i).totient : ℝ) ≤
      ∑ u ∈ Ω.filter (fun u ↦ g u ∈ Simp), (c (g u)) ^ 2 / ∏ i, ((u i).totient : ℝ) by
    rw [sum_filter]; refine sum_le_sum fun u _ ↦ ?_
    by_cases hmem : g u ∈ Simp
    · rw [ite_eq_left hmem]
      refine div_le_div_of_nonneg_right ?_ (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      unfold gridSelbergWeight; split_ifs <;> [exact le_rfl; simpa using sq_nonneg (c (g u))]
    · rw [ite_eq_right hmem]
      have hc0 : c (g u) = 0 := hc_supp _ fun hsum ↦ hmem <| mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr (by
          have := single_le_sum (f := fun j ↦ g u j + 1) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
          omega), hsum⟩
      have hw0 : gridSelbergWeight d W R A c u = 0 := by
        unfold gridSelbergWeight; split_ifs <;> [exact hc0; rfl]
      rw [hw0]; simp).trans ?_
  rw [← sum_fiberwise_of_maps_to (fun u hu ↦ (mem_filter.mp hu).2), mul_sum]
  refine sum_le_sum fun a ha ↦ ?_
  rw [sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2, div_eq_mul_inv, ← prod_inv_distrib],
    ← mul_sum, piFinset_filter_idx S (logGridIdx A R) Simp ha,
    ← prod_univ_sum (f := fun (_ : Fin (d + 1)) (x : ℕ) ↦ (x.totient : ℝ)⁻¹),
    mul_comm (M_hi ^ (d + 1))]
  exact mul_le_mul_of_nonneg_left ((prod_le_prod₀ (fun i _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    (fun i _ ↦ hM_hi (a i) (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i))).trans_eq
    (by simp)) (sq_nonneg _)

private lemma grid_N_diag_ge {d B₀ W R A : ℕ} (hd : 1 ≤ d) (hA : 1 ≤ A) (hR : 2 ≤ R)
    (hB₀ : 3 ≤ B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {c : (Fin (d + 1) → ℕ) → ℝ} (hc_bounds : ∀ a, 0 ≤ c a ∧ c a ≤ 1)
    (hc_supp : ∀ a, ¬ (∑ i : Fin (d + 1), (a i + 1) ≤ A) → c a = 0)
    {M_lo : ℝ} (hM_nn : 0 ≤ M_lo) (hM_lo : ∀ a ∈ range A, M_lo ≤ cellMass W R A a) :
    M_lo ^ (d + 2) * (∑ a' ∈ Fintype.piFinset (fun _ : Fin d ↦ range A),
          (∑ r₀ ∈ range A, c (Fin.snoc a' r₀)) ^ 2) -
      (4 * ((d + 1 : ℕ) : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) * (Nat.sqfreeTotientSum W (R : ℝ)) ^ (d + 2) ≤
      ∑ u' ∈ Fintype.piFinset (fun _ : Fin d ↦ Nat.sqfreeCoprimeFinset W R),
        (1 / ∏ i : Fin d, ((u' i).totient : ℝ)) * (∑ r₀ ∈ Nat.sqfreeCoprimeFinset W R,
            gridSelbergWeight d W R A c (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 := by
  set S := Nat.sqfreeCoprimeFinset W R; set Ωd := Fintype.piFinset (fun _ : Fin d ↦ S)
  set Ωk := Fintype.piFinset (fun _ : Fin (d + 1) ↦ S)
  set Gd := Fintype.piFinset (fun _ : Fin d ↦ range A); set S_W := Nat.sqfreeTotientSum W (R : ℝ)
  let g' (u' : Fin d → ℕ) : Fin d → ℕ := fun i ↦ logGridIdx A R (u' i)
  let invφ (u' : Fin d → ℕ) : ℝ := 1 / ∏ i : Fin d, ((u' i).totient : ℝ)
  let X (u' : Fin d → ℕ) := ∑ r₀ ∈ S, gridUnsqWeight d W R A c (Fin.snoc u' r₀) / (r₀.totient : ℝ)
  let Z (u' : Fin d → ℕ) :=
    ∑ r₀ ∈ S, gridSelbergWeight d W R A c (Fin.snoc u' r₀) / (r₀.totient : ℝ)
  have hsnoc_mem : ∀ u' ∈ Ωd, ∀ r₀ ∈ S, (Fin.snoc u' r₀ : Fin (d + 1) → ℕ) ∈ Ωk :=
    fun u' hu' r₀ hr₀ ↦ Fintype.mem_piFinset.mpr fun i ↦ Fin.lastCases (by simpa using hr₀)
      (fun j ↦ by simpa using Fintype.mem_piFinset.mp hu' j) i
  have hN_unsq_ge : M_lo ^ (d + 2) * (∑ a' ∈ Gd, (∑ r₀ ∈ range A, c (Fin.snoc a' r₀)) ^ 2) ≤
      ∑ u' ∈ Ωd, invφ u' * (X u') ^ 2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun u' ↦ g' u' ∈ Gd) Ωd)
      fun _ _ _ ↦ by dsimp [invφ]; positivity)
    rw [← sum_fiberwise_of_maps_to (fun u' hu' ↦ (mem_filter.mp hu').2), mul_sum]
    refine sum_le_sum fun a' ha' ↦ ?_
    have hX_ge : ∀ u' ∈ (Ωd.filter (fun u' ↦ g' u' ∈ Gd)).filter (fun u' ↦ g' u' = a'),
        M_lo * (∑ r ∈ range A, c (Fin.snoc a' r)) ≤ X u' := fun u' hu' ↦ by
      rcases mem_filter.mp hu' with ⟨hu'f, hgu'⟩
      set Sr := S.filter (fun r₀ ↦ logGridIdx A R r₀ ∈ range A)
      have hX_sub : ∑ r₀ ∈ Sr, c (Fin.snoc a' (logGridIdx A R r₀)) / (r₀.totient : ℝ) ≤ X u' :=
        (sum_congr rfl fun r₀ hr₀ ↦ by
          have hidx : (fun i ↦ logGridIdx A R ((Fin.snoc u' r₀ : Fin (d + 1) → ℕ) i)) =
              Fin.snoc a' (logGridIdx A R r₀) := by
            ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [← hgu', g']
          unfold gridUnsqWeight
          rw [ite_eq_left (hsnoc_mem u' (mem_filter.mp hu'f).1 r₀ (mem_filter.mp hr₀).1),
            hidx]).trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r₀ _ _ ↦ by
              unfold gridUnsqWeight
              split_ifs <;> [exact div_nonneg (hc_bounds _).1 (Nat.cast_nonneg _); simp])
      refine le_trans ?_ hX_sub
      rw [← sum_fiberwise_of_maps_to (fun r₀ hr₀ ↦ (mem_filter.mp hr₀).2), mul_sum]
      refine sum_le_sum fun r hr ↦ ?_
      rw [sum_congr rfl fun r₀ hr₀ ↦ by rw [(mem_filter.mp hr₀).2, div_eq_mul_inv], ← mul_sum,
        show Sr.filter (fun r₀ ↦ logGridIdx A R r₀ = r) = S.filter (fun r₀ ↦ logGridIdx A R r₀ = r)
          by ext r₀; simp only [Sr, mem_filter]
             exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hr⟩, h2⟩⟩,
        mul_comm M_lo]
      exact mul_le_mul_of_nonneg_left (hM_lo r hr) (hc_bounds _).1
    refine le_trans ?_ (sum_le_sum fun u' hu' ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hM_nn (sum_nonneg fun _ _ ↦ (hc_bounds _).1)) (hX_ge u' hu') 2)
      (by dsimp [invφ]; positivity))
    rw [← sum_mul]; have hprod_ge : M_lo ^ d ≤
        ∑ u' ∈ (Ωd.filter (fun u' ↦ g' u' ∈ Gd)).filter (fun u' ↦ g' u' = a'), invφ u' := by
      rw [piFinset_filter_idx S (logGridIdx A R) Gd ha']; dsimp [invφ]
      simp_rw [one_div, ← prod_inv_distrib]
      rw [← prod_univ_sum (f := fun (_ : Fin d) (x : ℕ) ↦ (x.totient : ℝ)⁻¹)]
      exact (show M_lo ^ d = ∏ _i : Fin d, M_lo by simp).trans_le
        (prod_le_prod₀ (fun _ _ ↦ hM_nn) fun i _ ↦ hM_lo (a' i) (Fintype.mem_piFinset.mp ha' i))
    exact (show M_lo ^ (d + 2) * (∑ r₀ ∈ range A, c (Fin.snoc a' r₀)) ^ 2 =
        M_lo ^ d * (M_lo * ∑ r₀ ∈ range A, c (Fin.snoc a' r₀)) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _))
  have hdiff_le : ∑ u' ∈ Ωd, invφ u' * ((X u') ^ 2 - (Z u') ^ 2) ≤
      (4 * ((d + 1 : ℕ) : ℝ) ^ 2 / ((B₀ : ℝ) - 1)) * S_W ^ (d + 2) := by
    have hpt_diff : ∀ u' ∈ Ωd, (X u') ^ 2 - (Z u') ^ 2 ≤ 2 * S_W *
        ∑ r₀ ∈ S.filter (fun r₀ ↦ ¬ Squarefree (∏ i : Fin (d + 1), (Fin.snoc u' r₀) i)),
          (r₀.totient : ℝ)⁻¹ := fun u' hu' ↦ by
      have hZ_nn : 0 ≤ Z u' := sum_nonneg fun r₀ _ ↦ by
        unfold gridSelbergWeight
        split_ifs <;> [exact div_nonneg (hc_bounds _).1 (Nat.cast_nonneg _); simp]
      have hX_le : X u' ≤ S_W := by
        rw [show S_W = ∑ r₀ ∈ S, (r₀.totient : ℝ)⁻¹ by
          dsimp [S_W]; rw [Nat.sqfreeTotientSum_def, Nat.floor_natCast]]
        refine sum_le_sum fun r₀ _ ↦ by
          rw [div_eq_mul_inv]; unfold gridUnsqWeight
          split_ifs <;> [exact (mul_le_mul_of_nonneg_right (hc_bounds _).2 (by positivity)).trans_eq
            (one_mul _); (rw [zero_mul]; positivity)]
      have hXZ_eq : X u' - Z u' = ∑ r₀ ∈ S, (gridUnsqWeight d W R A c (Fin.snoc u' r₀) -
            gridSelbergWeight d W R A c (Fin.snoc u' r₀)) / (r₀.totient : ℝ) := by
        change (∑ r₀ ∈ S, _) - (∑ r₀ ∈ S, _) = _
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ (sub_div _ _ _).symm
      have hXZ_nn : 0 ≤ X u' - Z u' := hXZ_eq ▸ sum_nonneg fun r₀ hr₀ ↦ div_nonneg (sub_nonneg.mpr
        (by unfold gridSelbergWeight gridUnsqWeight; rw [ite_eq_left (hsnoc_mem u' hu' r₀ hr₀)]
            split_ifs <;> [exact le_rfl; exact (hc_bounds _).1])) (Nat.cast_nonneg _)
      have hXZ_le : X u' - Z u' ≤
          ∑ r₀ ∈ S.filter (fun r₀ ↦ ¬ Squarefree (∏ i : Fin (d + 1), (Fin.snoc u' r₀) i)),
            (r₀.totient : ℝ)⁻¹ := by
        rw [hXZ_eq, sum_filter]; refine sum_le_sum fun r₀ hr₀ ↦ ?_
        by_cases hsq : Squarefree (∏ i : Fin (d + 1), (Fin.snoc u' r₀) i)
        · rw [ite_eq_right (not_not.mpr hsq),
            gridSelbergWeight_eq_unsq_of_sqfree hA hR hc_supp (hsnoc_mem u' hu' r₀ hr₀) hsq,
            sub_self, zero_div]
        · rw [ite_eq_left hsq]
          let b := fun i ↦ logGridIdx A R ((Fin.snoc u' r₀ : Fin (d + 1) → ℕ) i)
          simpa [one_div] using div_le_div_of_nonneg_right
            (show gridUnsqWeight d W R A c (Fin.snoc u' r₀) -
                gridSelbergWeight d W R A c (Fin.snoc u' r₀) ≤ 1 by
              unfold gridUnsqWeight gridSelbergWeight
              split_ifs <;> linarith [(hc_bounds b).1, (hc_bounds b).2]) (Nat.cast_nonneg _)
      exact (show (X u') ^ 2 - (Z u') ^ 2 = (X u' + Z u') * (X u' - Z u') by ring).trans_le <|
        (mul_le_mul_of_nonneg_right (by linarith) hXZ_nn).trans (mul_le_mul_of_nonneg_left hXZ_le
          (mul_nonneg zero_le_two (Nat.sqfreeTotientSum_nonneg W _)))
    have hsnoc_sum : ∑ u' ∈ Ωd, invφ u' *
          ∑ r₀ ∈ S.filter (fun r₀ ↦ ¬ Squarefree (∏ i : Fin (d + 1), (Fin.snoc u' r₀) i)),
            (r₀.totient : ℝ)⁻¹ =
        ∑ u ∈ Ωk.filter (fun u ↦ ¬ Squarefree (∏ i : Fin (d + 1), u i)),
          (∏ i : Fin (d + 1), ((u i).totient : ℝ))⁻¹ := by
      simp_rw [sum_filter, mul_sum, ← sum_product']
      refine sum_bij (fun p _ ↦ Fin.snoc p.1 p.2)
        (fun p hp ↦ hsnoc_mem p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
        (fun p₁ _ p₂ _ heq ↦ Prod.ext (funext fun i ↦ by simpa using congr_fun heq i.castSucc)
          (by simpa using congr_fun heq (Fin.last d)))
        (fun u hu ↦ ⟨(Fin.init u, u (Fin.last d)), mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hu j.castSucc,
           Fintype.mem_piFinset.mp hu (Fin.last d)⟩, Fin.snoc_init_self u⟩) fun p _ ↦ by
        split_ifs
        · simp
        · dsimp [invφ]; rw [one_div, ← mul_inv, Fin.prod_univ_castSucc (f := fun i : Fin (d + 1) ↦
            (((Fin.snoc p.1 p.2 : Fin (d + 1) → ℕ) i).totient : ℝ))]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
    refine (show _ ≤ 2 * S_W * ∑ u ∈ Ωk.filter (fun u ↦ ¬ Squarefree (∏ i : Fin (d + 1), u i)),
        (∏ i : Fin (d + 1), ((u i).totient : ℝ))⁻¹ by
      rw [← hsnoc_sum, mul_sum]; refine sum_le_sum fun u' hu' ↦ ?_
      have hnn : 0 ≤ invφ u' := by dsimp [invφ]; positivity
      linarith [mul_le_mul_of_nonneg_left (hpt_diff u' hu') hnn]).trans ((mul_le_mul_of_nonneg_left
        (sum_not_squarefree_prod_inv_totient_le_dim (by omega) hB₀ hW_primes)
        (mul_nonneg zero_le_two (Nat.sqfreeTotientSum_nonneg W _))).trans_eq
          (by rw [pow_succ]; ring))
  linarith [show (∑ u' ∈ Ωd, invφ u' * (X u') ^ 2) - (∑ u' ∈ Ωd, invφ u' * (Z u') ^ 2) =
      ∑ u' ∈ Ωd, invφ u' * ((X u') ^ 2 - (Z u') ^ 2) by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]

/-! ### 4. Arbitrary-Dimension Progression Sieve Assembly -/

private def apWindow (K₁ K₂ W ν₀ : ℕ) : Finset ℕ :=
  (Ico (K₁ + 1) (K₂ + 1)).filter (fun n ↦ n ≡ ν₀ [MOD W])

private noncomputable def tupleSieveWeight (d W R : ℕ) (y : (Fin (d + 1) → ℕ) → ℝ)
    (h : Fin (d + 1) → ℕ) (n : ℕ) : ℝ :=
  (∑ v ∈ Nat.selbergSupportFinset (d + 1) W R,
    if ∀ i : Fin (d + 1), v i ∣ n + h i then Nat.selbergTupleLambda W R y v else 0) ^ 2

private lemma prod_lcm_pos {k W R : ℕ} {v₁ v₂ : Fin k → ℕ}
    (hv₁ : v₁ ∈ Nat.selbergSupportFinset k W R) (hv₂ : v₂ ∈ Nat.selbergSupportFinset k W R) :
    0 < ∏ i : Fin k, Nat.lcm (v₁ i) (v₂ i) :=
  prod_pos fun i _ ↦ Nat.lcm_pos
    (Nat.pos_of_ne_zero ((Nat.mem_selbergSupportFinset_iff.mp hv₁).2.1.squarefree_of_dvd
      (dvd_prod_of_mem v₁ (mem_univ i))).ne_zero)
    (Nat.pos_of_ne_zero ((Nat.mem_selbergSupportFinset_iff.mp hv₂).2.1.squarefree_of_dvd
      (dvd_prod_of_mem v₂ (mem_univ i))).ne_zero)

private lemma totient_mul_prod_lcm_of_crossCoprime {d W R : ℕ} {v₁' v₂' : Fin d → ℕ}
    (hv₁' : v₁' ∈ Nat.selbergSupportFinset d W R) (hv₂' : v₂' ∈ Nat.selbergSupportFinset d W R)
    (hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)) :
    (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)).totient =
      W.totient * ∏ i : Fin d, (Nat.lcm (v₁' i) (v₂' i)).totient := by
  rcases Nat.mem_sqfreeCoprimeFinset_iff.mp (prod_lcm_mem_sqfreeCoprimeFinset hv₁' hv₂' hcross)
    with ⟨_, _, hsq, hcop⟩
  rw [Nat.totient_mul hcop.symm]; congr 1
  have hpair := ((MultidimSelbergWeights.squarefree_prod_iff
    (fun i ↦ Nat.lcm (v₁' i) (v₂' i))).mp hsq).2
  classical
  exact Finset.induction_on (s := (univ : Finset (Fin d))) (by simp) fun a s has ih ↦ by
    rw [prod_insert has, prod_insert has, Nat.totient_mul
      (Nat.coprime_prod_right_iff.mpr fun b hb ↦ hpair (fun h ↦ has (by rwa [h]))), ih]

private lemma sum_sq_ite_eq {ι α : Type*} (T : Finset α) (S : Finset ι)
    (P : α → ι → Prop) [∀ a i, Decidable (P a i)] (f : ι → ℝ) :
    (∑ a ∈ T, (∑ v ∈ S, if P a v then f v else 0) ^ 2) =
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, f v₁ * f v₂ * (((T.filter (fun a ↦ P a v₁ ∧ P a v₂)).card : ℕ) : ℝ) := by
  simp_rw [show ∀ a : α, (∑ v ∈ S, if P a v then f v else 0) ^ 2 =
      ∑ v₁ ∈ S, ∑ v₂ ∈ S, if P a v₁ ∧ P a v₂ then f v₁ * f v₂ else 0 from fun a ↦ by
    rw [sq, sum_mul_sum]; refine sum_congr rfl fun v₁ _ ↦ sum_congr rfl fun v₂ _ ↦ ?_
    by_cases h1 : P a v₁ <;> by_cases h2 : P a v₂ <;> simp [h1, h2]]
  rw [sum_comm]; refine sum_congr rfl fun v₁ _ ↦ ?_; rw [sum_comm]
  refine sum_congr rfl fun v₂ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_tupleSieveWeight_le {d K₁ K₂ B₀ W R ν₀ : ℕ} (hW : 1 ≤ W)
    (hK : K₁ ≤ K₂) (hR1 : 1 ≤ R) {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h)
    (h_lt : ∀ i, h i < B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) :
    (∑ n ∈ apWindow K₁ K₂ W ν₀, tupleSieveWeight d W R y h n) ≤
      (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) * crossSum (d + 1) W R (fun v₁ v₂ ↦
        Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ /
          ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)) +
      2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
        (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2 := by
  set S_sup := Nat.selbergSupportFinset (d + 1) W R
  refine le_trans ?_ (add_le_add le_rfl
    (show 2 * (∑ v ∈ S_sup, |Nat.selbergTupleLambda W R y v|) ^ 2 ≤ _ from
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _)
        ((sum_le_sum fun v _ ↦ Nat.abs_selbergTupleLambda_le (by omega) hR1 hy_abs v).trans
          (by rw [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.card_selbergSupportFinset_le (d + 1) W hR1)
                (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _))) 2) zero_le_two))
  rw [show ∑ n ∈ apWindow K₁ K₂ W ν₀, tupleSieveWeight d W R y h n =
      ∑ v₁ ∈ S_sup, ∑ v₂ ∈ S_sup,
        Nat.selbergTupleLambda W R y v₁ * Nat.selbergTupleLambda W R y v₂ *
          ((((apWindow K₁ K₂ W ν₀).filter
            (fun n ↦ (∀ i, v₁ i ∣ n + h i) ∧ (∀ i, v₂ i ∣ n + h i))).card : ℕ) : ℝ) from
    sum_sq_ite_eq _ _ _ _]; unfold crossSum
  rw [sq, sum_mul_sum]; simp_rw [mul_sum]; rw [← sum_add_distrib]
  refine sum_le_sum fun v₁ hv₁ ↦ ?_; rw [← sum_add_distrib]; refine sum_le_sum fun v₂ hv₂ ↦ ?_
  set lam₁ := Nat.selbergTupleLambda W R y v₁; set lam₂ := Nat.selbergTupleLambda W R y v₂
  by_cases hcross : ∀ i₁ i₂ : Fin (d + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂)
  · obtain ⟨c, _, hc_iff, _⟩ :=
      Nat.exists_crossCoprime_crt_residue (ν₀ := ν₀) hW h_inj h_lt hW_primes hv₁ hv₂ hcross
    set M := ∏ i : Fin (d + 1), Nat.lcm (v₁ i) (v₂ i); rw [show (apWindow K₁ K₂ W ν₀).filter
          (fun n ↦ (∀ i, v₁ i ∣ n + h i) ∧ (∀ i, v₂ i ∣ n + h i)) =
        (Ico (K₁ + 1) (K₂ + 1)).filter (fun n ↦ n ≡ c [MOD W * M]) by
      ext n; simp only [apWindow, mem_filter, and_assoc, ← forall_and]
      exact and_congr_right fun _ ↦ hc_iff n, ite_eq_left hcross]
    have habs := Nat.abs_card_Ico_modEq_sub_le (K₁ + 1) (K₂ + 1) c
      (Nat.mul_pos hW (prod_lcm_pos hv₁ hv₂)) (by omega)
    rw [show (K₂ + 1) - (K₁ + 1) = K₂ - K₁ by omega] at habs
    set cnt : ℝ := ((((Ico (K₁ + 1) (K₂ + 1)).filter (fun n ↦ n ≡ c [MOD W * M])).card : ℕ) : ℝ)
    set δ_c : ℝ := cnt - (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) / (M : ℝ)
    have hprod_err : lam₁ * lam₂ * δ_c ≤ 2 * (|lam₁| * |lam₂|) := (le_abs_self _).trans
      (by rw [abs_mul, abs_mul, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (by dsimp [δ_c, cnt, M]; convert habs using 2; push_cast; ring) (by positivity))
    change lam₁ * lam₂ * cnt ≤ _
    linarith [show lam₁ * lam₂ * cnt = (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) *
        (lam₁ * lam₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)) + lam₁ * lam₂ * δ_c by
      have : cnt = (((K₂ - K₁ : ℕ) : ℝ) / (W : ℝ)) / (M : ℝ) + δ_c := by dsimp [δ_c]; ring
      rw [this, mul_add, show (M : ℝ) = ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ) by
        dsimp [M]; push_cast; rfl]; ring]
  · rw [show (apWindow K₁ K₂ W ν₀).filter
        (fun n ↦ (∀ i, v₁ i ∣ n + h i) ∧ (∀ i, v₂ i ∣ n + h i)) = ∅ by
      rw [eq_empty_iff_forall_notMem]; intro n hn; rcases mem_filter.mp hn with ⟨hn_I, h1, h2⟩
      exact Nat.not_exists_modEq_dvd_of_not_crossCoprime h_inj h_lt hW_primes hv₁ hv₂ hcross
        ⟨n, (mem_filter.mp hn_I).2, fun i ↦ ⟨h1 i, h2 i⟩⟩, ite_eq_right hcross]
    simp only [card_empty, Nat.cast_zero, mul_zero]; positivity

private lemma card_Ico_succ_modEq_prime_eq_sub {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (c q' h₀ : ℕ) :
    ((((Ico (K₁ + 1) (K₂ + 1)).filter
      (fun n ↦ n ≡ c [MOD q'] ∧ (n + h₀).Prime)).card : ℕ) : ℝ) =
      (Nat.primeCountingMod ((K₂ + h₀ : ℕ) : ℝ) q' ((c + h₀ : ℕ) : ℤ) : ℝ) -
        (Nat.primeCountingMod ((K₁ + h₀ : ℕ) : ℝ) q' ((c + h₀ : ℕ) : ℤ) : ℝ) := by
  let S (X : ℕ) : Finset ℕ := (Icc 1 X).filter
    (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ ((c + h₀ : ℕ) : ℤ) [ZMOD (q' : ℤ)])
  have hcard_add := card_sdiff_add_card_eq_card (s := S (K₁ + h₀)) (t := S (K₂ + h₀)) fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hpI, hpr⟩; rcases mem_Icc.mp hpI with ⟨h1, h2⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, by omega⟩, hpr⟩
  rw [← show ((Ico (K₁ + 1) (K₂ + 1)).filter
        (fun n ↦ n ≡ c [MOD q'] ∧ (n + h₀).Prime)).image (· + h₀) = S (K₂ + h₀) \ S (K₁ + h₀) by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff,
        Finset.mem_Icc, S]
      constructor
      · rintro ⟨n, ⟨⟨hn1, hn2⟩, hn_mod, hn_pr⟩, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, hn_pr, Int.natCast_modEq_iff.mpr (hn_mod.add_right h₀)⟩,
          fun _ ↦ by omega⟩
      · rintro ⟨⟨⟨hp1, hp2⟩, hpr, hzmod⟩, hnot⟩
        have hgt : K₁ + h₀ < p := by by_contra hle; exact hnot ⟨⟨hp1, by omega⟩, hpr, hzmod⟩
        refine ⟨p - h₀, ⟨⟨by omega, by omega⟩, ?_, by rwa [show (p - h₀) + h₀ = p by omega]⟩,
          by omega⟩
        have hz' : (((p - h₀) + h₀ : ℕ) : ℤ) ≡ ((c + h₀ : ℕ) : ℤ) [ZMOD (q' : ℤ)] := by
          rwa [show (p - h₀) + h₀ = p by omega]
        push_cast at hz'; exact Int.natCast_modEq_iff.mp (Int.ModEq.add_right_cancel' (h₀ : ℤ) hz'),
    card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)] at hcard_add
  simp only [Nat.primeCountingMod_def, Nat.floor_natCast]
  linarith [show ((((Ico (K₁ + 1) (K₂ + 1)).filter
      (fun n ↦ n ≡ c [MOD q'] ∧ (n + h₀).Prime)).card : ℕ) : ℝ) + ((S (K₁ + h₀)).card : ℝ) =
      ((S (K₂ + h₀)).card : ℝ) by exact_mod_cast hcard_add]

private lemma primeCounting_add_sub_ge (K₁ K₂ h₀ : ℕ) :
    (Nat.primeCounting K₂ : ℝ) - (Nat.primeCounting K₁ : ℝ) - (h₀ : ℝ) ≤
      (Nat.primeCounting (K₂ + h₀) : ℝ) - (Nat.primeCounting (K₁ + h₀) : ℝ) := by
  have hsub : ∀ X, Nat.primesLE X ⊆ Nat.primesLE (X + h₀) := fun X p hp ↦ Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.le_add_right X h₀), (Nat.mem_primesLE.mp hp).2⟩
  have hmono : Nat.primeCounting K₂ ≤ Nat.primeCounting (K₂ + h₀) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (hsub K₂)
  have hlip : Nat.primeCounting (K₁ + h₀) ≤ Nat.primeCounting K₁ + h₀ := by
    have hadd := card_sdiff_add_card_eq_card (hsub K₁)
    have hd_le : (Nat.primesLE (K₁ + h₀) \ Nat.primesLE K₁).card ≤ h₀ :=
      (card_le_card (t := Ioc K₁ (K₁ + h₀)) fun p hp ↦ by
        rcases mem_sdiff.mp hp with ⟨hI, hN⟩; rcases Nat.mem_primesLE.mp hI with ⟨hle, hpr⟩
        exact mem_Ioc.mpr ⟨by by_contra h; exact hN (Nat.mem_primesLE.mpr ⟨by omega, hpr⟩),
          hle⟩).trans_eq (by simp)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hadd; omega
  have : (Nat.primeCounting K₂ : ℝ) ≤ (Nat.primeCounting (K₂ + h₀) : ℝ) := by exact_mod_cast hmono
  have : (Nat.primeCounting (K₁ + h₀) : ℝ) ≤ (Nat.primeCounting K₁ : ℝ) + (h₀ : ℝ) := by
    exact_mod_cast hlip
  linarith

private lemma sum_prime_tupleSieveWeight_coord_ge {d K₁ K₂ B₀ W R ν₀ : ℕ}
    (hW : 1 ≤ W) (hK : K₁ ≤ K₂) (hR1 : 1 ≤ R) (hRK : R ≤ K₁ + 1)
    {h : Fin (d + 1) → ℕ} (h_inj : Function.Injective h) (h_lt : ∀ i, h i < B₀)
    (hν_cop : ∀ i, (ν₀ + h i).Coprime W) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {y : (Fin (d + 1) → ℕ) → ℝ} (hy_abs : ∀ r, |y r| ≤ 1) (j : Fin (d + 1)) :
    let x₁ : ℝ := ((K₁ + h j : ℕ) : ℝ); let x₂ : ℝ := ((K₂ + h j : ℕ) : ℝ)
    let Δπ : ℝ := (Nat.primeCounting (K₂ + h j) : ℝ) - (Nat.primeCounting (K₁ + h j) : ℝ)
    let Λ_sq : ℝ := (4 * (1 + Real.log (R : ℝ))) ^ (4 * (d + 1))
    (Δπ / (W.totient : ℝ)) * crossSum d W R (fun v₁' v₂' ↦
        Nat.selbergTupleLambda W R y (j.insertNth 1 v₁') *
          Nat.selbergTupleLambda W R y (j.insertNth 1 v₂') /
          ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) -
      Λ_sq * (crossSum d W R (fun v₁' v₂' ↦
          Nat.maxPrimeCountingModError x₂ (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i))) +
        crossSum d W R (fun v₁' v₂' ↦
          Nat.maxPrimeCountingModError x₁ (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)))) ≤
      ∑ n ∈ (apWindow K₁ K₂ W ν₀).filter (fun n ↦ (n + h j).Prime),
        tupleSieveWeight d W R y h n := by
  intro x₁ x₂ Δπ Λ_sq; set P_j := (apWindow K₁ K₂ W ν₀).filter (fun n ↦ (n + h j).Prime)
  set S_d := Nat.selbergSupportFinset d W R
  rw [sum_congr rfl fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hn_I, hn_pr⟩
      have hKn : K₁ + 1 ≤ n := (mem_Ico.mp (mem_filter.mp hn_I).1).1; unfold tupleSieveWeight
      rw [Nat.sum_selbergTupleLambda_of_prime (W := W) (R := R) y j (n := fun l ↦ n + h l)
        (fun l ↦ by omega) hn_pr (by omega)], sum_sq_ite_eq]; unfold crossSum
  simp_rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  let h' : Fin d → ℕ := fun i ↦ h (j.succAbove i)
  have hh'_inj : Function.Injective h' := h_inj.comp j.succAbove_right_injective
  have hh'_lt : ∀ i : Fin d, h' i < B₀ := fun i ↦ h_lt (j.succAbove i)
  refine sum_le_sum fun v₁' hv₁' ↦ sum_le_sum fun v₂' hv₂' ↦ ?_
  set lam₁' := Nat.selbergTupleLambda W R y (j.insertNth 1 v₁')
  set lam₂' := Nat.selbergTupleLambda W R y (j.insertNth 1 v₂')
  set q' := W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)
  by_cases hcross : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂)
  · obtain ⟨c, _, hc_iff, hc_ext⟩ :=
      Nat.exists_crossCoprime_crt_residue (ν₀ := ν₀) hW hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
    have hq'_pos : 1 ≤ q' := Nat.mul_pos hW (prod_lcm_pos hv₁' hv₂')
    have hiscop : IsCoprime ((c + h j : ℕ) : ℤ) (q' : ℤ) := Nat.isCoprime_iff_coprime.mpr
      (hc_ext (h_lt j) (fun i heq ↦ (Fin.succAbove_ne j i).symm (h_inj heq)) (hν_cop j))
    rw [show P_j.filter (fun n ↦ (∀ i : Fin d, v₁' i ∣ n + h (j.succAbove i)) ∧
          (∀ i : Fin d, v₂' i ∣ n + h (j.succAbove i))) =
        (Ico (K₁ + 1) (K₂ + 1)).filter (fun n ↦ n ≡ c [MOD q'] ∧ (n + h j).Prime) by
      ext n; simp only [P_j, apWindow, mem_filter, ← forall_and]
      exact ⟨fun ⟨⟨⟨hn_I, hn_W⟩, hn_pr⟩, hn_d⟩ ↦ ⟨hn_I, (hc_iff n).mp ⟨hn_W, hn_d⟩, hn_pr⟩,
        fun ⟨hn_I, hn_c, hn_pr⟩ ↦
          let ⟨hn_W, hn_d⟩ := (hc_iff n).mpr hn_c; ⟨⟨⟨hn_I, hn_W⟩, hn_pr⟩, hn_d⟩⟩,
      card_Ico_succ_modEq_prime_eq_sub hK c q' (h j),
      ite_eq_left hcross, ite_eq_left hcross, ite_eq_left hcross]
    set T_diff := (Nat.primeCountingMod x₂ q' ((c + h j : ℕ) : ℤ) : ℝ) -
      (Nat.primeCountingMod x₁ q' ((c + h j : ℕ) : ℤ) : ℝ)
    set δ_π : ℝ := T_diff - Δπ / (q'.totient : ℝ); have hδ_abs : |δ_π| ≤
        Nat.maxPrimeCountingModError x₂ q' + Nat.maxPrimeCountingModError x₁ q' := by
      have herr₂ := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x₂ hq'_pos hiscop
      have herr₁ := Nat.abs_primeCountingMod_sub_le_maxPrimeCountingModError x₁ hq'_pos hiscop
      rw [show ⌊x₂⌋₊ = K₂ + h j by dsimp [x₂]; exact Nat.floor_natCast _] at herr₂
      rw [show ⌊x₁⌋₊ = K₁ + h j by dsimp [x₁]; exact Nat.floor_natCast _] at herr₁
      rw [show δ_π = ((Nat.primeCountingMod x₂ q' ((c + h j : ℕ) : ℤ) : ℝ) -
          (Nat.primeCounting (K₂ + h j) : ℝ) / (q'.totient : ℝ)) -
          ((Nat.primeCountingMod x₁ q' ((c + h j : ℕ) : ℤ) : ℝ) -
          (Nat.primeCounting (K₁ + h j) : ℝ) / (q'.totient : ℝ)) by dsimp [δ_π, T_diff, Δπ]; ring]
      exact (abs_sub _ _).trans (add_le_add herr₂ herr₁)
    have habs_mul : |lam₁' * lam₂' * δ_π| ≤
        Λ_sq * (Nat.maxPrimeCountingModError x₂ q' + Nat.maxPrimeCountingModError x₁ q') := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_mul (Nat.abs_selbergTupleLambda_le (by omega) hR1 hy_abs _)
        (Nat.abs_selbergTupleLambda_le (by omega) hR1 hy_abs _) (abs_nonneg _)
        (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)).trans_eq
        (by dsimp [Λ_sq]; rw [← pow_add]; congr 1; omega)) hδ_abs (abs_nonneg _)
        (pow_nonneg (by have := Real.log_natCast_nonneg R; positivity) _)
    change _ ≤ lam₁' * lam₂' * T_diff; rw [show lam₁' * lam₂' * T_diff = (Δπ / (W.totient : ℝ)) *
        (lam₁' * lam₂' / ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)) +
        lam₁' * lam₂' * δ_π by
      have htot : (q'.totient : ℝ) =
          (W.totient : ℝ) * ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ) := by
        dsimp [q']; rw [totient_mul_prod_lcm_of_crossCoprime hv₁' hv₂' hcross,
          Nat.cast_mul, Nat.cast_prod]
      have : T_diff = Δπ / (q'.totient : ℝ) + δ_π := by dsimp [δ_π]; ring
      rw [this, mul_add, htot]; ring]
    linarith [neg_abs_le (lam₁' * lam₂' * δ_π)]
  · rw [show P_j.filter (fun n ↦ (∀ i : Fin d, v₁' i ∣ n + h (j.succAbove i)) ∧
        (∀ i : Fin d, v₂' i ∣ n + h (j.succAbove i))) = ∅ by
      rw [eq_empty_iff_forall_notMem]; intro n hn; rcases mem_filter.mp hn with ⟨hn_P, h1, h2⟩
      exact Nat.not_exists_modEq_dvd_of_not_crossCoprime hh'_inj hh'_lt hW_primes hv₁' hv₂' hcross
        ⟨n, (mem_filter.mp (mem_filter.mp hn_P).1).2, fun i ↦ ⟨h1 i, h2 i⟩⟩,
      ite_eq_right hcross, ite_eq_right hcross, ite_eq_right hcross]; simp

private lemma exists_nat_ge_all (a₁ a₂ a₃ a₄ : ℕ) (r₁ r₂ r₃ r₄ r₅ r₆ : ℝ) :
    ∃ N : ℕ, a₁ ≤ N ∧ a₂ ≤ N ∧ a₃ ≤ N ∧ a₄ ≤ N ∧
      r₁ ≤ N ∧ r₂ ≤ N ∧ r₃ ≤ N ∧ r₄ ≤ N ∧ r₅ ≤ N ∧ r₆ ≤ N := by
  let N := max (max a₁ a₂) (max (max a₃ a₄)
    (max (max ⌈r₁⌉₊ ⌈r₂⌉₊) (max (max ⌈r₃⌉₊ ⌈r₄⌉₊) (max ⌈r₅⌉₊ ⌈r₆⌉₊))))
  have hc : ∀ r : ℝ, ⌈r⌉₊ ≤ N → r ≤ (N : ℝ) := fun r h ↦ (Nat.le_ceil r).trans (by exact_mod_cast h)
  exact ⟨N, by omega, by omega, by omega, by omega, hc _ (by omega), hc _ (by omega),
    hc _ (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega)⟩

private lemma sieve_s1_rem_le {d m W R N : ℕ} {θ' gap L : ℝ} (hW : 1 ≤ W) (hR : 1 ≤ R)
    (hRN : R ≤ N) (hgap : 0 < gap) (hlogN1 : 1 ≤ Real.log (N : ℝ)) (hL1 : 1 ≤ L)
    (hWR2 : ((W * R ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ θ')
    (hlog_pow : (Real.log (N : ℝ)) ^ (6 * (d + 1)) ≤ (N : ℝ) ^ ((1 - θ') / 2))
    (hC_le : (m : ℝ) * 2 * (2 : ℝ) ^ (2 * (d + 1)) * (8 : ℝ) ^ (4 * (d + 1)) * (W : ℝ) / (gap / 8) ≤
      (N : ℝ) ^ ((1 - θ') / 2)) :
    (m : ℝ) * (2 * ((R : ℝ) * (1 + Real.log (R : ℝ)) ^ (d + 1) *
      (4 * (1 + Real.log (R : ℝ))) ^ (2 * (d + 1))) ^ 2) ≤
      (gap / 8) * (((N : ℝ) / (W : ℝ)) * L ^ (d + 1)) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set lN := Real.log (N : ℝ); set lR := Real.log (R : ℝ)
  have hlR_le : lR ≤ lN :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hRN)
  have hpoly : ((R : ℝ) * (1 + lR) ^ (d + 1) * (4 * (1 + lR)) ^ (2 * (d + 1))) ^ 2 ≤
      (N : ℝ) ^ θ' * ((2 : ℝ) ^ (2 * (d + 1)) * (8 : ℝ) ^ (4 * (d + 1)) * lN ^ (6 * (d + 1))) :=
    (show _ = (R : ℝ) ^ 2 * ((1 + lR) ^ (d + 1) * (4 * (1 + lR)) ^ (2 * (d + 1))) ^ 2
        by ring).trans_le <|
      (mul_le_mul ((le_mul_of_one_le_left (sq_nonneg (R : ℝ))
          (show (1 : ℝ) ≤ (W : ℝ) by exact_mod_cast hW)).trans (by exact_mod_cast hWR2))
        (pow_le_pow_left₀ (by positivity) (mul_le_mul
          (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity)
            (by linarith only [hlR_le, hlogN1] : 1 + lR ≤ 2 * lN) _)
          (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity)
            (by linarith only [hlR_le, hlogN1] : 4 * (1 + lR) ≤ 8 * lN) _)
          (by positivity) (by positivity)) 2) (sq_nonneg _) (by positivity)).trans_eq (by
          simp only [mul_pow, ← pow_mul]
          rw [show (d + 1) * 2 = 2 * (d + 1) by ring, show 2 * (d + 1) * 2 = 4 * (d + 1) by ring,
            show 6 * (d + 1) = 2 * (d + 1) + 4 * (d + 1) by ring, pow_add]; ring)
  set C_s1 := (m : ℝ) * 2 * (2 : ℝ) ^ (2 * (d + 1)) * (8 : ℝ) ^ (4 * (d + 1)) * (W : ℝ) / (gap / 8)
  have hgoal1 : (m : ℝ) * (2 * ((R : ℝ) * (1 + lR) ^ (d + 1) *
      (4 * (1 + lR)) ^ (2 * (d + 1))) ^ 2) ≤ (gap / 8) * ((N : ℝ) / (W : ℝ)) :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly zero_le_two) (by positivity)).trans
      (le_of_eq (show _ = ((gap / 8) / (W : ℝ)) * ((N : ℝ) ^ θ' * C_s1 * lN ^ (6 * (d + 1))) by
        dsimp [C_s1]; field_simp [hgap.ne', hW_pos.ne']))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hC_le (by positivity))
        hlog_pow (by positivity) (by positivity)) (by positivity)).trans_eq (by
          rw [show (N : ℝ) ^ θ' * (N : ℝ) ^ ((1 - θ') / 2) * (N : ℝ) ^ ((1 - θ') / 2) = (N : ℝ) by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
              show θ' + (1 - θ') / 2 + (1 - θ') / 2 = 1 by ring, Real.rpow_one]]; ring))
  exact (hgoal1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1))).trans_eq
    (mul_assoc _ _ _)

/-- **Grid-weighted multidimensional Maynard–Tao sieve**: given any symmetric discrete grid table
$c : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$ with $0 \le c \le 1$ supported on
$\sum_i (a_i + 1) \le A$ whose discrete variational ratio strictly exceeds $2 m / \theta'$, and
assuming `Nat.HasPrimeDistributionLevel θ` with $0 < \theta' < \theta \le 1$, every injective
admissible $(d + 1)$-tuple $h$ produces arbitrarily large $n$ with at least $m + 1$ primes among
$\{n + h_i\}$. -/
theorem sieve_prime_clusters_of_grid_table
    {d m A : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hA : 1 ≤ A)
    {θ' θ : ℝ} (hθ'0 : 0 < θ') (hθ'lt : θ' < θ) (hθ1 : θ ≤ 1)
    (hlev : Nat.HasPrimeDistributionLevel θ)
    {c : (Fin (d + 1) → ℕ) → ℝ}
    (hc_bounds : ∀ a, 0 ≤ c a ∧ c a ≤ 1)
    (hc_supp : ∀ a, ¬ (∑ i : Fin (d + 1), (a i + 1) ≤ A) → c a = 0)
    (hc_symm : ∀ σ : Equiv.Perm (Fin (d + 1)), ∀ a, c (a ∘ σ) = c a)
    (hratio : (m : ℝ) * (A : ℝ) *
        (∑ a ∈ (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range A)).filter
          (fun a => ∑ i : Fin (d + 1), (a i + 1) ≤ A), (c a) ^ 2) <
      (θ' / 2) * ((d + 1 : ℕ) : ℝ) *
        ∑ a' ∈ Fintype.piFinset (fun _ : Fin d => Finset.range A),
          (∑ r₀ ∈ Finset.range A, c (Fin.snoc a' r₀)) ^ 2)
    {h : Fin (d + 1) → ℕ} (hinj : Function.Injective h)
    (hadm : PaperLib.NumberTheory.Sieve.MaynardTaoFdn.MultidimSelbergWeights.IsAdmissibleTuple h) :
    ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      m + 1 ≤ (Finset.univ.filter (fun i : Fin (d + 1) => (n + h i).Prime)).card := by
  intro N₀; obtain ⟨C₁, hC₁_pos, hS1_diag⟩ := Nat.selbergS1QuadForm_le d
  obtain ⟨C₂, hC₂_pos, hS2_diag⟩ := Nat.selbergS2QuadForm_ge hd; set kR : ℝ := ((d + 1 : ℕ) : ℝ)
  set I_disc : ℝ := ∑ a ∈ (Fintype.piFinset (fun _ : Fin (d + 1) ↦ range A)).filter
    (fun a ↦ ∑ i : Fin (d + 1), (a i + 1) ≤ A), (c a) ^ 2
  set J_disc : ℝ := ∑ a' ∈ Fintype.piFinset (fun _ : Fin d ↦ range A),
    (∑ r₀ ∈ range A, c (Fin.snoc a' r₀)) ^ 2
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_nn : 0 ≤ I_disc := sum_nonneg fun _ _ ↦ sq_nonneg _
  set M_I : ℝ := I_disc / (A : ℝ) ^ (d + 1); set M_J : ℝ := J_disc / (A : ℝ) ^ (d + 2)
  have hMI_nn : 0 ≤ M_I := div_nonneg hI_nn (by positivity)
  set gap : ℝ := (θ' / 2) * kR * M_J - (m : ℝ) * M_I
  have hgap_pos : 0 < gap := by
    have hdiv := div_lt_div_of_pos_right hratio (pow_pos hA_pos (d + 2))
    have h1 : (m : ℝ) * (A : ℝ) * I_disc / (A : ℝ) ^ (d + 2) = (m : ℝ) * M_I := by
      dsimp [M_I]; rw [pow_succ]; field_simp [hA_pos.ne']
    dsimp [gap]; linarith only [hdiv, h1, show (θ' / 2) * kR * J_disc / (A : ℝ) ^ (d + 2) =
      (θ' / 2) * kR * M_J by dsimp [M_J]; ring]
  have hMJ_pos : 0 < M_J := by
    by_contra hle; push Not at hle
    have h1 : (θ' / 2) * kR * M_J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    have h2 : 0 ≤ (m : ℝ) * M_I := by positivity
    dsimp [gap] at hgap_pos; linarith only [h1, h2, hgap_pos]
  let fδ (δ : ℝ) := (1 - δ) ^ (d + 4) * ((θ' / 2) * kR * M_J) - (1 + δ) ^ (d + 1) * ((m : ℝ) * M_I)
  obtain ⟨rδ, hrδ_pos, hrδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp ((by fun_prop : Continuous fδ).tendsto 0) (gap / 2) (by positivity))
  set δ : ℝ := min (rδ / 2) (1 / 4); have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have h1mδ_pos : 0 < 1 - δ := by
    have : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num); linarith only [this]
  have hfδ_ge : gap / 2 < fδ δ := by
    have hball := hrδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
                          exact (min_le_left _ _).trans_lt (by linarith only [hrδ_pos]))
    rw [Real.dist_eq, show fδ 0 = gap by dsimp [fδ, gap]; ring] at hball
    linarith only [(abs_lt.mp hball).1]
  set C_s2 : ℝ := C₂ + 4 * kR ^ 2
  set C_B : ℝ := (m : ℝ) * C₁ * (2 : ℝ) ^ (d + 1) + kR * (θ' / 2) * C_s2 * (2 : ℝ) ^ (d + 2)
  obtain ⟨B₀, hB₀9, hB₀_h, _, _, hB₀_r1, hB₀_r2, _, _, _, _⟩ := exists_nat_ge_all 9
    (1 + ∑ i : Fin (d + 1), h i) 0 0
    (C_s2 * (2 : ℝ) ^ (d + 2) / ((1 - δ) ^ (d + 2) * M_J / 2) + 1) (C_B / (gap / 4) + 1) 0 0 0 0
  set B₁ : ℝ := (B₀ : ℝ) - 1
  have hB₁_pos : 0 < B₁ := by have : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀9
                              dsimp [B₁]; linarith only [this]
  have hh_lt : ∀ i : Fin (d + 1), h i < B₀ := fun i ↦ by
    have := single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _) (mem_univ i); omega
  have hB₀_s2 : C_s2 * (2 : ℝ) ^ (d + 2) / B₁ ≤ (1 - δ) ^ (d + 2) * M_J / 2 :=
    (div_le_iff₀ hB₁_pos).mpr
      (((div_le_iff₀ (by positivity)).mp (by linarith only [hB₀_r1])).trans_eq (mul_comm _ _))
  have hB₀_CB : C_B / B₁ ≤ gap / 4 := (div_le_iff₀ hB₁_pos).mpr
    (((div_le_iff₀ (by positivity)).mp (by linarith only [hB₀_r2])).trans_eq (mul_comm _ _))
  set W : ℕ := primorial B₀
  have hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W := fun p hp hle ↦
    (Nat.Prime.dvd_primorial_iff hp).mpr hle
  have hW2 : 2 ≤ W := Nat.le_of_dvd (primorial_pos B₀)
    (hW_primes 2 Nat.prime_two (by omega))
  obtain ⟨ν₀, _, hν_cop⟩ := MultidimSelbergWeights.exists_wTrick_residue h W hadm
    (primorial_pos B₀).ne'
  obtain ⟨K_W, hKW_pos, hKW⟩ := Nat.exists_abs_sqfreeTotientSum_sub_log_le (by omega : 1 ≤ W)
  obtain ⟨C_BV, hCBV_pos, hBV_dim⟩ :=
    exists_sum_selbergSupport_maxPrimeCountingModError_le_dim hd (by omega : 1 ≤ W) hθ1 hlev
      ((4 * (d + 1) + 2 : ℕ) : ℝ) (by positivity)
  obtain ⟨N_dyad, _, hdyad⟩ := exists_primeCounting_dyadic_sub_ge (by positivity : 0 < δ / 2)
  have hη_pos : 0 < (1 - θ') / 2 := by linarith only [hθ'lt, hθ1]
  obtain ⟨x_s1, _, hxs1_bd⟩ := exists_log_rpow_le_rpow ((6 * (d + 1) : ℕ) : ℝ) hη_pos
  obtain ⟨x_dy, _, hxdy_bd⟩ := exists_log_rpow_le_rpow 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hphiW_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  let C_s1_const : ℝ := (m : ℝ) * 2 * (2 : ℝ) ^ (2 * (d + 1)) * (8 : ℝ) ^ (4 * (d + 1)) *
    (W : ℝ) / (gap / 8)
  let C_s2_const : ℝ := kR * (8 : ℝ) ^ (4 * (d + 1)) * 6 * C_BV * (W : ℝ) / (gap / 8)
  let M_L : ℝ := max 1 (max K_W ((2 * K_W + 1) * (A : ℝ) / δ))
  let M_log : ℝ := max 1 (max (Real.log (2 * Real.sqrt (W : ℝ)) / (δ * (θ' / 2)))
    (max (M_L / ((W.totient : ℝ) / (W : ℝ) * ((1 - δ) * (θ' / 2)))) (Real.sqrt C_s2_const)))
  obtain ⟨N, hN_ge_N0, hN_ge_dyad, hN4, hN_ge_B0, hN_xs1, hN_xdy, hN_Wθ, hN_Cs1, hN_Bsq, hN_exp⟩ :=
    exists_nat_ge_all N₀ N_dyad 4 B₀ x_s1 x_dy ((16 * (W : ℝ)) ^ (1 / θ'))
      ((max 1 C_s1_const) ^ (2 / (1 - θ'))) ((2 * (B₀ : ℝ) / δ) ^ 2) (Real.exp M_log)
  set lN : ℝ := Real.log (N : ℝ); have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlN_ge : M_log ≤ lN :=
    (Real.log_exp M_log).symm.trans_le (Real.log_le_log (Real.exp_pos _) hN_exp)
  have hlN1 : 1 ≤ lN := (le_max_left _ _).trans hlN_ge
  have hlN_pos : 0 < lN := lt_of_lt_of_le zero_lt_one hlN1
  set R : ℕ := ⌊Real.sqrt ((N : ℝ) ^ θ' / (W : ℝ))⌋₊; set lR : ℝ := Real.log (R : ℝ)
  have hsqrt_ge4 : 4 ≤ Real.sqrt ((N : ℝ) ^ θ' / (W : ℝ)) :=
    (show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]).trans_le
      (Real.sqrt_le_sqrt ((le_div_iff₀ hW_pos).mpr
      (by have hNθ := (show 16 * (W : ℝ) = ((16 * (W : ℝ)) ^ (1 / θ')) ^ θ' by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ'0.ne',
              Real.rpow_one]).trans_le (Real.rpow_le_rpow (by positivity) hN_Wθ hθ'0.le)
          linarith only [hNθ])))
  have hR2 : 2 ≤ R := Nat.le_floor (by linarith only [hsqrt_ge4])
  have hWR2_le : ((W * R ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ θ' := by
    push_cast; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg R)
      (Nat.floor_le (Real.sqrt_nonneg _)) 2) hW_pos.le).trans_eq
      (by rw [Real.sq_sqrt (by positivity)]; field_simp [hW_pos.ne'])
  have hR_le_N : R ≤ N := by
    have h1 : (R : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have hWR2 : (R : ℝ) ^ 2 ≤ (W : ℝ) * (R : ℝ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (by omega : 1 ≤ W))
      have hNθ_le : (N : ℝ) ^ θ' ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (by linarith only [hθ'lt, hθ1] : θ' ≤ 1)).trans_eq (Real.rpow_one _)
      have hWR2' : (W : ℝ) * (R : ℝ) ^ 2 ≤ (N : ℝ) ^ θ' := by exact_mod_cast hWR2_le
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith only [hWR2, hWR2', hNθ_le, hN1]
    exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg R) hN_pos.le).mp h1
  have hlR_le : lR ≤ lN :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast hR_le_N)
  have hlR_ge : (1 - δ) * (θ' / 2) * lN ≤ lR := by
    have h1 := Real.log_le_log (by positivity)
      (by linarith only [Nat.lt_floor_add_one (Real.sqrt ((N : ℝ) ^ θ' / (W : ℝ))), hsqrt_ge4] :
        Real.sqrt ((N : ℝ) ^ θ' / (W : ℝ)) / 2 ≤ (R : ℝ))
    rw [Real.sqrt_div (by positivity), div_div, mul_comm (Real.sqrt (W : ℝ)) 2,
      Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      Real.log_sqrt (by positivity), Real.log_rpow hN_pos] at h1
    have h3 : Real.log (2 * Real.sqrt (W : ℝ)) ≤ lN * (δ * (θ' / 2)) :=
      (div_le_iff₀ (by positivity)).mp (((le_max_left _ _).trans (le_max_right 1 _)).trans hlN_ge)
    linarith only [h1, h3]
  set L : ℝ := (W.totient : ℝ) / (W : ℝ) * lR; set S_W : ℝ := Nat.sqfreeTotientSum W (R : ℝ)
  have hL_ge_ML : M_L ≤ L := by
    have h2 := (div_le_iff₀ (by positivity)).mp
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)).trans hlN_ge)
    exact (by linarith only [h2] : M_L ≤ (W.totient : ℝ) / (W : ℝ) *
      ((1 - δ) * (θ' / 2) * lN)).trans (mul_le_mul_of_nonneg_left hlR_ge (by positivity))
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL_ge_ML
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hSW_le : S_W ≤ 2 * L := by
    linarith only [(abs_le.mp (hKW (R : ℝ) (by exact_mod_cast (by omega : 1 ≤ R)))).2,
      show K_W ≤ L from ((le_max_left _ _).trans (le_max_right 1 _)).trans hL_ge_ML]
  have hcell_err : 2 * K_W + 1 ≤ δ * (L / (A : ℝ)) := by
    have h2 := (div_le_iff₀ hδ_pos).mp
      (((le_max_right _ _).trans (le_max_right 1 _)).trans hL_ge_ML)
    rw [mul_div_assoc', le_div_iff₀ hA_pos]; linarith only [h2]
  have hcell_lo : ∀ a ∈ range A, (1 - δ) * (L / (A : ℝ)) ≤ cellMass W R A a := fun a ha ↦ by
    linarith only [(abs_le.mp (abs_cellMass_sub_le hA hR2 (mem_range.mp ha) hKW)).1, hcell_err]
  have hcell_hi : ∀ a ∈ range A, cellMass W R A a ≤ (1 + δ) * (L / (A : ℝ)) := fun a ha ↦ by
    linarith only [(abs_le.mp (abs_cellMass_sub_le hA hR2 (mem_range.mp ha) hKW)).2, hcell_err]
  let y : (Fin (d + 1) → ℕ) → ℝ := gridSelbergWeight d W R A c; have hy_supp : ∀ r, y r ≠ 0 →
      (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W := fun r hr ↦ by
    by_contra hnot; exact hr (by unfold y gridSelbergWeight
                                 rw [ite_eq_right (mt Nat.mem_selbergSupportFinset_iff.mp hnot)])
  have hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1 := fun r ↦ by
    unfold y gridSelbergWeight; split_ifs <;> [exact hc_bounds _; exact ⟨le_rfl, zero_le_one⟩]
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨by linarith only [(hy_bounds r).1], (hy_bounds r).2⟩
  set U : ℝ := ((N : ℝ) / (W : ℝ)) * L ^ (d + 1); set Win := apWindow N (2 * N) W ν₀
  set w := tupleSieveWeight d W R y h; set S₁ : ℝ := ∑ n ∈ Win, w n
  set α₁ : ℝ := (1 + δ) ^ (d + 1) * ((m : ℝ) * M_I) + (m : ℝ) * C₁ * (2 : ℝ) ^ (d + 1) / B₁
  set α₂ : ℝ := (1 - δ) ^ (d + 4) * (θ' / 2) * M_J - (θ' / 2) * C_s2 * (2 : ℝ) ^ (d + 2) / B₁
  set E_err : ℝ := (8 : ℝ) ^ (4 * (d + 1)) * (6 * C_BV) * (N : ℝ) / lN ^ 2
  have hS1_upper : (m : ℝ) * S₁ ≤ (α₁ + gap / 8) * U := by
    have hsw := sum_tupleSieveWeight_le (K₁ := N) (K₂ := 2 * N) (R := R) (ν₀ := ν₀) (by omega)
      (by omega) (by omega) hinj hh_lt hW_primes hy_abs
    rw [show 2 * N - N = N by omega] at hsw
    have hq1 : crossSum (d + 1) W R (fun v₁ v₂ ↦ Nat.selbergTupleLambda W R y v₁ *
        Nat.selbergTupleLambda W R y v₂ / ∏ i : Fin (d + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)) ≤ _ :=
      hS1_diag hB₀9 hW2 (by omega) hW_primes hy_supp hy_bounds
    have hD := (grid_D_le hc_supp hcell_hi).trans_eq (show ((1 + δ) * (L / (A : ℝ))) ^ (d + 1) *
      I_disc = (1 + δ) ^ (d + 1) * M_I * L ^ (d + 1) by dsimp [M_I]; rw [mul_pow, div_pow]; ring)
    have h3 := mul_le_mul_of_nonneg_left (hsw.trans (add_le_add (mul_le_mul_of_nonneg_left
      (hq1.trans (add_le_add hD (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.sqfreeTotientSum_nonneg W _) hSW_le _).trans_eq
          (mul_pow 2 L (d + 1))) (by positivity)))) (by positivity)) le_rfl)) (Nat.cast_nonneg m)
    rw [mul_add] at h3
    have hrem := sieve_s1_rem_le (m := m) (d := d) (by omega) (by omega) hR_le_N hgap_pos
      hlN1 hL1 hWR2_le (by have := hxs1_bd (N : ℝ) hN_xs1; rwa [Real.rpow_natCast] at this)
      (((le_max_right 1 C_s1_const).trans_eq (by
        rw [← Real.rpow_mul (by positivity), show (2 / (1 - θ')) * ((1 - θ') / 2) = 1 by
          field_simp [(by linarith only [hθ'lt, hθ1] : 1 - θ' ≠ 0)], Real.rpow_one])).trans
        (Real.rpow_le_rpow (by positivity) hN_Cs1 hη_pos.le))
    linarith only [h3, hrem, show (m : ℝ) * (((N : ℝ) / (W : ℝ)) * ((1 + δ) ^ (d + 1) * M_I *
      L ^ (d + 1) + C₁ / B₁ * ((2 : ℝ) ^ (d + 1) * L ^ (d + 1)))) + (gap / 8) * U =
      (α₁ + gap / 8) * U by dsimp [α₁, U]; ring]
  set S₂ : ℝ := ∑ j : Fin (d + 1), ∑ n ∈ Win.filter (fun n ↦ (n + h j).Prime), w n
  have hΔπ_ge : ∀ j : Fin (d + 1), (1 - δ) * ((N : ℝ) / lN) ≤
      (Nat.primeCounting (2 * N + h j) : ℝ) - (Nat.primeCounting (N + h j) : ℝ) := fun j ↦ by
    have hB_le : (B₀ : ℝ) ≤ (δ / 2) * ((N : ℝ) / lN) := by
      have hrt := (Real.sqrt_sq (by positivity : 0 ≤ 2 * (B₀ : ℝ) / δ)).symm.trans_le
        (Real.sqrt_le_sqrt hN_Bsq)
      have hdiv : Real.sqrt (N : ℝ) ≤ (N : ℝ) / lN := (le_div_iff₀ hlN_pos).mpr
        ((mul_le_mul_of_nonneg_left (show lN ≤ Real.sqrt (N : ℝ) by
          simpa [Real.rpow_one, Real.sqrt_eq_rpow] using hxdy_bd (N : ℝ) hN_xdy)
          (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN_pos.le))
      have := (div_le_iff₀ hδ_pos).mp (hrt.trans hdiv); linarith only [this]
    have hh : (h j : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast (hh_lt j).le
    linarith only [primeCounting_add_sub_ge N (2 * N) (h j), hdyad N hN_ge_dyad, hB_le, hh]
  set E_sum : ℝ → ℝ := fun x ↦ crossSum d W R (fun v₁' v₂' ↦
    Nat.maxPrimeCountingModError x (W * ∏ i : Fin d, Nat.lcm (v₁' i) (v₂' i)))
  have hS2_coord : ∀ j : Fin (d + 1),
      α₂ * U - E_err ≤ ∑ n ∈ Win.filter (fun n ↦ (n + h j).Prime), w n := fun j ↦ by
    have hcoord := sum_prime_tupleSieveWeight_coord_ge (K₁ := N) (K₂ := 2 * N) (R := R) (ν₀ := ν₀)
      (by omega) (by omega) (by omega) (by omega) hinj hh_lt hν_cop hW_primes hy_abs j
    dsimp only at hcoord
    set Q₂j : ℝ := crossSum d W R (fun v₁' v₂' ↦ Nat.selbergTupleLambda W R y (j.insertNth 1 v₁') *
      Nat.selbergTupleLambda W R y (j.insertNth 1 v₂') /
      ∏ i : Fin d, ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ))
    set c₀ : ℝ := (1 - δ) ^ (d + 2) * M_J - C_s2 * (2 : ℝ) ^ (d + 2) / B₁
    have hc₀_nn : 0 ≤ c₀ := by have : 0 ≤ (1 - δ) ^ (d + 2) * M_J := by positivity
                               dsimp [c₀]; linarith only [hB₀_s2, this]
    have hq2_ge : c₀ * L ^ (d + 2) ≤ Q₂j := by
      have hq2 : _ ≤ Q₂j := hS2_diag hB₀9 hW2 (by omega) hW_primes hy_supp hy_bounds
        (fun j' r₀ u' ↦ gridSelbergWeight_insertNth hc_symm j' r₀ u') j
      have hNd := grid_N_diag_ge hd hA hR2 (by omega) hW_primes hc_bounds hc_supp
        (by positivity : 0 ≤ (1 - δ) * (L / (A : ℝ))) hcell_lo
      have h2 := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Nat.sqfreeTotientSum_nonneg W _) hSW_le _).trans_eq
          (mul_pow 2 L (d + 2))) (div_nonneg (by positivity : 0 ≤ C_s2) hB₁_pos.le)
      linarith only [hNd, hq2, h2,
        show ((1 - δ) * (L / (A : ℝ))) ^ (d + 2) * J_disc = (1 - δ) ^ (d + 2) * M_J * L ^ (d + 2) by
          dsimp [M_J]; rw [mul_pow, div_pow]; ring,
        show C_s2 / B₁ * S_W ^ (d + 2) = (4 * kR ^ 2 / B₁) * S_W ^ (d + 2) +
          C₂ / B₁ * S_W ^ (d + 2) by dsimp [C_s2]; ring,
        show c₀ * L ^ (d + 2) = (1 - δ) ^ (d + 2) * M_J * L ^ (d + 2) -
          C_s2 / B₁ * ((2 : ℝ) ^ (d + 2) * L ^ (d + 2)) by dsimp [c₀]; ring]
    have hmain_ge : α₂ * U ≤ (((Nat.primeCounting (2 * N + h j) : ℝ) -
        (Nat.primeCounting (N + h j) : ℝ)) / (W.totient : ℝ)) * Q₂j := by
      have h4 : α₂ ≤ (1 - δ) * (lR / lN) * c₀ := by
        have hneg := mul_le_mul_of_nonneg_right
          (by nlinarith only [hδ_pos, h1mδ_pos] : (1 - δ) ^ 2 ≤ 1)
          (by positivity : 0 ≤ (θ' / 2) * C_s2 * (2 : ℝ) ^ (d + 2) / B₁)
        have hre : (1 - δ) ^ 2 * (θ' / 2) * c₀ = (1 - δ) ^ (d + 4) * (θ' / 2) * M_J -
            (1 - δ) ^ 2 * ((θ' / 2) * C_s2 * (2 : ℝ) ^ (d + 2) / B₁) := by
          dsimp [c₀]; rw [show (1 - δ) ^ (d + 4) = (1 - δ) ^ 2 * (1 - δ) ^ (d + 2) by
            rw [← pow_add]; congr 1; omega]; ring
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((le_div_iff₀ hlN_pos).mpr hlR_ge) h1mδ_pos.le) hc₀_nn
        dsimp [α₂]; linarith only [hneg, hre, this]
      exact (((mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by
          dsimp [U]; rw [show L ^ (d + 2) = L ^ (d + 1) * L by rw [pow_succ]]
          dsimp [L]; field_simp [hphiW_pos.ne', hW_pos.ne', hlN_pos.ne'])).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hΔπ_ge j) hphiW_pos.le)
          (mul_nonneg hc₀_nn (pow_nonneg hL_pos.le (d + 2))))).trans
        (mul_le_mul_of_nonneg_left hq2_ge
          (div_nonneg (le_trans (by positivity) (hΔπ_ge j)) hphiW_pos.le))
    have hstep_K : ∀ K : ℕ, N ≤ K → K ≤ 3 * N →
        E_sum (K : ℝ) ≤ 3 * C_BV * (N : ℝ) / lN ^ (4 * (d + 1) + 2) :=
      fun K hK1 hK2 ↦ (hBV_dim hR2 (by exact_mod_cast (by omega : 4 ≤ K))
        (hWR2_le.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          hθ'lt.le).trans (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hK1)
            (by linarith only [hθ'0, hθ'lt]))))).trans (by
        rw [Real.rpow_natCast]; exact (div_le_div₀ (by positivity : 0 ≤ C_BV * (3 * (N : ℝ)))
          (mul_le_mul_of_nonneg_left (show (K : ℝ) ≤ 3 * (N : ℝ) by exact_mod_cast hK2) hCBV_pos.le)
          (pow_pos hlN_pos _) (pow_le_pow_left₀ hlN_pos.le
            (Real.log_le_log hN_pos (by exact_mod_cast hK1)) _)).trans_eq (by ring))
    have hE_nn : ∀ x : ℝ, 0 ≤ E_sum x := fun x ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact Nat.maxPrimeCountingModError_nonneg _ _; exact le_rfl]
    have hBV_err_le : (4 * (1 + lR)) ^ (4 * (d + 1)) *
        (E_sum ((2 * N + h j : ℕ) : ℝ) + E_sum ((N + h j : ℕ) : ℝ)) ≤ E_err :=
      (mul_le_mul ((pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R; positivity)
          (by linarith only [hlR_le, hlN1] : 4 * (1 + lR) ≤ 8 * lN) _).trans_eq (mul_pow 8 lN _))
        (show E_sum ((2 * N + h j : ℕ) : ℝ) + E_sum ((N + h j : ℕ) : ℝ) ≤
            6 * C_BV * (N : ℝ) / lN ^ (4 * (d + 1) + 2) from
          (add_le_add (hstep_K (2 * N + h j) (by omega) (by have := hh_lt j; omega))
            (hstep_K (N + h j) (by omega) (by have := hh_lt j; omega))).trans_eq (by ring))
        (add_nonneg (hE_nn _) (hE_nn _)) (by positivity)).trans_eq
        (by dsimp [E_err]; rw [pow_add]; field_simp [hlN_pos.ne'])
    linarith only [hcoord, hmain_ge, hBV_err_le]
  have hS2_err : kR * E_err ≤ (gap / 8) * U :=
    ((((show kR * E_err = (gap / 8) * ((N : ℝ) / (W : ℝ)) * (C_s2_const / lN ^ 2) by
        dsimp [E_err, C_s2_const]; field_simp [hgap_pos.ne', hW_pos.ne', hlN_pos.ne']).trans_le
      ((mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hlN_pos 2)).mpr
        ((Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)).trans hlN_ge)
          2))) (by positivity)).trans_eq (mul_one _))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1))).trans_eq (mul_assoc _ _ _))
  have hS2_lower : (kR * α₂ - gap / 8) * U ≤ S₂ := by
    have hsum := sum_le_sum fun j (_ : j ∈ univ) ↦ hS2_coord j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith only [hsum, hS2_err,
      show kR * (α₂ * U - E_err) - (kR * α₂ - gap / 8) * U = (gap / 8) * U - kR * E_err by ring]
  have hS_strict : (m : ℝ) * S₁ < S₂ := by
    have hU_pos : 0 < U := by positivity
    nlinarith only [hS1_upper, hS2_lower, hfδ_ge, hB₀_CB, hU_pos,
      show (kR * α₂ - gap / 8) - (α₁ + gap / 8) = fδ δ - C_B / B₁ - gap / 4 by
        dsimp [α₁, α₂, fδ, C_B]; ring]
  by_contra hall; push Not at hall
  have hcontra : S₂ ≤ (m : ℝ) * S₁ := by
    rw [show S₂ = ∑ n ∈ Win, (((univ.filter (fun i : Fin (d + 1) ↦ (n + h i).Prime)).card : ℕ) : ℝ)
        * w n by dsimp [S₂]; simp_rw [sum_filter]; rw [sum_comm]
                 exact sum_congr rfl fun n _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul],
      show (m : ℝ) * S₁ = ∑ n ∈ Win, (m : ℝ) * w n by rw [mul_sum]]
    exact sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_succ_iff.mp
      (hall n (hN_ge_N0.trans (by have := (mem_Ico.mp (mem_filter.mp hn).1).1; omega)))))
      (sq_nonneg _)
  linarith only [hS_strict, hcontra]
end PaperLib.NumberTheory.Sieve.MaynardTaoFdn.DistributionBridge
