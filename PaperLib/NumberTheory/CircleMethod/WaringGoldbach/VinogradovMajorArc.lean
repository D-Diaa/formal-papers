module

public import PaperLib.NumberTheory.Analytic.PrimeExpSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.CircleMethod.WaringGoldbach.VinogradovSingularSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient

/-!
# Vinogradov's Major-Arc Approximation, Dirichlet Kernel, and Parseval Bounds

This module provides the analytic, Parseval, Dirichlet-kernel, and Siegel–Walfisz major-arc
estimates required for Vinogradov's three-primes asymptotic formula.

## Main declarations

- `PaperLib.CircleMethod.rpow_log_le_const_mul_rpow`: polynomial-vs-logarithm bound
  $(\log x)^B \le C x^\delta$.
- `PaperLib.CircleMethod.sum_vonMangoldt_not_coprime_le`,
  `PaperLib.CircleMethod.sum_vonMangoldt_not_prime_le`: total von Mangoldt weights on integers
  non-coprime to $q$ and on non-prime prime powers.
- `PaperLib.CircleMethod.integral_zero_one_norm_primeExpSum_sq_le`: Parseval mean-square bound
  $\int_0^1 |S_N(\alpha)|^2\,d\alpha \le N (\log N)^2$.
- `PaperLib.CircleMethod.dirichletKernel`, `PaperLib.CircleMethod.integral_dirichletKernel_cube`,
  `PaperLib.CircleMethod.norm_integral_dirichletKernel_cube_tail_le`: the unweighted Dirichlet
  kernel $v_N(\beta) = \sum_{n=1}^N e(n\beta)$, its exact cubic singular integral
  $\binom{N-1}{2}$, and its tail estimate on $[-1/2, 1/2] \setminus [-r, r]$.
- `PaperLib.CircleMethod.exists_primeExpSum_majorArc_dirichletKernel_bound`: Siegel–Walfisz
  major-arc asymptotic for $S_N(a/q + \beta)$ in terms of $\frac{\mu(q)}{\varphi(q)} v_N(\beta)$.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Logarithmic, von Mangoldt, and Parseval estimates -/

/-- Logarithmic-vs-power domination: for $B > 0$ and $\delta > 0$, $(\log x)^B \le C x^\delta$
for all $x \ge 1$. -/
theorem rpow_log_le_const_mul_rpow {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ B ≤ C * x ^ δ := by
  refine ⟨(B / δ) ^ B, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have ht_pos : 0 < x ^ (δ / B) := Real.rpow_pos_of_pos hx_pos _
  have hlog_t : Real.log (x ^ (δ / B)) ≤ x ^ (δ / B) :=
    (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  rw [Real.log_rpow hx_pos] at hlog_t
  have hlog_le : Real.log x ≤ (B / δ) * x ^ (δ / B) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_t (by positivity : (0 : ℝ) ≤ B / δ)
    rwa [← mul_assoc, show (B / δ) * (δ / B) = 1 by field_simp [hB.ne', hδ.ne'], one_mul] at hmul
  calc (Real.log x) ^ B
      ≤ ((B / δ) * x ^ (δ / B)) ^ B := Real.rpow_le_rpow hlog_nn hlog_le hB.le
    _ = (B / δ) ^ B * (x ^ (δ / B)) ^ B := Real.mul_rpow (by positivity) (by positivity)
    _ = (B / δ) ^ B * x ^ δ := by
        rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ δ hB.ne']

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow (by omega) p)
    omega
  have hmin_p : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p := hmin_p.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (Nat.prime_dvd_prime_iff_eq hmin_p hp).mp hdvd

private lemma sum_vonMangoldt_filter_le_card_mul_log {m : ℕ} (hm : 1 ≤ m) {P : ℕ → Prop}
    [DecidablePred P] {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hmaps : ∀ n ∈ Finset.Icc 1 m, IsPrimePow n → P n → n.minFac ∈ S) :
    ∑ n ∈ (Finset.Icc 1 m).filter P, ArithmeticFunction.vonMangoldt n ≤
      (S.card : ℝ) * Real.log m := by
  have hsub_eq : ∑ n ∈ (Finset.Icc 1 m).filter P, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ IsPrimePow n ∧ P n),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hpp : IsPrimePow n
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hsub_eq, ← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := S) fun n hn ↦
    hmaps n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2.1 (Finset.mem_filter.mp hn).2.2]
  have hfib : ∀ p ∈ S,
      ∑ n ∈ ((Finset.Icc 1 m).filter (fun n ↦ IsPrimePow n ∧ P n)).filter (·.minFac = p),
        ArithmeticFunction.vonMangoldt n ≤ Real.log m := fun p hpS ↦ by
    have hp := hS p hpS
    set F : Finset ℕ :=
      ((Finset.Icc 1 m).filter (fun n ↦ IsPrimePow n ∧ P n)).filter (·.minFac = p)
    have hterm : ∀ n ∈ F, ArithmeticFunction.vonMangoldt n = Real.log p := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hn1, hmin⟩
      rcases (isPrimePow_nat_iff _).mp (Finset.mem_filter.mp hn1).2.1 with ⟨q, k, hq, hk, rfl⟩
      have hqp : q = p := by rw [minFac_prime_pow hq hk] at hmin; exact hmin
      subst hqp
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rcases eq_or_ne F.card 0 with h0 | hpos
    · simp [h0, Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m)]
    · have hsubF : F ⊆ (Finset.Icc 1 (Nat.log p m)).image (fun k ↦ p ^ k) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hn1, hmin⟩
        rcases Finset.mem_filter.mp hn1 with ⟨hnIcc, hpp, _⟩
        rcases (isPrimePow_nat_iff _).mp hpp with ⟨q, k, hq, hk, rfl⟩
        have hqp : q = p := by rw [minFac_prime_pow hq hk] at hmin; exact hmin
        subst hqp
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk,
          Nat.le_log_of_pow_le hp.one_lt (Finset.mem_Icc.mp hnIcc).2⟩, rfl⟩
      have hpow_le : p ^ F.card ≤ m :=
        (Nat.pow_le_pow_right hp.pos ((Finset.card_le_card hsubF).trans
          (Finset.card_image_le.trans (by simp)))).trans (Nat.pow_log_le_self p (by omega))
      have hlog_pow := Real.log_le_log (by exact_mod_cast pow_pos hp.pos F.card : (0 : ℝ) <
        ((p ^ F.card : ℕ) : ℝ)) (by exact_mod_cast hpow_le : ((p ^ F.card : ℕ) : ℝ) ≤ m)
      simpa [Nat.cast_pow, Real.log_pow] using hlog_pow
  calc _ ≤ ∑ _p ∈ S, Real.log m := Finset.sum_le_sum hfib
    _ = (S.card : ℝ) * Real.log m := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Bound on the von Mangoldt sum over integers $1 \le n \le m$ not coprime to $q$. -/
theorem sum_vonMangoldt_not_coprime_le {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n ≤ (q : ℝ) * Real.log m := by
  refine (sum_vonMangoldt_filter_le_card_mul_log (S := q.primeFactors) hm
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) fun n _ hpp hncop ↦ ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hm)))
  · rcases (isPrimePow_nat_iff _).mp hpp with ⟨p, k, hp, hk, rfl⟩
    rw [minFac_prime_pow hp hk, Nat.mem_primeFactors]
    refine ⟨hp, ?_, by omega⟩
    by_contra hndvd; exact hncop ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
  · have hsub : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)

/-- Bound on the von Mangoldt sum over non-prime integers $1 \le n \le N$. -/
theorem sum_vonMangoldt_not_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n ≤ Real.sqrt N * Real.log N := by
  set Pset : Finset ℕ := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  refine (sum_vonMangoldt_filter_le_card_mul_log (S := Pset) hN
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun n hn hpp hnp ↦ ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hN)))
  · rcases (isPrimePow_nat_iff _).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hnp; exact hnp hp
    rw [minFac_prime_pow hp hk, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, Nat.le_sqrt.mpr ((sq p ▸ Nat.pow_le_pow_right hp.pos hk2).trans
      (Finset.mem_Icc.mp hn).2)⟩, hp⟩
  · have hcard : Pset.card ≤ Nat.sqrt N := (Finset.card_filter_le _ _).trans (by simp)
    exact (Nat.cast_le.mpr hcard).trans (by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le N)

/-- Parseval mean-square bound $\int_0^1 |S_N(\alpha)|^2\,d\alpha \le N (\log N)^2$. -/
theorem integral_zero_one_norm_primeExpSum_sq_le (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 ≤ (N : ℝ) * (Real.log N) ^ 2 := by
  have hexpand : ∀ α : ℝ, ((‖primeExpSum N α‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
          stdExp ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := fun α ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      primeExpSum_def, Nat.floor_natCast, star_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [star_mul', star_stdExp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    have hexp : stdExp ((n₁ : ℝ) * α) * stdExp (-((n₂ : ℝ) * α)) =
        stdExp ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := by
      rw [← stdExp_add]; congr 1; push_cast; ring
    calc _ = (ArithmeticFunction.vonMangoldt n₁ : ℂ) * (ArithmeticFunction.vonMangoldt n₂ : ℂ) *
              (stdExp ((n₁ : ℝ) * α) * stdExp (-((n₂ : ℝ) * α))) := by ring
      _ = _ := by rw [hexp]
  have hint_eq : ((∫ α in (0 : ℝ)..1, ‖primeExpSum N α‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 1,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 1]
    have hinner : (∑ n₂ ∈ Finset.Icc 1 N, ∫ α in (0 : ℝ)..1,
        ((ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) *
          stdExp ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α)) =
        ∑ n₂ ∈ Finset.Icc 1 N,
          if n₂ = n₁ then ((ArithmeticFunction.vonMangoldt n₁ ^ 2 : ℝ) : ℂ) else 0 :=
      Finset.sum_congr rfl fun n₂ _ ↦ by
        rw [intervalIntegral.integral_const_mul, integral_zero_one_stdExp_int]
        split_ifs with h1 h2 h2
        · subst h2; rw [mul_one, sq]
        · omega
        · omega
        · simp
    rw [hinner, Finset.sum_ite_eq' (Finset.Icc 1 N) n₁]; simp [hn₁]
  rw [Complex.ofReal_injective hint_eq]
  calc ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ^ 2
      ≤ ∑ _n ∈ Finset.Icc 1 N, (Real.log N) ^ 2 := Finset.sum_le_sum fun n hn ↦
        pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
            (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
            (by exact_mod_cast (Finset.mem_Icc.mp hn).2))) 2
    _ = (N : ℝ) * (Real.log N) ^ 2 := by simp

/-! ### Dirichlet kernel and cubic major-arc singular integral -/

/-- Unweighted Dirichlet exponential kernel $v_N(\beta) = \sum_{n=1}^N e(n \beta)$. -/
noncomputable def dirichletKernel (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, stdExp ((n : ℝ) * β)

/-- Defining equation for `PaperLib.CircleMethod.dirichletKernel`. -/
theorem dirichletKernel_def (N : ℕ) (β : ℝ) :
    dirichletKernel N β = ∑ n ∈ Finset.Icc 1 N, stdExp ((n : ℝ) * β) := by rfl

/-- At truncation $N = 0$, `PaperLib.CircleMethod.dirichletKernel` vanishes. -/
@[simp]
theorem dirichletKernel_zero (β : ℝ) : dirichletKernel 0 β = 0 := by
  simp [dirichletKernel_def]

/-- At frequency $\beta = 0$, `PaperLib.CircleMethod.dirichletKernel N 0` equals $N$. -/
@[simp]
theorem dirichletKernel_zero_freq (N : ℕ) : dirichletKernel N 0 = N := by
  simp [dirichletKernel_def]

/-- Continuity of `PaperLib.CircleMethod.dirichletKernel N`. -/
theorem continuous_dirichletKernel (N : ℕ) : Continuous (dirichletKernel N) := by
  rw [show dirichletKernel N = fun β ↦ ∑ n ∈ Finset.Icc 1 N, stdExp ((n : ℝ) * β) from
    funext (dirichletKernel_def N)]
  fun_prop

/-- $1$-periodicity of `PaperLib.CircleMethod.dirichletKernel N`. -/
theorem periodic_dirichletKernel (N : ℕ) : Function.Periodic (dirichletKernel N) 1 := by
  intro β; simp only [dirichletKernel_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (β + 1) = (n : ℝ) * β + (n : ℕ) by ring, stdExp_add, stdExp_natCast, mul_one]

/-- Trivial upper bound $\|v_N(\beta)\| \le N$. -/
theorem norm_dirichletKernel_le (N : ℕ) (β : ℝ) : ‖dirichletKernel N β‖ ≤ N := by
  rw [dirichletKernel_def]
  calc ‖∑ n ∈ Finset.Icc 1 N, stdExp ((n : ℝ) * β)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖stdExp ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp

private lemma distInt_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    Real.distInt β = |β| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int β 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq β
  rw [hm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| - |β| ≤ |β - (m : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (m : ℝ) β
      rw [abs_sub_comm] at this
      linarith
    linarith

private lemma norm_dirichletKernel_le_inv_abs {N : ℕ} {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖dirichletKernel N β‖ ≤ |β|⁻¹ := by
  have heq : dirichletKernel N β = ∑ k ∈ Finset.Ioc (0 : ℤ) (N : ℤ), stdExp ((k : ℝ) * β) := by
    rw [dirichletKernel_def]
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ))
      (fun n hn ↦ Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
        by have := (Finset.mem_Icc.mp hn).2; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun k hk ↦ ⟨k.toNat, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hk).1; omega,
        by have := (Finset.mem_Ioc.mp hk).2; omega⟩,
        Int.toNat_of_nonneg (by have := (Finset.mem_Ioc.mp hk).1; omega)⟩)
      fun _ _ ↦ by simp
  rw [heq]
  have hcap := norm_sum_Ioc_stdExp_le_expSumCap (Int.natCast_nonneg N) β
  have hdist : Real.distInt β = |β| := distInt_eq_abs_of_abs_le_half hβ
  have hdist_pos : 0 < Real.distInt β := hdist ▸ abs_pos.mpr hβ0
  exact hcap.trans (hdist ▸ Real.expSumCap_le_inv_distInt hdist_pos)

/-- Exact evaluation $\int_{-1/2}^{1/2} v_N(\beta)^3 e(-N\beta)\,d\beta = \frac{(N-1)(N-2)}{2}$
for $N \ge 3$. -/
theorem integral_dirichletKernel_cube {N : ℕ} (hN : 3 ≤ N) :
    ∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)) =
      ((((N - 1) * (N - 2) : ℕ) : ℝ) / 2 : ℂ) := by
  have hper : Function.Periodic (fun β : ℝ ↦ dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))) 1 :=
    fun β ↦ by
      dsimp only; rw [periodic_dirichletKernel N β,
        show -((N : ℝ) * (β + 1)) = -((N : ℝ) * β) - ((N : ℤ) : ℝ) by push_cast; ring,
        stdExp_sub_intCast]
  have hshift := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, zero_add] at hshift
  rw [hshift]
  have hexpand : ∀ β : ℝ, dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)) =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * β) := fun β ↦ by
    rw [dirichletKernel_def, pow_three]; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦
      Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [← stdExp_add, ← stdExp_add, ← stdExp_add]; congr 1; push_cast; ring
  simp_rw [hexpand]
  have hstep :
      (∫ β in (0 : ℝ)..1, ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        stdExp (((((n₁ + n₂ + n₃ : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * β)) =
      ((∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        if n₁ + n₂ + n₃ = N then (1 : ℕ) else 0 : ℕ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 1]
    simp_rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
        (by fun_prop : Continuous _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
    rw [integral_zero_one_stdExp_int]; split_ifs with h1 h2 h2
    · simp
    · exact absurd (Int.ofNat.inj (sub_eq_zero.mp h1)) h2
    · exact absurd (sub_eq_zero.mpr (congrArg Nat.cast h2)) h1
    · simp
  rw [hstep]
  have hcount :
      (∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
        if n₁ + n₂ + n₃ = N then (1 : ℕ) else 0) * 2 = (N - 1) * (N - 2) := by
    have hinner1 : ∀ n₁ ∈ Finset.Icc 1 N,
        (∑ n₂ ∈ Finset.Icc 1 N, ∑ n₃ ∈ Finset.Icc 1 N,
          if n₁ + n₂ + n₃ = N then (1 : ℕ) else 0) = if n₁ ≤ N - 2 then N - 1 - n₁ else 0 := by
      intro n₁ hn₁; have h1 : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁).1
      have h2 : ∀ n₂ ∈ Finset.Icc 1 N,
          (∑ n₃ ∈ Finset.Icc 1 N, if n₁ + n₂ + n₃ = N then (1 : ℕ) else 0) =
            if n₁ + n₂ < N then 1 else 0 := fun n₂ hn₂ ↦ by
        have hn₂1 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
        rw [Finset.sum_boole]; split_ifs with hlt
        · rw [show (Finset.Icc 1 N).filter (fun n₃ ↦ n₁ + n₂ + n₃ = N) = {N - (n₁ + n₂)} by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega]; simp
        · rw [show (Finset.Icc 1 N).filter (fun n₃ ↦ n₁ + n₂ + n₃ = N) = ∅ by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
            omega]; simp
      rw [Finset.sum_congr rfl h2, Finset.sum_boole]; split_ifs with hle
      · rw [show (Finset.Icc 1 N).filter (fun n₂ ↦ n₁ + n₂ < N) = Finset.Icc 1 (N - 1 - n₁) by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]; simp
      · rw [show (Finset.Icc 1 N).filter (fun n₂ ↦ n₁ + n₂ < N) = ∅ by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega]; simp
    rw [Finset.sum_congr rfl hinner1, ← Finset.sum_filter,
      show (Finset.Icc 1 N).filter (fun n₁ ↦ n₁ ≤ N - 2) = Finset.Icc 1 (N - 2) by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    have htri : ∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, (M + 1 - j)) * 2 = (M + 1) * M := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        have hstep_sum : ∀ j ∈ Finset.Icc 1 M, M + 1 + 1 - j = (M + 1 - j) + 1 := fun j hj ↦ by
          have := (Finset.mem_Icc.mp hj).2; omega
        rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
          show ∑ j ∈ Finset.Icc 1 M, (M + 1 + 1 - j) =
            (∑ j ∈ Finset.Icc 1 M, (M + 1 - j)) + M by
            rw [Finset.sum_congr rfl hstep_sum, Finset.sum_add_distrib]; simp,
          show M + 1 + 1 - (M + 1) = 1 by omega]; nlinarith
    have hM : N - 1 = (N - 2) + 1 := by omega
    conv_lhs => rw [hM]
    simpa [hM] using htri (N - 2)
  rw [eq_div_iff (two_ne_zero : (2 : ℂ) ≠ 0)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_natCast, Complex.ofReal_mul] using
    congrArg (fun n : ℕ ↦ (n : ℂ)) hcount

/-- Tail bound on $[-1/2, 1/2] \setminus [-r, r]$ for $\int v_N(\beta)^3 e(-N\beta)\,d\beta$. -/
theorem norm_integral_dirichletKernel_cube_tail_le {N : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))) -
      (∫ β in (-r)..r, dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β)))‖ ≤ r⁻¹ ^ 2 := by
  set F : ℝ → ℂ := fun β ↦ dirichletKernel N β ^ 3 * stdExp (-((N : ℝ) * β))
  have hF_cont : Continuous F := ((continuous_dirichletKernel N).pow 3).mul (by fun_prop)
  have hsplit : (∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), F β) - (∫ β in (-r)..r, F β) =
      (∫ β in (-(1 / 2 : ℝ))..(-r), F β) + (∫ β in r..(1 / 2 : ℝ), F β) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) (-r))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-r) r)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) r)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) r (1 / 2 : ℝ))
    rw [← h1] at h2; linear_combination -h2
  rw [hsplit]
  have hcont_m3 : ContinuousOn (fun β : ℝ ↦ β ^ (-3 : ℤ)) (Set.uIcc r (1 / 2)) := by
    rw [Set.uIcc_of_le hr]
    exact continuousOn_id.zpow₀ (-3) fun β hβ ↦ Or.inl (show β ≠ 0 by linarith [hβ.1])
  have hint_m3 : IntervalIntegrable (fun β : ℝ ↦ β ^ (-3 : ℤ)) MeasureTheory.volume r (1 / 2) :=
    hcont_m3.intervalIntegrable
  have hpos_int : ∫ β in r..(1 / 2 : ℝ), β ^ (-3 : ℤ) = (1 / 2 : ℝ) * (r⁻¹ ^ 2 - 4) := by
    have hG_cont : ContinuousOn (fun β : ℝ ↦ -(1 / 2 : ℝ) * β ^ (-2 : ℤ)) (Set.Icc r (1 / 2)) :=
      continuousOn_const.mul
        (continuousOn_id.zpow₀ (-2) fun β hβ ↦ Or.inl (show β ≠ 0 by linarith [hβ.1]))
    have hG_deriv : ∀ β ∈ Set.Ioo r (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ (-2 : ℤ)) (β ^ (-3 : ℤ)) β := fun β hβ ↦ by
      have hd := (hasDerivAt_zpow (-2 : ℤ) β (Or.inl (by linarith [hβ.1]))).const_mul (-(1 / 2 : ℝ))
      convert hd using 1; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hG_cont hG_deriv hint_m3,
      zpow_neg, zpow_neg, zpow_two, zpow_two]
    field_simp [hr0.ne']; ring
  have hside : ∀ s : ℝ, |s| = 1 → ‖∫ β in r..(1 / 2 : ℝ), F (s * β)‖ ≤ (1 / 2 : ℝ) * r⁻¹ ^ 2 := by
    intro s hs
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, abs_zero] at hs; norm_num at hs
    have hbd : ∀ β ∈ Set.Ioc r (1 / 2 : ℝ), ‖F (s * β)‖ ≤ β ^ (-3 : ℤ) := fun β hβ ↦ by
      have hβ_pos : 0 < β := lt_of_lt_of_le hr0 hβ.1.le
      have habs : |s * β| = β := by rw [abs_mul, hs, one_mul, abs_of_pos hβ_pos]
      have hnorm : ‖dirichletKernel N (s * β)‖ ≤ β⁻¹ := by
        simpa [habs] using norm_dirichletKernel_le_inv_abs
          (mul_ne_zero hs0 hβ_pos.ne') (by rw [habs]; exact hβ.2)
      dsimp [F]; rw [norm_mul, norm_pow, norm_stdExp, mul_one, zpow_neg,
        show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 3
    calc ‖∫ β in r..(1 / 2 : ℝ), F (s * β)‖
        ≤ ∫ β in r..(1 / 2 : ℝ), β ^ (-3 : ℤ) :=
          intervalIntegral.norm_integral_le_of_norm_le hr (Filter.Eventually.of_forall hbd) hint_m3
      _ = (1 / 2 : ℝ) * (r⁻¹ ^ 2 - 4) := hpos_int
      _ ≤ (1 / 2 : ℝ) * r⁻¹ ^ 2 := by linarith
  have hright : ‖∫ β in r..(1 / 2 : ℝ), F β‖ ≤ (1 / 2 : ℝ) * r⁻¹ ^ 2 := by
    simpa using hside 1 (by norm_num)
  have hleft : ‖∫ β in (-(1 / 2 : ℝ))..(-r), F β‖ ≤ (1 / 2 : ℝ) * r⁻¹ ^ 2 := by
    rw [← intervalIntegral.integral_comp_neg F (a := r) (b := (1 / 2 : ℝ))]
    simpa using hside (-1) (by norm_num)
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(-r), F β) + (∫ β in r..(1 / 2 : ℝ), F β)‖
      ≤ ‖∫ β in (-(1 / 2 : ℝ))..(-r), F β‖ + ‖∫ β in r..(1 / 2 : ℝ), F β‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * r⁻¹ ^ 2 + (1 / 2 : ℝ) * r⁻¹ ^ 2 := add_le_add hleft hright
    _ = r⁻¹ ^ 2 := by ring

/-! ### Siegel–Walfisz major-arc approximation -/

/-- Reduced-residue exponential sum evaluation $\sum_{\gcd(r, q)=1} e(r m / q) = c_q(m)$. -/
theorem sum_coprime_stdExp_div_eq_ramanujan {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), stdExp ((r : ℝ) * (m : ℝ) / q) =
      (ZMod.intRamanujanSum q m : ℂ) := by
  let _ : NeZero q := ⟨by omega⟩
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ZMod.ramanujanSum_eq_sum_coprime]
  refine Finset.sum_nbij (fun r : ℕ ↦ r % q) ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hcop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    exact hcop.symm.gcd_eq_one
  · intro r₁ hr₁ r₂ hr₂ hmod
    rcases Finset.mem_filter.mp hr₁ with ⟨hI₁, _⟩
    rcases Finset.mem_filter.mp hr₂ with ⟨hI₂, _⟩
    rcases Finset.mem_Icc.mp hI₁ with ⟨h1l, h1u⟩
    rcases Finset.mem_Icc.mp hI₂ with ⟨h2l, h2u⟩
    dsimp only at hmod
    by_cases h1q : r₁ = q <;> by_cases h2q : r₂ = q
    · omega
    · rw [h1q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [h2q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_lt, hcop⟩
    rw [Finset.mem_range] at hx_lt
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, ?_⟩, Nat.mod_self q⟩
      rw [Nat.coprime_zero_left] at hcop
      simp [hcop]
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩,
        Nat.mod_eq_of_lt hx_lt⟩
  · intro r _
    rw [show (r : ℝ) * (m : ℝ) / q = (((m * (r : ℤ) : ℤ) : ℝ) / q) by push_cast; ring,
      stdExp_div_eq_stdAddChar]
    congr 1
    push_cast
    rw [ZMod.natCast_mod]

private lemma sum_coprime_stdExp_div_eq_moebius {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), stdExp ((r : ℝ) * (a : ℝ) / q) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have h := sum_coprime_stdExp_div_eq_ramanujan hq (a : ℤ)
  rw [ZMod.intRamanujanSum_of_coprime (by simpa [Int.gcd_natCast_natCast] using hcop)] at h
  exact h

private lemma abel_summation_Icc {N : ℕ} (hN : 1 ≤ N) (a b : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, a n * b n =
      (∑ n ∈ Finset.Icc 1 N, a n) * b N +
        ∑ m ∈ Finset.Icc 1 (N - 1), (∑ n ∈ Finset.Icc 1 m, a n) * (b m - b (m + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (1 + (k + 1)) = insert (1 + (k + 1)) (Finset.Icc 1 (1 + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit' : Finset.Icc 1 (1 + (k + 1) - 1) = insert (1 + k) (Finset.Icc 1 (1 + k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, Finset.sum_insert (by simp),
      hsplit', Finset.sum_insert (by simp)]
    rw [show 1 + k + 1 = 1 + (k + 1) by omega]; ring

/-- Siegel–Walfisz major-arc approximation for $S_N(a/q + \beta)$ when $q \le (\log N)^B$ and
$|\beta| \le (\log N)^B / (q N)$. -/
theorem exists_primeExpSum_majorArc_dirichletKernel_bound {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    ∃ (N₀ : ℕ) (C : ℝ), 3 ≤ N₀ ∧ 0 < C ∧ ∀ (N q a : ℕ) (β : ℝ),
      N₀ ≤ N → 1 ≤ q → (q : ℝ) ≤ (Real.log N) ^ B → Nat.Coprime a q →
      |β| ≤ (Real.log N) ^ B / ((q : ℝ) * N) →
      ‖primeExpSum N ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β‖ ≤
        C * (N : ℝ) / (Real.log N) ^ D := by
  set E : ℝ := D + 2 * B + 2
  obtain ⟨Csw, hCsw_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap (E + 1) (by positivity)
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    rpow_log_le_const_mul_rpow (B := E + 2) (δ := 1 / 4) (by positivity) (by norm_num)
  set N₀ : ℕ := max 10 (max (Nat.ceil (Real.exp (2 ^ (B + 1)))) (Nat.ceil (K₁ ^ 4)))
  set C₁ : ℝ := 3 + Csw * (2 : ℝ) ^ (E + 1)
  refine ⟨N₀, 9 * C₁, by omega, by positivity, fun N q a β hN hq hq_le hcop hβ ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < N := by positivity
  have h2Bp1_le : (2 : ℝ) ^ (B + 1) ≤ Real.log N := by
    have h1 : Real.exp (2 ^ (B + 1)) ≤ N := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right 10 _)).trans hN)
    rw [← Real.log_exp ((2 : ℝ) ^ (B + 1))]; exact Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge2 : 2 ≤ Real.log N := by
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith
  have hlogN_pos : 0 < Real.log N := by linarith
  have hlog_pow_le_sqrt : (Real.log N) ^ (E + 2) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hN4 : K₁ ^ 4 ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right 10 _)).trans hN)
    have hK₁_le : K₁ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc K₁ = (K₁ ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast K₁ 4, ← Real.rpow_mul hK₁_pos.le]; norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hN4 (by norm_num)
    calc (Real.log N) ^ (E + 2) ≤ K₁ * (N : ℝ) ^ (1 / 4 : ℝ) := hK₁ N hN1
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hK₁_le (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  let u : ℕ → ℂ := fun n ↦
    (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (a : ℝ) / q) -
      (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  have hdiff_eq : primeExpSum N ((a : ℝ) / q + β) -
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * dirichletKernel N β =
      ∑ n ∈ Finset.Icc 1 N, u n * stdExp ((n : ℝ) * β) := by
    rw [primeExpSum_def, Nat.floor_natCast, dirichletKernel_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [u]
    rw [show (n : ℝ) * ((a : ℝ) / q + β) = (n : ℝ) * (a : ℝ) / q + (n : ℝ) * β by ring,
      stdExp_add]; ring
  have herr : ∀ m ∈ Finset.Icc 1 N,
      ‖∑ n ∈ Finset.Icc 1 m, u n‖ ≤ C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1) := by
    intro m hm; rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hmu_div : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
      exact div_le_one_of_le₀ ((abs_moebius_le_one q).trans
        (by exact_mod_cast Nat.totient_pos.mpr hq)) (by positivity)
    by_cases hsmall : (m : ℝ) ≤ (N : ℝ) / (Real.log N) ^ (E + 2)
    · have hsum_le : ‖∑ n ∈ Finset.Icc 1 m, u n‖ ≤ (m : ℝ) * (Real.log N + 1) := by
        calc ‖∑ n ∈ Finset.Icc 1 m, u n‖ ≤ ∑ n ∈ Finset.Icc 1 m, ‖u n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 m, (Real.log N + 1) := Finset.sum_le_sum fun n hn ↦ by
              have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
                ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
                  (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
                  (by exact_mod_cast (Finset.mem_Icc.mp hn).2.trans hmN))
              calc ‖u n‖ ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
                      stdExp ((n : ℝ) * (a : ℝ) / q)‖ +
                    ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ := norm_sub_le _ _
                _ ≤ Real.log N + 1 := by
                    rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; linarith
          _ = (m : ℝ) * (Real.log N + 1) := by simp; ring
      have hC₁2 : 2 ≤ C₁ := by
        dsimp [C₁]; linarith [mul_pos hCsw_pos (Real.rpow_pos_of_pos two_pos (E + 1))]
      calc ‖∑ n ∈ Finset.Icc 1 m, u n‖ ≤ (m : ℝ) * (2 * Real.log N) := by nlinarith
        _ ≤ ((N : ℝ) / (Real.log N) ^ (E + 2)) * (2 * Real.log N) :=
            mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = 2 * (N : ℝ) / (Real.log N) ^ (E + 1) := by
            rw [show E + 2 = (E + 1) + 1 by ring, Real.rpow_add hlogN_pos, Real.rpow_one]
            field_simp [hlogN_pos.ne']
        _ ≤ C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hC₁2 hN_pos.le) (by positivity)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [E]; linarith))
    · push Not at hsmall
      have hm_gt_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) < (m : ℝ) := by
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (Real.log N) ^ (E + 2) := by
          rw [le_div_iff₀ (by positivity)]
          calc (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log N) ^ (E + 2)
              ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_pow_le_sqrt (by positivity)
            _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        linarith
      have hm3 : 3 ≤ m := by
        have hN10 : 10 ≤ N := (le_max_left 10 _).trans hN
        have h9 : (9 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 9 < N)
        have h3 : (3 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num; linarith
        exact_mod_cast (by linarith : (3 : ℝ) ≤ m)
      have hlogm_ge : Real.log N / 2 ≤ Real.log m := by
        have h := Real.log_le_log (by positivity) hm_gt_sqrt.le
        rw [Real.log_rpow hN_pos] at h; linarith
      have hlogm_pos : 0 < Real.log m := by linarith
      have hq_le_m : (q : ℝ) ≤ (Real.log m) ^ (E + 1) := by
        have h2B : (2 : ℝ) ^ B ≤ Real.log m := by
          have := h2Bp1_le; rw [Real.rpow_add two_pos, Real.rpow_one] at this; linarith
        calc (q : ℝ) ≤ (Real.log N) ^ B := hq_le
          _ ≤ (2 * Real.log m) ^ B := Real.rpow_le_rpow hlogN_pos.le (by linarith) hB.le
          _ = (2 : ℝ) ^ B * (Real.log m) ^ B := Real.mul_rpow (by norm_num) hlogm_pos.le
          _ ≤ Real.log m * (Real.log m) ^ B := mul_le_mul_of_nonneg_right h2B (by positivity)
          _ = (Real.log m) ^ (B + 1) := by rw [Real.rpow_add hlogm_pos, Real.rpow_one, mul_comm]
          _ ≤ (Real.log m) ^ (E + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [E]; linarith)
      have hsplit_u : ∑ n ∈ Finset.Icc 1 m, u n =
          (∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ ¬ Nat.Coprime n q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (a : ℝ) / q)) +
          ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            stdExp ((r : ℝ) * (a : ℝ) / q) *
              (((∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ n % q = r % q),
                  ArithmeticFunction.vonMangoldt n) - (m : ℝ) / q.totient : ℝ) : ℂ) := by
        have hsub : ∑ n ∈ Finset.Icc 1 m, u n =
            (∑ n ∈ Finset.Icc 1 m,
              (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (a : ℝ) / q)) -
              (m : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const]; simp
        rw [hsub, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun n ↦ Nat.Coprime n q)]
        have hcop_sum :
            (∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ Nat.Coprime n q),
              (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (a : ℝ) / q)) =
            ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
              stdExp ((r : ℝ) * (a : ℝ) / q) *
                ((∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ n % q = r % q),
                    ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
          let f : ℕ → ℕ := fun n ↦ if n % q = 0 then q else n % q
          have hmaps : ∀ n ∈ (Finset.Icc 1 m).filter (fun n ↦ Nat.Coprime n q),
              f n ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q) := fun n hn ↦ by
            have hmc : Nat.Coprime (n % q) q := by
              rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
              exact (Finset.mem_filter.mp hn).2.symm.gcd_eq_one
            dsimp [f]; split_ifs with h0
            · rw [h0, Nat.coprime_zero_left] at hmc
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by simp [hmc]⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.mod_lt n (by omega)).le⟩, hmc⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rcases Finset.mem_filter.mp hr with ⟨hrIcc, hrcop⟩
          rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrq⟩
          have hfib : ((Finset.Icc 1 m).filter (fun n ↦ Nat.Coprime n q)).filter (fun n ↦ f n = r) =
              (Finset.Icc 1 m).filter (fun n ↦ n % q = r % q) := by
            ext n; simp only [Finset.mem_filter]
            refine ⟨fun ⟨⟨hnI, _⟩, hfn⟩ ↦ ⟨hnI, ?_⟩, fun ⟨hnI, hmod⟩ ↦ ⟨⟨hnI, ?_⟩, ?_⟩⟩
            · dsimp [f] at hfn; split_ifs at hfn with h0
              · rw [← hfn, h0, Nat.mod_self]
              · rw [← hfn, Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))]
            · have hrc : Nat.Coprime (r % q) q := by
                rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]; exact hrcop.symm.gcd_eq_one
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]; exact hrc.gcd_eq_one
            · dsimp [f]; split_ifs with h0
              · rw [h0] at hmod; by_contra hne
                rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
              · rw [hmod]; by_cases hr_eq : r = q
                · subst hr_eq; rw [Nat.mod_self] at hmod; exact absurd hmod h0
                · exact Nat.mod_eq_of_lt (by omega)
          rw [hfib, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hmod : n % q = r % q := (Finset.mem_filter.mp hn).2
          have hstd : stdExp ((n : ℝ) * (a : ℝ) / q) = stdExp ((r : ℝ) * (a : ℝ) / q) := by
            rcases Int.ModEq.dvd (by exact_mod_cast hmod.symm : (r : ℤ) ≡ (n : ℤ) [ZMOD (q : ℤ)])
              with ⟨t, ht⟩
            have htr : (n : ℝ) - (r : ℝ) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
            have heq : (n : ℝ) * (a : ℝ) / q =
                (r : ℝ) * (a : ℝ) / q + ((t * (a : ℤ) : ℤ) : ℝ) := by
              have hq0 : (q : ℝ) ≠ 0 := by positivity
              push_cast; field_simp [hq0]; linear_combination htr * (a : ℝ)
            rw [heq, stdExp_add_intCast]
          rw [hstd, mul_comm]
        have hmu_eq : (m : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) =
            ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
              stdExp ((r : ℝ) * (a : ℝ) / q) * (((m : ℝ) / q.totient : ℝ) : ℂ) := by
          rw [← Finset.sum_mul, sum_coprime_stdExp_div_eq_moebius hq hcop]; push_cast; ring
        rw [hcop_sum, hmu_eq, add_comm, add_sub_assoc]
        congr 1; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_sub, mul_sub]
      rw [hsplit_u]
      have hncop_bd : ‖∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ ¬ Nat.Coprime n q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (a : ℝ) / q)‖ ≤
          (N : ℝ) / (Real.log N) ^ (D + B + 1) := by
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ ¬ Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
                rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
          _ ≤ (q : ℝ) * Real.log m := sum_vonMangoldt_not_coprime_le hq hm1
          _ ≤ (Real.log N) ^ B * Real.log N :=
              mul_le_mul hq_le (Real.log_le_log hm_pos (by exact_mod_cast hmN))
                hlogm_pos.le (by positivity)
          _ = (Real.log N) ^ (B + 1) := by rw [Real.rpow_add hlogN_pos, Real.rpow_one]
          _ ≤ (N : ℝ) / (Real.log N) ^ (D + B + 1) := by
              rw [le_div_iff₀ (by positivity), ← Real.rpow_add hlogN_pos]
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [E]; linarith)).trans
                (hlog_pow_le_sqrt.trans (by
                  conv_rhs => rw [← Real.rpow_one (N : ℝ)]
                  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
      have hcop_bd : ‖∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          stdExp ((r : ℝ) * (a : ℝ) / q) *
            (((∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ n % q = r % q),
                ArithmeticFunction.vonMangoldt n) - (m : ℝ) / q.totient : ℝ) : ℂ)‖ ≤
          (Csw * (2 : ℝ) ^ (E + 1)) * (N : ℝ) / (Real.log N) ^ (D + B + 1) := by
        have hqE : (q : ℝ) / (Real.log N) ^ (E + 1) ≤ 1 / (Real.log N) ^ (D + B + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (q : ℝ) * (Real.log N) ^ (D + B + 1)
              ≤ (Real.log N) ^ B * (Real.log N) ^ (D + B + 1) :=
                mul_le_mul_of_nonneg_right hq_le (by positivity)
            _ = (Real.log N) ^ (B + (D + B + 1)) := (Real.rpow_add hlogN_pos _ _).symm
            _ ≤ (Real.log N) ^ (E + 1) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [E]; linarith)
        calc _ ≤ ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
                Csw * (m : ℝ) / (Real.log m) ^ (E + 1) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
                rw [norm_mul, norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
                exact hSW m q r hm3 hq hq_le_m (Finset.mem_filter.mp hr).2)
          _ ≤ (q : ℝ) * (Csw * (N : ℝ) / (Real.log N / 2) ^ (E + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))
                (div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hmN) hCsw_pos.le) (by positivity)
                  (Real.rpow_le_rpow (by positivity) hlogm_ge (by positivity)))
                (by positivity) (by positivity)
          _ = Csw * (2 : ℝ) ^ (E + 1) * (N : ℝ) * ((q : ℝ) / (Real.log N) ^ (E + 1)) := by
              rw [Real.div_rpow hlogN_pos.le zero_le_two]; field_simp [hlogN_pos.ne']
          _ ≤ Csw * (2 : ℝ) ^ (E + 1) * (N : ℝ) * (1 / (Real.log N) ^ (D + B + 1)) :=
              mul_le_mul_of_nonneg_left hqE (by positivity)
          _ = (Csw * (2 : ℝ) ^ (E + 1)) * (N : ℝ) / (Real.log N) ^ (D + B + 1) := by ring
      refine (norm_add_le _ _).trans ((add_le_add hncop_bd hcop_bd).trans ?_)
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity); dsimp [C₁]; nlinarith
  rw [hdiff_eq, abel_summation_Icc (by omega : 1 ≤ N) u (fun n ↦ stdExp ((n : ℝ) * β))]
  have hterm1 : ‖(∑ n ∈ Finset.Icc 1 N, u n) * stdExp ((N : ℝ) * β)‖ ≤
      C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1) := by
    rw [norm_mul, norm_stdExp, mul_one]; exact herr N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hterm2 : ‖∑ m ∈ Finset.Icc 1 (N - 1),
      (∑ n ∈ Finset.Icc 1 m, u n) * (stdExp ((m : ℝ) * β) - stdExp (((m + 1 : ℕ) : ℝ) * β))‖ ≤
      (N : ℝ) * (2 * Real.pi * |β|) * (C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1)) := by
    calc _ ≤ ∑ _m ∈ Finset.Icc 1 (N - 1),
              (C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1)) * (2 * Real.pi * |β|) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ by
              rw [norm_mul]
              have hstep : ‖stdExp ((m : ℝ) * β) - stdExp (((m + 1 : ℕ) : ℝ) * β)‖ ≤
                  2 * Real.pi * |β| := (norm_stdExp_sub_stdExp_le _ _).trans_eq (by
                congr 1; push_cast
                rw [show (m : ℝ) * β - ((m : ℝ) + 1) * β = -β by ring, abs_neg])
              exact mul_le_mul (herr m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
                (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le N 1)⟩))
                hstep (norm_nonneg _) (by positivity))
      _ = ((N - 1 : ℕ) : ℝ) * ((C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1)) *
            (2 * Real.pi * |β|)) := by simp
      _ ≤ (N : ℝ) * (2 * Real.pi * |β|) * (C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1)) := by
          have hNm1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
          nlinarith [show 0 ≤ C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1) * (2 * Real.pi * |β|) by
            positivity]
  have hNβ : (N : ℝ) * |β| ≤ (Real.log N) ^ B := by
    calc (N : ℝ) * |β| ≤ (N : ℝ) * ((Real.log N) ^ B / ((q : ℝ) * N)) :=
          mul_le_mul_of_nonneg_left hβ hN_pos.le
      _ = (Real.log N) ^ B / (q : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ (Real.log N) ^ B := div_le_self (by positivity) (by exact_mod_cast hq)
  have hfactor : 1 + 2 * Real.pi * ((N : ℝ) * |β|) ≤ 9 * (Real.log N) ^ B := by
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have h1B : (1 : ℝ) ≤ (Real.log N) ^ B := Real.one_le_rpow (by linarith) hB.le
    nlinarith [mul_nonneg hN_pos.le (abs_nonneg β)]
  have hpow_split : (Real.log N) ^ (D + B + 1) =
      (Real.log N) ^ B * (Real.log N) ^ D * Real.log N := by
    rw [show D + B + 1 = B + D + 1 by ring, Real.rpow_add hlogN_pos, Real.rpow_add hlogN_pos,
      Real.rpow_one]
  calc _ ≤ (1 + 2 * Real.pi * ((N : ℝ) * |β|)) * (C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1)) := by
        refine (norm_add_le _ _).trans ?_; linarith
    _ ≤ (9 * (Real.log N) ^ B) * (C₁ * (N : ℝ) / (Real.log N) ^ (D + B + 1)) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = (9 * C₁ * (N : ℝ) / (Real.log N) ^ D) / Real.log N := by
        rw [hpow_split]; field_simp [hlogN_pos.ne']
    _ ≤ 9 * C₁ * (N : ℝ) / (Real.log N) ^ D := div_le_self (by positivity) (by linarith)

end PaperLib.CircleMethod
