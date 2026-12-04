module

public import PaperLib.NumberTheory.Sieve.LinearSieveDensity
public import PaperLib.NumberTheory.Sieve.LinearSieveFunctions
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

import PaperLib.NumberTheory.Sieve.LinearSieveIntegrals
import PaperLib.NumberTheory.Sieve.BetaSieveLemma
import PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.Davenport


/-!
# Selberg's Parity-Barrier Sharpness Witness at $s = 2$

This module formalizes Selberg's parity-barrier sharpness witness at sifting exponent $s = 2$
($D = z^2$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For the nonnegative even-parity sequence $a(n) = (1 + \lambda(n)) / 2$ on $[1, x]$ (where
$\lambda$ is the Liouville function) sifted by $P(x) = \prod_{p < \sqrt{x} + 1} p$ with
$X = x / 2$, $g(d) = 1 / d$, $z = \sqrt{x} + 1$, and $D = x^{1 - \varepsilon}$:
- $a(n) \ge 0$ for all $n \ge 1$;
- for every $x \ge 2$, the sifted sum over $[1, x]$ equals $1$;
- for every $\varepsilon \in (0, 1/2)$ and $A > 0$, there exists $C > 0$ such that the total
  remainder over $d \mid P(x)$ with $d < x^{1 - \varepsilon}$ is at most
  $C x / (\log x)^A$ for all $x \ge 2$; and
- the ratio of the sifted sum to $(x / 2) \prod_{p \mid P(x)} (1 - g(p))$ tends to $0$ as
  $x \to \infty$, while $(x / 2) \prod_{p \mid P(x)} (1 - g(p)) / (x / \log x) \to e^{-\gamma}$,
  confirming that `Nat.linearSievef 2 = 0` cannot be improved without additional bilinear
  information.

## Main declarations

- `Nat.exists_selberg_parity_barrier_witness`: Selberg's parity-barrier sharpness witness at
  $s = 2$.
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Set Topology
open scoped ArithmeticFunction.Moebius

namespace Nat
/-! ### Selberg's Parity-Barrier Sharpness Witness at $s = 2$ -/

private lemma isSquare_mul_iff_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Nat.Coprime a b) : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
  simp only [Nat.isSquare_iff_even_factorization, Nat.factorization_mul ha hb, Finsupp.coe_add,
    Pi.add_apply]
  refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun ⟨ha', hb'⟩ p hp ↦ (ha' p hp).add (hb' p hp)⟩
  · by_cases hpb : p ∣ b
    · have hpa : ¬ p ∣ a := fun hd ↦ hp.not_dvd_one (hab ▸ Nat.dvd_gcd hd hpb)
      rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Even.zero
    · simpa [Nat.factorization_eq_zero_of_not_dvd hpb] using h p hp
  · by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun hd ↦ hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hpb]; exact Even.zero
    · simpa [Nat.factorization_eq_zero_of_not_dvd hpa] using h p hp

private lemma isSquare_prime_pow_iff {p i : ℕ} (hp : p.Prime) : IsSquare (p ^ i) ↔ Even i := by
  rw [Nat.isSquare_iff_even_factorization]
  refine ⟨fun h ↦ by simpa [hp.factorization_pow] using h p hp, fun hi q hq ↦ ?_⟩
  by_cases hqp : q = p
  · subst hqp; simpa [hp.factorization_pow] using hi
  · rw [hp.factorization_pow, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqp]
    exact Even.zero

private lemma liouville_eq_sum_divisors_isSquare_moebius (n : ℕ) :
    ArithmeticFunction.liouville n =
      ∑ d ∈ n.divisors, if IsSquare d then ArithmeticFunction.moebius (n / d) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  let sqChar : ArithmeticFunction ℤ :=
    ⟨fun d ↦ if d = 0 then 0 else if IsSquare d then 1 else 0, by simp⟩
  have hsq_mult : sqChar.IsMultiplicative := by
    refine ⟨by simp [sqChar], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha; · simp [sqChar]
    rcases eq_or_ne b 0 with rfl | hb; · simp [sqChar]
    simp only [sqChar, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ↓reduceIte]
    have hiff := isSquare_mul_iff_of_coprime ha hb hab
    by_cases h1 : IsSquare a <;> by_cases h2 : IsSquare b <;> simp [hiff, h1, h2]
  have heq : ArithmeticFunction.liouville = ArithmeticFunction.moebius * sqChar := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      ArithmeticFunction.liouville ArithmeticFunction.isMultiplicative_liouville
      (ArithmeticFunction.moebius * sqChar)
      (ArithmeticFunction.isMultiplicative_moebius.mul hsq_mult)).mpr fun p i hp ↦ ?_
    have hliou : ArithmeticFunction.liouville (p ^ i) = (-1 : ℤ) ^ i := by
      induction i with
      | zero => simp [ArithmeticFunction.liouville_apply_one]
      | succ j ih =>
        rw [pow_succ, ArithmeticFunction.liouville_apply_mul, ih,
          ArithmeticFunction.liouville_apply hp.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp, pow_one, pow_succ]
    rw [hliou, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun d e ↦ ArithmeticFunction.moebius d * sqChar e),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hpow_div : ∀ k ∈ Finset.range (i + 1), p ^ i / p ^ k = p ^ (i - k) := fun k hk ↦
      Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp.pos
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hpow_div k hk]]
    cases i with
    | zero => simp [sqChar]
    | succ j =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, ArithmeticFunction.moebius_apply_one,
        one_mul, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
        ArithmeticFunction.moebius_apply_prime hp]
      have hzero : ∑ k ∈ Finset.range j,
          ArithmeticFunction.moebius (p ^ (j + 1 - k)) * sqChar (p ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have h2 : 2 ≤ j + 1 - k := by have := Finset.mem_range.mp hk; omega
          rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
            ite_eq_right_iff.mpr (by omega), zero_mul]
      rw [hzero, zero_add]
      have hsq_j : sqChar (p ^ j) = if Even j then 1 else 0 := by
        simp [sqChar, hp.ne_zero, isSquare_prime_pow_iff hp]
      have hsq_j1 : sqChar (p ^ (j + 1)) = if Even (j + 1) then 1 else 0 := by
        simp [sqChar, hp.ne_zero, isSquare_prime_pow_iff hp]
      rw [hsq_j, hsq_j1]
      by_cases hj : Even j
      · have hj1 : ¬ Even (j + 1) := Nat.even_add_one.not.mpr (not_not.mpr hj)
        simp [hj, hj1, hj.neg_one_pow, pow_succ]
      · have hj1 : Even (j + 1) := Nat.even_add_one.mpr hj
        simp [hj, hj1, (Nat.not_even_iff_odd.mp hj).neg_one_pow, pow_succ]
  have heval := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) heq
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d e ↦ ArithmeticFunction.moebius d * sqChar e)] at heval
  rw [heval]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  by_cases hsq : IsSquare d <;> simp [sqChar, hd0, hsq]

private lemma sum_Icc_liouville_eq (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ) =
      ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
        ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (ArithmeticFunction.moebius m : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors.filter IsSquare,
        (ArithmeticFunction.moebius (n / d) : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [liouville_eq_sum_divisors_isSquare_moebius, Int.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ ↦ ⟨p.1 ^ 2 * p.2, p.1 ^ 2⟩) ?_ ?_ ?_ ?_).symm
  · rintro ⟨k, m⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨hk1, _⟩, ⟨hm1, hm_le⟩⟩ := hp
    have hkm_le : (k ^ 2 * m : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor <| by
      push_cast; calc (k : ℝ) ^ 2 * (m : ℝ) ≤ (k : ℝ) ^ 2 * (x / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left ((Nat.le_floor_iff (by positivity)).mp hm_le) (by positivity)
        _ = x := mul_div_cancel₀ _ (by positivity)
    exact ⟨⟨Nat.mul_pos (pow_pos hk1 2) hm1, hkm_le⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,
        (Nat.mul_pos (pow_pos hk1 2) hm1).ne'⟩, ⟨k, sq k⟩⟩⟩
  · rintro ⟨k₁, m₁⟩ hp₁ ⟨k₂, m₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have hk : k₁ = k₂ := Nat.pow_left_injective two_ne_zero heq.2; subst hk
    have hk1 : 0 < k₁ ^ 2 := pow_pos (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1).1 2
    rw [Nat.mul_left_cancel hk1 heq.1]
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp
    obtain ⟨⟨hn1, hn_le⟩, ⟨⟨hdn, _⟩, ⟨k, hk_sq⟩⟩⟩ := hp
    rw [← sq] at hk_sq; subst hk_sq
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdn; omega
    obtain ⟨m, hm_eq⟩ := hdn
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm_eq; omega
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hn_le
    have hk_sq : (k : ℝ) ^ 2 ≤ x := by
      have : (k ^ 2 : ℝ) ≤ (k ^ 2 * m : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right (k ^ 2) hm1
      rw [← hm_eq] at this; linarith [show (k : ℝ) ^ 2 = ((k ^ 2 : ℕ) : ℝ) by push_cast; ring]
    have hm_le : m ≤ ⌊x / (k : ℝ) ^ 2⌋₊ := Nat.le_floor <| by
      rw [le_div_iff₀ (by positivity), show (m : ℝ) * (k : ℝ) ^ 2 = ((k ^ 2 * m : ℕ) : ℝ) by
        push_cast; ring, ← hm_eq]; exact hnx
    refine ⟨⟨k, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor
      (Real.le_sqrt_of_sq_le hk_sq)⟩, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩⟩, ?_⟩
    simp [hm_eq]
  · rintro ⟨k, m⟩ hp
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    simp [Nat.mul_div_cancel_left _ (pow_pos hk1 2)]

private lemma sum_Icc_inv_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      if a = 1 then 2 else 1 / ((a : ℝ) - 1) := by
  have hge2 : ∀ a₀ b₀ : ℕ, 2 ≤ a₀ →
      ∑ k ∈ Finset.Icc a₀ b₀, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a₀ : ℝ) - 1) := fun a₀ b₀ ha₀ ↦ by
    have ha₀_r : (2 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
    by_cases hab : b₀ < a₀
    · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty]
      exact div_nonneg zero_le_one (by linarith)
    push Not at hab
    have h1 : ∀ k ∈ Finset.Icc a₀ b₀,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := fun k hk ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha₀.trans (Finset.mem_Icc.mp hk).1
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have hsub_eq : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
        field_simp [hk0, hk1]; ring
      rw [hsub_eq]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have hIco : Finset.Icc a₀ b₀ = Finset.Ico a₀ (b₀ + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have htele : ∑ k ∈ Finset.Icc a₀ b₀, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        1 / ((a₀ : ℝ) - 1) - 1 / (b₀ : ℝ) := by
      rw [hIco, Finset.sum_Ico_eq_sum_range]
      have hs : ∀ j, (1 : ℝ) / (((a₀ + j : ℕ) : ℝ) - 1) - 1 / ((a₀ + j : ℕ) : ℝ) =
          1 / ((a₀ : ℝ) - 1 + j) - 1 / ((a₀ : ℝ) - 1 + (j + 1 : ℕ)) := fun j ↦ by
        push_cast; ring_nf
      rw [Finset.sum_congr rfl fun j _ ↦ hs j,
        Finset.sum_range_sub' (fun j ↦ (1 : ℝ) / ((a₀ : ℝ) - 1 + j))]
      rw [Nat.cast_sub (by omega : a₀ ≤ b₀ + 1)]; push_cast; ring_nf
    exact (Finset.sum_le_sum h1).trans (htele ▸ sub_le_self _ (by positivity))
  split_ifs with h
  · subst h; rcases b with _ | b
    · simp
    · have hsplit : Finset.Icc 1 (b + 1) = insert 1 (Finset.Icc 2 (b + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h2 := hge2 2 (b + 1) le_rfl; norm_num at h2 ⊢; linarith
  · exact hge2 a b (by omega)

private lemma exists_abs_sum_Icc_liouville_le (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ)| ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨C₀, hC₀_pos, hmoeb⟩ := ArithmeticFunction.exists_norm_sum_moebius_stdExp_le A hA
  let X₀ : ℝ := max (max 16 (Real.exp (2 ^ (1 / A)))) ((8 * A) ^ (8 * A))
  have hX₀_ge16 : 16 ≤ X₀ := (le_max_left 16 _).trans (le_max_left _ _)
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  let C_small : ℝ := (Real.log X₀) ^ A; let C_big : ℝ := 2 * C₀ * (2 : ℝ) ^ A + 2
  refine ⟨max C_small C_big, lt_max_of_lt_right (by positivity), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : x < X₀
  · have htriv : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.liouville n : ℝ)| ≤ x := calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(ArithmeticFunction.liouville n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n hn ↦ by
          have hn1 := (Finset.mem_Icc.mp hn).1
          rw [ArithmeticFunction.liouville_apply (by omega)]; simp
      _ = (⌊x⌋₊ : ℝ) := by simp
      _ ≤ x := Nat.floor_le hx_pos.le
    have hpow : (1 : ℝ) ≤ C_small / (Real.log x) ^ A := by
      rw [one_le_div (Real.rpow_pos_of_pos hlogx_pos A)]
      exact Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hsmall.le) hA.le
    calc _ ≤ x * (C_small / (Real.log x) ^ A) :=
          htriv.trans (le_mul_of_one_le_right hx_pos.le hpow)
      _ = C_small * x / (Real.log x) ^ A := by ring
      _ ≤ max C_small C_big * x / (Real.log x) ^ A := by gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hx16 : 16 ≤ x := hX₀_ge16.trans hsmall
    have hlog_ge2 : (2 : ℝ) ≤ (Real.log x) ^ A := by
      have h1 : 2 ^ (1 / A) ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr
        (((le_max_right 16 _).trans (le_max_left _ _)).trans hsmall)
      calc (2 : ℝ) = (2 ^ (1 / A)) ^ A := by
            rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hA.ne', Real.rpow_one]
        _ ≤ (Real.log x) ^ A := Real.rpow_le_rpow (by positivity) h1 hA.le
    have hlogA_le : (Real.log x) ^ A ≤ x ^ (1 / 4 : ℝ) := by
      have hlog_rpow := Real.log_le_rpow_div hx_pos.le (by positivity : 0 < (8 * A)⁻¹)
      have h1 : Real.log x ≤ (8 * A) * x ^ (8 * A)⁻¹ := by
        rwa [div_inv_eq_mul, mul_comm] at hlog_rpow
      have h2 : (Real.log x) ^ A ≤ (8 * A) ^ A * x ^ (1 / 8 : ℝ) := by
        calc (Real.log x) ^ A ≤ ((8 * A) * x ^ (8 * A)⁻¹) ^ A :=
              Real.rpow_le_rpow hlogx_pos.le h1 hA.le
          _ = (8 * A) ^ A * (x ^ (8 * A)⁻¹) ^ A := Real.mul_rpow (by positivity) (by positivity)
          _ = (8 * A) ^ A * x ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_mul hx_pos.le]; congr 2; field_simp [hA.ne']
      have h3 : (8 * A) ^ A ≤ x ^ (1 / 8 : ℝ) := by
        have hbase : ((8 * A) ^ (8 * A)) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hsmall)
            (by norm_num : (0 : ℝ) ≤ 1 / 8)
        have hexp : ((8 * A) ^ (8 * A)) ^ (1 / 8 : ℝ) = (8 * A) ^ A := by
          rw [← Real.rpow_mul (by positivity)]; congr 1; ring
        exact hexp ▸ hbase
      calc (Real.log x) ^ A ≤ x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) :=
            h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hlog2A_le : (Real.log x) ^ A * (Real.log x) ^ A ≤ Real.sqrt x := by
      calc (Real.log x) ^ A * (Real.log x) ^ A ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul hlogA_le hlogA_le (by positivity) (by positivity)
        _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
        _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    let K : ℕ := ⌊(Real.log x) ^ A⌋₊; let M : ℕ := ⌊Real.sqrt x⌋₊
    have hK2 : 2 ≤ K := Nat.le_floor hlog_ge2
    have hKM : K ≤ M := Nat.floor_mono
      (by nlinarith [Real.sqrt_nonneg x, Real.mul_self_sqrt hx_pos.le] : (Real.log x) ^ A ≤
        Real.sqrt x)
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [sum_Icc_liouville_eq x hx_pos.le, hsplit, Finset.sum_union hdisj]
    have hsqrt2 : 4 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
    have hhead : |∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
          (ArithmeticFunction.moebius m : ℝ)| ≤ 2 * C₀ * (2 : ℝ) ^ A * x / (Real.log x) ^ A := by
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          |∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (ArithmeticFunction.moebius m : ℝ)| ≤
            C₀ * (2 : ℝ) ^ A * (x / (Real.log x) ^ A) * ((1 : ℝ) / (k : ℝ) ^ 2) := fun k hk ↦ by
        have hk_le : (k : ℝ) ≤ (Real.log x) ^ A :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
        have hksq_le : (k : ℝ) ^ 2 ≤ Real.sqrt x := by
          calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq _
            _ ≤ (Real.log x) ^ A * (Real.log x) ^ A :=
                mul_le_mul hk_le hk_le (Nat.cast_nonneg k) (by positivity)
            _ ≤ Real.sqrt x := hlog2A_le
        have hsq_le : Real.sqrt x ≤ x / (k : ℝ) ^ 2 := by
          calc Real.sqrt x = x / Real.sqrt x := by
                rw [eq_div_iff (by linarith), Real.mul_self_sqrt hx_pos.le]
            _ ≤ x / (k : ℝ) ^ 2 := div_le_div_of_nonneg_left hx_pos.le
                (by have := (Finset.mem_Icc.mp hk).1; positivity) hksq_le
        have hy2 : 2 ≤ x / (k : ℝ) ^ 2 := by linarith
        have hlog_y : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / (k : ℝ) ^ 2) := by
          have h2 := Real.log_le_log (by linarith) hsq_le
          rwa [Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at h2
        have hlog_pow : (Real.log (x / (k : ℝ) ^ 2)) ^ (-A) ≤ (2 : ℝ) ^ A / (Real.log x) ^ A := by
          rw [Real.rpow_neg (Real.log_pos (by linarith)).le, div_eq_mul_inv ((2 : ℝ) ^ A)]
          calc ((Real.log (x / (k : ℝ) ^ 2)) ^ A)⁻¹ ≤ ((1 / 2 * Real.log x) ^ A)⁻¹ :=
                inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlog_y hA.le)
            _ = (2 : ℝ) ^ A * ((Real.log x) ^ A)⁻¹ := by
                rw [one_div, Real.mul_rpow (by positivity) hlogx_pos.le, mul_inv,
                  ← Real.inv_rpow (by positivity), inv_inv]
        have hnorm : |∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (ArithmeticFunction.moebius m : ℝ)| =
            ‖∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
              (ArithmeticFunction.moebius m : ℂ) * CircleMethod.stdExp ((m : ℝ) * 0)‖ := by
          simp only [mul_zero, CircleMethod.stdExp_zero, mul_one]
          rw [show (∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (ArithmeticFunction.moebius m : ℂ)) =
              ((∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (ArithmeticFunction.moebius m : ℝ) : ℝ) :
                ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ C₀ * (x / (k : ℝ) ^ 2) * (Real.log (x / (k : ℝ) ^ 2)) ^ (-A) :=
              hnorm ▸ hmoeb (x / (k : ℝ) ^ 2) hy2 0
          _ ≤ C₀ * (x / (k : ℝ) ^ 2) * ((2 : ℝ) ^ A / (Real.log x) ^ A) :=
              mul_le_mul_of_nonneg_left hlog_pow (by positivity)
          _ = C₀ * (2 : ℝ) ^ A * (x / (Real.log x) ^ A) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
      calc _ ≤ ∑ k ∈ Finset.Icc 1 K, |∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
              (ArithmeticFunction.moebius m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 K,
              C₀ * (2 : ℝ) ^ A * (x / (Real.log x) ^ A) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = C₀ * (2 : ℝ) ^ A * (x / (Real.log x) ^ A) *
              ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ C₀ * (2 : ℝ) ^ A * (x / (Real.log x) ^ A) * 2 :=
            mul_le_mul_of_nonneg_left (by simpa using sum_Icc_inv_sq_le 1 K le_rfl) (by positivity)
        _ = 2 * C₀ * (2 : ℝ) ^ A * x / (Real.log x) ^ A := by ring
    have htail : |∑ k ∈ Finset.Icc (K + 1) M, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
          (ArithmeticFunction.moebius m : ℝ)| ≤ 2 * x / (Real.log x) ^ A := by
      have hterm : ∀ k ∈ Finset.Icc (K + 1) M,
          |∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (ArithmeticFunction.moebius m : ℝ)| ≤
            x * ((1 : ℝ) / (k : ℝ) ^ 2) := fun k _ ↦ calc
        _ ≤ ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, |(ArithmeticFunction.moebius m : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ by exact_mod_cast abs_moebius_le_one (n := m)
        _ = (⌊x / (k : ℝ) ^ 2⌋₊ : ℝ) := by simp
        _ ≤ x / (k : ℝ) ^ 2 := Nat.floor_le (by positivity)
        _ = x * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
      have hK_bd : (1 : ℝ) / (K : ℝ) ≤ 2 / (Real.log x) ^ A := by
        have hK_pos : (0 : ℝ) < K := by positivity
        have hlt : (Real.log x) ^ A < (K : ℝ) + 1 := Nat.lt_floor_add_one _
        have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
        rw [div_le_div_iff₀ hK_pos (by positivity)]; linarith
      calc _ ≤ ∑ k ∈ Finset.Icc (K + 1) M, |∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
              (ArithmeticFunction.moebius m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc (K + 1) M, x * ((1 : ℝ) / (k : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = x * ∑ k ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ x * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (by
              have hs := sum_Icc_inv_sq_le (K + 1) M (by omega)
              rw [ite_eq_right_iff.mpr (by omega)] at hs
              simpa [Nat.cast_add, Nat.cast_one] using hs) hx_pos.le
        _ ≤ x * (2 / (Real.log x) ^ A) := mul_le_mul_of_nonneg_left hK_bd hx_pos.le
        _ = 2 * x / (Real.log x) ^ A := by ring
    have hsum_add : |∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
          (ArithmeticFunction.moebius m : ℝ)| +
        |∑ k ∈ Finset.Icc (K + 1) M, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
          (ArithmeticFunction.moebius m : ℝ)| ≤
        2 * C₀ * (2 : ℝ) ^ A * x / (Real.log x) ^ A + 2 * x / (Real.log x) ^ A :=
      _root_.add_le_add hhead htail
    calc |∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
            (ArithmeticFunction.moebius m : ℝ) +
          ∑ k ∈ Finset.Icc (K + 1) M, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
            (ArithmeticFunction.moebius m : ℝ)|
        ≤ |∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
              (ArithmeticFunction.moebius m : ℝ)| +
            |∑ k ∈ Finset.Icc (K + 1) M, ∑ m ∈ Finset.Icc 1 ⌊x / (k : ℝ) ^ 2⌋₊,
              (ArithmeticFunction.moebius m : ℝ)| := abs_add_le _ _
      _ ≤ 2 * C₀ * (2 : ℝ) ^ A * x / (Real.log x) ^ A + 2 * x / (Real.log x) ^ A := hsum_add
      _ = C_big * x / (Real.log x) ^ A := by dsimp [C_big]; ring
      _ ≤ max C_small C_big * x / (Real.log x) ^ A := by gcongr; exact le_max_right _ _

/-- **Selberg's parity-barrier sharpness witness at $s = 2$ ($D = z^2$):**
For the nonnegative even-parity sequence $a(n) = (1 + \lambda(n)) / 2$ on $[1, x]$ sifted by
$P = \prod_{p < \sqrt{x} + 1} p$, with $X = x / 2$, $g(d) = 1 / d$, $z = \sqrt{x} + 1$, and
$D = x^{1 - \varepsilon}$:
1. $a(n) \ge 0$ for all $n \ge 1$;
2. for every $x \ge 2$, the sifted sum equals $1$;
3. for every $\varepsilon \in (0, 1/2)$ and $A > 0$, there exists $C > 0$ such that the total
   remainder over $d \mid P$ with $d < x^{1 - \varepsilon}$ is at most $C x / (\log x)^A$
   for all $x \ge 2$; and
4. the ratio of the sifted sum to the linear sieve main-term scale
   $X \prod_{p \mid P} (1 - g(p))$ tends to $0$ as $x \to \infty$ while
   $X \prod_{p \mid P} (1 - g(p)) / (x / \log x) \to e^{-\gamma}$, showing that
   `Nat.linearSievef 2 = 0` cannot be improved without additional bilinear information. -/
theorem exists_selberg_parity_barrier_witness :
    let a : ℕ → ℝ := fun n ↦ (1 + (ArithmeticFunction.liouville n : ℝ)) / 2
    let g : ℕ → ℝ := fun d ↦ if d = 0 then 0 else 1 / (d : ℝ)
    (∀ n : ℕ, 1 ≤ n → 0 ≤ a n) ∧
    (∀ x : ℝ, 2 ≤ x →
      (Finset.Icc 1 ⌊x⌋₊).siftedSum a (Nat.gcd · (primorialLt (Real.sqrt x + 1))) = 1) ∧
    (∀ {ε A : ℝ}, 0 < ε → ε < 1 / 2 → 0 < A → ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ∑ d ∈ (primorialLt (Real.sqrt x + 1)).divisors.filter
          (fun d : ℕ ↦ (d : ℝ) < x ^ (1 - ε)),
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n) - g d * (x / 2)| ≤
          C * x / (Real.log x) ^ A) ∧
    Tendsto (fun x : ℝ ↦
        (Finset.Icc 1 ⌊x⌋₊).siftedSum a (Nat.gcd · (primorialLt (Real.sqrt x + 1))) /
          ((x / 2) * ∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - g p)))
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦
        ((x / 2) * ∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - g p)) /
          (x / Real.log x))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  intro a g
  have ha_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := fun n hn ↦ by
    dsimp [a]; rw [ArithmeticFunction.liouville_apply (by omega)]
    have h1 : |(((-1 : ℤ) ^ ArithmeticFunction.cardFactors n : ℤ) : ℝ)| = 1 := by simp
    linarith [(abs_le.mp h1.le).1]
  have ha_le1 : ∀ n : ℕ, a n ≤ 1 := fun n ↦ by
    dsimp [a]; rcases eq_or_ne n 0 with rfl | hn
    · simp; norm_num
    · rw [ArithmeticFunction.liouville_apply hn]
      have h1 : |(((-1 : ℤ) ^ ArithmeticFunction.cardFactors n : ℤ) : ℝ)| = 1 := by simp
      linarith [(abs_le.mp h1.le).2]
  have hsift : ∀ x : ℝ, 2 ≤ x →
      (Finset.Icc 1 ⌊x⌋₊).siftedSum a (Nat.gcd · (primorialLt (Real.sqrt x + 1))) = 1 :=
    fun x hx ↦ by
      rw [Finset.siftedSum_eq_sum_mul_ite]
      have hx1 : ((1 : ℕ) : ℝ) ≤ x := by norm_num; linarith
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊x⌋₊ :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hx1⟩
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have hterm1 : a 1 * (if Nat.gcd 1 (primorialLt (Real.sqrt x + 1)) = 1 then 1 else 0) = 1 := by
        simp [a, ArithmeticFunction.liouville_apply_one]
      have hrest : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).erase 1,
          a n * (if Nat.gcd n (primorialLt (Real.sqrt x + 1)) = 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp hn
          obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.mp hmem
          by_cases hcop : Nat.gcd n (primorialLt (Real.sqrt x + 1)) = 1
          · have hpr : n.Prime := by
              by_contra hnp
              have hmf_le_x : (n.minFac : ℝ) ^ 2 ≤ x := by
                have h1 : (n.minFac ^ 2 : ℕ) ≤ ⌊x⌋₊ :=
                  (Nat.minFac_sq_le_self (by omega) hnp).trans hn_le
                exact_mod_cast (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
              have hmf_lt : (n.minFac : ℝ) < Real.sqrt x + 1 :=
                (Real.le_sqrt_of_sq_le hmf_le_x).trans_lt (lt_add_one _)
              exact absurd ((Nat.coprime_primorialLt_iff.mp hcop) n.minFac
                (Nat.minFac_prime hne1) (Nat.minFac_dvd n)) (not_le.mpr hmf_lt)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcop h, mul_one]
            simp [a, ArithmeticFunction.liouville_apply hpr.ne_zero,
              ArithmeticFunction.cardFactors_apply_prime hpr]
          · simp [hcop]
      rw [hterm1, hrest, add_zero]
  have hrem : ∀ {ε A : ℝ}, 0 < ε → ε < 1 / 2 → 0 < A → ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ∑ d ∈ (primorialLt (Real.sqrt x + 1)).divisors.filter
          (fun d : ℕ ↦ (d : ℝ) < x ^ (1 - ε)),
        |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n) - g d * (x / 2)| ≤
          C * x / (Real.log x) ^ A := by
    intro ε A hε0 hεhalf hA0
    obtain ⟨C₁, _, hliou⟩ := exists_abs_sum_Icc_liouville_le (A + 1) (by positivity)
    let X₀ : ℝ := max (Real.exp 1) ((2 : ℝ) ^ (1 / ε))
    have hX₀_gt2 : 2 < X₀ := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) (le_max_left _ _)
    have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
    let C_sm : ℝ := (1 + Real.log (2 * X₀)) * (Real.log X₀) ^ A
    let C_lg : ℝ := (A / ε) ^ A / 2 + C₁ * (2 + Real.log 2) / (2 * ε ^ (A + 1))
    refine ⟨max C_sm C_lg, lt_max_of_lt_right (by positivity), fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    let P := primorialLt (Real.sqrt x + 1)
    let S_d := P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < x ^ (1 - ε))
    have hS_sub_Icc : S_d ⊆ Finset.Icc 1 ⌊x⌋₊ := fun d hd ↦ Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
        Nat.le_floor ((Finset.mem_filter.mp hd).2.trans_le
          ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by linarith)).trans_eq
            (Real.rpow_one x))).le⟩
    have hharm : ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (2 * x) := by
      let N : ℕ := ⌊x⌋₊
      have hN2 : 2 ≤ N := Nat.le_floor hx
      have hIcc_split : Finset.Icc 1 N = insert 1 (Finset.Ico 2 (N + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hle1 : ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) ≤
          1 + ∑ d ∈ Finset.Ico 2 (N + 1), (1 : ℝ) / (d : ℝ) := by
        have hs : ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub_Icc fun _ _ _ ↦ by positivity
        rw [hIcc_split, Finset.sum_insert (by simp)] at hs
        simpa using hs
      have hico_le : ∑ d ∈ Finset.Ico 2 (N + 1), (1 : ℝ) / (d : ℝ) ≤ Real.log (N : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hterm : ∀ j : ℕ,
            (1 : ℝ) / ((2 + j : ℕ) : ℝ) ≤
              Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1) := fun j ↦ by
          have hu_pos : (0 : ℝ) < ((2 + j : ℕ) : ℝ) / ((1 + j : ℕ) : ℝ) := by positivity
          have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
          have hlhs : 1 - (((2 + j : ℕ) : ℝ) / ((1 + j : ℕ) : ℝ))⁻¹ =
              (1 : ℝ) / ((2 + j : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          have hrhs : Real.log (((2 + j : ℕ) : ℝ) / ((1 + j : ℕ) : ℝ)) =
              Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1) := by
            rw [Real.log_div (by positivity) (by positivity)]
            congr 2 <;> push_cast <;> ring
          linarith
        calc ∑ j ∈ Finset.range (N + 1 - 2), (1 : ℝ) / ((2 + j : ℕ) : ℝ)
            ≤ ∑ j ∈ Finset.range (N + 1 - 2),
                (Real.log (((j + 1 : ℕ) : ℝ) + 1) - Real.log ((j : ℝ) + 1)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = Real.log (((N + 1 - 2 : ℕ) : ℝ) + 1) - Real.log ((0 : ℕ) + 1) :=
              Finset.sum_range_sub (fun j ↦ Real.log ((j : ℝ) + 1)) (N + 1 - 2)
          _ = Real.log (N : ℝ) := by
              rw [show (((N + 1 - 2 : ℕ) : ℝ) + 1) = (N : ℝ) by
                rw [Nat.cast_sub (by omega)]; push_cast; ring,
                show ((0 : ℕ) : ℝ) + 1 = 1 by simp, Real.log_one, sub_zero]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_le : (N : ℝ) ≤ 2 * x := by
        have hfl : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
        linarith
      linarith [Real.log_le_log hN_pos hN_le]
    by_cases hsmall : x < X₀
    · have hterm : ∀ d ∈ S_d,
          |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n) - g d * (x / 2)| ≤ x * (1 / (d : ℝ)) :=
        fun d hd ↦ by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hS_sub_Icc hd)).1
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n :=
            Finset.sum_nonneg fun n hn ↦ ha_nn n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hcard_le : ((Finset.Icc 1 ⌊x⌋₊).filter (d ∣ ·)).card ≤ ⌊x / (d : ℝ)⌋₊ := by
            refine (Finset.card_le_card_of_injOn (· / d) (fun n hn ↦ ?_)
              fun n₁ h₁ n₂ h₂ heq ↦ ?_).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
            · obtain ⟨hn_mem, hdn⟩ := Finset.mem_filter.mp hn
              obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.mp hn_mem
              refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1, Nat.le_floor ?_⟩
              rw [le_div_iff₀ hdpos, ← Nat.cast_mul, Nat.div_mul_cancel hdn]
              exact (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hx_pos.le)
            · obtain ⟨_, hd1'⟩ := Finset.mem_filter.mp h₁
              obtain ⟨_, hd2'⟩ := Finset.mem_filter.mp h₂
              dsimp at heq; rw [← Nat.div_mul_cancel hd1', ← Nat.div_mul_cancel hd2', heq]
          have hsum_le : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n ≤ x / (d : ℝ) := calc
            _ ≤ ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (d ∣ ·), (1 : ℝ) :=
                Finset.sum_le_sum fun n _ ↦ ha_le1 n
            _ = (((Finset.Icc 1 ⌊x⌋₊).filter (d ∣ ·)).card : ℝ) := by simp
            _ ≤ (⌊x / (d : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hcard_le
            _ ≤ x / (d : ℝ) := Nat.floor_le (by positivity)
          have hgd_eq : g d * (x / 2) = x / (2 * (d : ℝ)) := by
            dsimp [g]; rw [ite_eq_right_iff.mpr (by omega)]; ring
          have hxd_nn : 0 ≤ x / (2 * (d : ℝ)) := by positivity
          have hxd_le : x / (2 * (d : ℝ)) ≤ x / (d : ℝ) :=
            div_le_div_of_nonneg_left hx_pos.le hdpos (by linarith)
          have hxd_eq : x * (1 / (d : ℝ)) = x / (d : ℝ) := by ring
          rw [hgd_eq, hxd_eq, abs_le]; constructor <;> linarith
      have hpow : (1 : ℝ) ≤ (Real.log X₀) ^ A / (Real.log x) ^ A := by
        rw [one_le_div (Real.rpow_pos_of_pos hlogx_pos A)]
        exact Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hsmall.le) hA0.le
      have hlog_bd : 1 + Real.log (2 * x) ≤ 1 + Real.log (2 * X₀) := by
        linarith only [Real.log_le_log (by positivity : 0 < 2 * x) (by linarith : 2 * x ≤ 2 * X₀)]
      calc _ ≤ ∑ d ∈ S_d, x * (1 / (d : ℝ)) := Finset.sum_le_sum hterm
        _ = x * ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ x * (1 + Real.log (2 * X₀)) :=
            mul_le_mul_of_nonneg_left (hharm.trans hlog_bd) hx_pos.le
        _ ≤ (x * (1 + Real.log (2 * X₀))) * ((Real.log X₀) ^ A / (Real.log x) ^ A) :=
            le_mul_of_one_le_right (mul_nonneg hx_pos.le (by
              have : 0 ≤ Real.log (2 * X₀) := Real.log_nonneg (by linarith)
              linarith)) hpow
        _ = C_sm * x / (Real.log x) ^ A := by dsimp [C_sm]; ring
        _ ≤ max C_sm C_lg * x / (Real.log x) ^ A := by gcongr; exact le_max_left _ _
    · push Not at hsmall
      have hlogx1 : 1 ≤ Real.log x :=
        (Real.le_log_iff_exp_le hx_pos).mpr ((le_max_left _ _).trans hsmall)
      have hx_eps : 2 ≤ x ^ ε := calc
        (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hε0.ne', Real.rpow_one]
        _ ≤ x ^ ε := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hsmall) hε0.le
      have hterm : ∀ d ∈ S_d,
          |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n) - g d * (x / 2)| ≤
            1 / 2 + (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) * (1 / (d : ℝ)) :=
        fun d hd ↦ by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hS_sub_Icc hd)).1
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have hd_lt : (d : ℝ) < x ^ (1 - ε) := (Finset.mem_filter.mp hd).2
          have hyd2 : 2 ≤ x / (d : ℝ) := by
            have hmul : x ^ ε * (d : ℝ) < x := calc
              x ^ ε * (d : ℝ) < x ^ ε * x ^ (1 - ε) := mul_lt_mul_of_pos_left hd_lt (by positivity)
              _ = x := by rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
            exact hx_eps.trans ((le_div_iff₀ hdpos).mpr hmul.le)
          have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n =
              (⌊x / (d : ℝ)⌋₊ : ℝ) / 2 + (ArithmeticFunction.liouville d : ℝ) / 2 *
                ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ArithmeticFunction.liouville m : ℝ) := by
            have hbij : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n =
                ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, a (d * m) := by
              refine (Finset.sum_bij (fun m _ ↦ d * m) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
              · intro m hm; obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm
                have hdm_le : d * m ≤ ⌊x⌋₊ := Nat.le_floor <| by
                  push_cast
                  have hm_r : (m : ℝ) ≤ x / (d : ℝ) := (Nat.le_floor_iff (by positivity)).mp hm_le
                  calc (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * (x / (d : ℝ)) :=
                        mul_le_mul_of_nonneg_left hm_r hdpos.le
                    _ = x := mul_div_cancel₀ _ hdpos.ne'
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, hdm_le⟩,
                  dvd_mul_right d m⟩
              · intro m₁ _ m₂ _ h; exact Nat.mul_left_cancel hd1 h
              · intro n hn; obtain ⟨hn_mem, hdn⟩ := Finset.mem_filter.mp hn
                obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.mp hn_mem; obtain ⟨m, rfl⟩ := hdn
                have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hn1
                have hm_le : m ≤ ⌊x / (d : ℝ)⌋₊ := Nat.le_floor <| by
                  rw [le_div_iff₀ hdpos, mul_comm, ← Nat.cast_mul]
                  exact (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hx_pos.le)
                exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, rfl⟩
            rw [hbij]; simp only [a, ArithmeticFunction.liouville_apply_mul, Int.cast_mul, add_div,
              Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
            have hfl_pos : 1 ≤ ⌊x / (d : ℝ)⌋₊ := Nat.le_floor (by linarith)
            rw [show ⌊x / (d : ℝ)⌋₊ + 1 - 1 = ⌊x / (d : ℝ)⌋₊ by omega, nsmul_eq_mul,
              Finset.mul_sum]
            congr 1; · ring
            · refine Finset.sum_congr rfl fun m _ ↦ by ring
          have hgd_eq : g d * (x / 2) = (x / (d : ℝ)) / 2 := by
            dsimp [g]; rw [ite_eq_right_iff.mpr (by omega)]; ring
          have hfl_err : |(⌊x / (d : ℝ)⌋₊ : ℝ) / 2 - (x / (d : ℝ)) / 2| ≤ 1 / 2 := by
            rw [← sub_div, abs_div, abs_two, div_le_div_iff_of_pos_right two_pos, abs_le]
            have h1 := Nat.floor_le (by positivity : 0 ≤ x / (d : ℝ))
            have h2 := Nat.lt_floor_add_one (x / (d : ℝ))
            constructor <;> linarith
          have hliou_d_abs : |(ArithmeticFunction.liouville d : ℝ)| = 1 := by
            rw [ArithmeticFunction.liouville_apply (by omega)]; simp
          have hlog_yd : ε * Real.log x ≤ Real.log (x / (d : ℝ)) := by
            have h1 : x ^ ε ≤ x / (d : ℝ) := by
              rw [le_div_iff₀ hdpos]
              have hmul : x ^ ε * (d : ℝ) < x ^ ε * x ^ (1 - ε) :=
                mul_lt_mul_of_pos_left hd_lt (by positivity)
              rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one] at hmul; exact hmul.le
            simpa [Real.log_rpow hx_pos] using Real.log_le_log (by positivity) h1
          have hliou_term : |(ArithmeticFunction.liouville d : ℝ) / 2 *
                ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ArithmeticFunction.liouville m : ℝ)| ≤
              (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) * (1 / (d : ℝ)) := by
            rw [abs_mul, abs_div, abs_two, hliou_d_abs]
            have hpow_le : (ε * Real.log x) ^ (A + 1) ≤ (Real.log (x / (d : ℝ))) ^ (A + 1) :=
              Real.rpow_le_rpow (by positivity) hlog_yd (by positivity)
            calc (1 / 2 : ℝ) * |∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, _|
                ≤ (1 / 2 : ℝ) * (C₁ * (x / (d : ℝ)) / (Real.log (x / (d : ℝ))) ^ (A + 1)) :=
                  mul_le_mul_of_nonneg_left (hliou (x / (d : ℝ)) hyd2) (by norm_num)
              _ ≤ (1 / 2 : ℝ) * (C₁ * (x / (d : ℝ)) / (ε * Real.log x) ^ (A + 1)) := by gcongr
              _ = (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) * (1 / (d : ℝ)) := by
                  rw [Real.mul_rpow hε0.le hlogx_pos.le]; ring
          have hsum_add2 : |(⌊x / (d : ℝ)⌋₊ : ℝ) / 2 - (x / (d : ℝ)) / 2| +
                |(ArithmeticFunction.liouville d : ℝ) / 2 *
                  ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ArithmeticFunction.liouville m : ℝ)| ≤
                1 / 2 + (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) * (1 / (d : ℝ)) := by
            gcongr
          calc |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with d ∣ n, a n) - g d * (x / 2)|
              = |((⌊x / (d : ℝ)⌋₊ : ℝ) / 2 - (x / (d : ℝ)) / 2) +
                  (ArithmeticFunction.liouville d : ℝ) / 2 *
                    ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ArithmeticFunction.liouville m : ℝ)| := by
                rw [hsum_eq, hgd_eq]; ring_nf
            _ ≤ |(⌊x / (d : ℝ)⌋₊ : ℝ) / 2 - (x / (d : ℝ)) / 2| +
                  |(ArithmeticFunction.liouville d : ℝ) / 2 *
                    ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ArithmeticFunction.liouville m : ℝ)| :=
                abs_add_le _ _
            _ ≤ 1 / 2 + (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) * (1 / (d : ℝ)) :=
                hsum_add2
      have hcard_sd : (S_d.card : ℝ) ≤ x ^ (1 - ε) := by
        have hsub' : S_d ⊆ Finset.Icc 1 ⌊x ^ (1 - ε)⌋₊ := fun d hd ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS_sub_Icc hd)).1,
            Nat.le_floor (Finset.mem_filter.mp hd).2.le⟩
        have hle := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hsub').trans_eq
          (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
        exact hle.trans (Nat.floor_le (by positivity))
      have hxeps_bd : x ^ (1 - ε) ≤ (A / ε) ^ A * x / (Real.log x) ^ A := by
        have hdiv_pos : (0 : ℝ) < ε / A := _root_.div_pos hε0 hA0
        have h1 : Real.log x ≤ (A / ε) * x ^ (ε / A) :=
          (Real.log_le_rpow_div hx_pos.le hdiv_pos).trans_eq (by
            field_simp [hε0.ne', hA0.ne'])
        have h2 : (Real.log x) ^ A ≤ (A / ε) ^ A * x ^ ε := by
          calc (Real.log x) ^ A ≤ ((A / ε) * x ^ (ε / A)) ^ A :=
                Real.rpow_le_rpow hlogx_pos.le h1 hA0.le
            _ = (A / ε) ^ A * (x ^ (ε / A)) ^ A := Real.mul_rpow (by positivity) (by positivity)
            _ = (A / ε) ^ A * x ^ ε := by
                rw [← Real.rpow_mul hx_pos.le]; congr 2; field_simp [hA0.ne']
        have hmul : x ^ (1 - ε) * (Real.log x) ^ A ≤ (A / ε) ^ A * x := calc
          _ ≤ x ^ (1 - ε) * ((A / ε) ^ A * x ^ ε) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (A / ε) ^ A * (x ^ (1 - ε) * x ^ ε) := by ring
          _ = (A / ε) ^ A * x := by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)).mpr hmul
      have hharm2 : ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) ≤ (2 + Real.log 2) * Real.log x := by
        have h1 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
        have h2 : 1 + Real.log 2 ≤ (1 + Real.log 2) * Real.log x :=
          le_mul_of_one_le_right (by positivity) hlogx1
        linarith [hharm]
      have hpowA1 : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_one]
      have hhalf1 : (S_d.card : ℝ) / 2 ≤ x ^ (1 - ε) / 2 :=
        _root_.div_le_div_of_nonneg_right hcard_sd (by norm_num)
      have hhalf2 : x ^ (1 - ε) / 2 ≤ ((A / ε) ^ A / 2) * x / (Real.log x) ^ A :=
        (_root_.div_le_div_of_nonneg_right hxeps_bd (by norm_num)).trans_eq (by ring)
      have hrem_eq : (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) *
            ((2 + Real.log 2) * Real.log x) =
          (C₁ * (2 + Real.log 2) / (2 * ε ^ (A + 1))) * x / (Real.log x) ^ A := by
        rw [hpowA1]; field_simp [hlogx_pos.ne', (Real.rpow_pos_of_pos hlogx_pos A).ne', hε0.ne']
      have hlg_add : x ^ (1 - ε) / 2 +
            (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) *
              ((2 + Real.log 2) * Real.log x) ≤
          ((A / ε) ^ A / 2) * x / (Real.log x) ^ A +
            (C₁ * (2 + Real.log 2) / (2 * ε ^ (A + 1))) * x / (Real.log x) ^ A := by
        linarith only [hhalf2, hrem_eq]
      have hmid_add : (S_d.card : ℝ) / 2 +
            (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) *
              ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) ≤
          x ^ (1 - ε) / 2 +
            (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) *
              ((2 + Real.log 2) * Real.log x) :=
        _root_.add_le_add hhalf1 (mul_le_mul_of_nonneg_left hharm2 (by positivity))
      calc _ ≤ ∑ d ∈ S_d,
              (1 / 2 + (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) * (1 / (d : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (S_d.card : ℝ) / 2 +
              (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) *
                ∑ d ∈ S_d, (1 : ℝ) / (d : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ x ^ (1 - ε) / 2 +
              (C₁ * x / (2 * ε ^ (A + 1) * (Real.log x) ^ (A + 1))) *
                ((2 + Real.log 2) * Real.log x) := hmid_add
        _ ≤ ((A / ε) ^ A / 2) * x / (Real.log x) ^ A +
              (C₁ * (2 + Real.log 2) / (2 * ε ^ (A + 1))) * x / (Real.log x) ^ A := hlg_add
        _ = C_lg * x / (Real.log x) ^ A := by dsimp [C_lg]; ring
        _ ≤ max C_sm C_lg * x / (Real.log x) ^ A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le)
              (by positivity)
  have hmain_asymp : Tendsto (fun x : ℝ ↦
      ((x / 2) * ∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - g p)) /
        (x / Real.log x))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hmert := tendsto_prod_primeFactors_primorialLt_mul_log.comp
      (tendsto_atTop_add_const_right atTop 1 Real.tendsto_sqrt_atTop)
    have hprod_eq : ∀ᶠ x : ℝ in atTop,
        (∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - g p)) =
          (∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - 1 / (p : ℝ))) :=
      Filter.Eventually.of_forall fun x ↦ Finset.prod_congr rfl fun p hp ↦ by
        dsimp [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hratio : Tendsto (fun x : ℝ ↦ Real.log x / (2 * Real.log (Real.sqrt x + 1)))
        atTop (𝓝 1) := by
      have hlog_sub : Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / Real.sqrt x) / Real.log x)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ 1 + 1 / Real.sqrt x) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (by
            simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              Real.tendsto_sqrt_atTop)
        rw [add_zero] at h1
        have hnum : Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / Real.sqrt x)) atTop (𝓝 (Real.log 1)) :=
          (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        rw [Real.log_one] at hnum
        exact hnum.div_atTop Real.tendsto_log_atTop
      have hlog_den : Tendsto (fun x : ℝ ↦ Real.log (Real.sqrt x + 1) / Real.log x)
          atTop (𝓝 (1 / 2)) := by
        have heq : ∀ᶠ x : ℝ in atTop,
            1 / 2 + Real.log (1 + 1 / Real.sqrt x) / Real.log x =
              Real.log (Real.sqrt x + 1) / Real.log x := by
          filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
          have hx0 : 0 < x := by linarith
          have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
          have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
          rw [show Real.sqrt x + 1 = Real.sqrt x * (1 + 1 / Real.sqrt x) by
            field_simp [hsq.ne'], Real.log_mul hsq.ne' (by positivity),
            Real.sqrt_eq_rpow, Real.log_rpow hx0]
          field_simp [hlogx]
        have hlog_den' : Tendsto (fun x : ℝ ↦ 1 / 2 + Real.log (1 + 1 / Real.sqrt x) / Real.log x)
            atTop (𝓝 (1 / 2)) := by
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hlog_sub
        exact hlog_den'.congr' heq
      have hinv := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div hlog_den (by norm_num)
      rw [div_self (by norm_num)] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have h1 : Real.log (Real.sqrt x + 1) ≠ 0 := (Real.log_pos (by
        have : 2 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ^ 2 ≤ x)
        linarith)).ne'
      have h2 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      dsimp only [Pi.div_apply]; field_simp [h1, h2]
    have hprod' : Tendsto (fun x : ℝ ↦
        ((∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - 1 / (p : ℝ))) *
          Real.log (Real.sqrt x + 1)) * (Real.log x / (2 * Real.log (Real.sqrt x + 1))))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
      simpa using hmert.mul hratio
    refine hprod'.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ), hprod_eq] with x hx hpe
    have hlog1 : Real.log (Real.sqrt x + 1) ≠ 0 := (Real.log_pos (by
      have : 2 ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ^ 2 ≤ x)
      linarith)).ne'
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hx0 : x ≠ 0 := by linarith
    rw [hpe]; field_simp [hlog1, hlogx, hx0]
  have hsift_ratio : Tendsto (fun x : ℝ ↦
      (Finset.Icc 1 ⌊x⌋₊).siftedSum a (Nat.gcd · (primorialLt (Real.sqrt x + 1))) /
        ((x / 2) * ∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - g p)))
      atTop (𝓝 0) := by
    have hx_div_log : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
      refine tendsto_atTop_mono' atTop (f₁ := fun x ↦ Real.sqrt x / 2) ?_
        (Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num))
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlog : Real.log x ≤ 2 * Real.sqrt x := by
        have hlr := Real.log_le_rpow_div hxpos.le (by positivity : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at hlr
        linarith
      rw [le_div_iff₀ (Real.log_pos (by linarith)), div_mul_eq_mul_div, div_le_iff₀ two_pos]
      calc Real.sqrt x * Real.log x ≤ Real.sqrt x * (2 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
        _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = x * 2 := by rw [Real.mul_self_sqrt hxpos.le]; ring
    have hden_inf : Tendsto (fun x : ℝ ↦
        (x / 2) * ∏ p ∈ (primorialLt (Real.sqrt x + 1)).primeFactors, (1 - g p)) atTop atTop := by
      refine (hx_div_log.atTop_mul_pos (Real.exp_pos _) hmain_asymp).congr' ?_
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hx0 : x ≠ 0 := by linarith
      field_simp [hx0, hlogx]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden_inf).congr'
      (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx; rw [hsift x hx])
  exact ⟨ha_nn, hsift, hrem, hsift_ratio, hmain_asymp⟩

end Nat
