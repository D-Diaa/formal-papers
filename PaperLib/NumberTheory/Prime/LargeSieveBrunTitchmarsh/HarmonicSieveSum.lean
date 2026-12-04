module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal Totient Sieve Sums and Explicit Abel-Summation Lower Bounds

This module defines the squarefree reciprocal-totient sieve sum
$$L_k(Q) = \sum_{\substack{1 \le r \le Q \\ \mu^2(r) = 1,\, (r, k) = 1}} \frac{1}{\varphi(r)}$$
and establishes the coprimality comparison $L_k(Q) \ge \frac{\varphi(k)}{k} L_1(Q)$, tight
explicit bounds for harmonic numbers and the Euler–Mascheroni constant, explicit piecewise lower
bounds for $L_1(Q)$ across all $Q \ge 1$, the local Ramanujan-sum lower bound, and the Abel
summation lower bound for weighted large-sieve denominators, all under standard Lean axioms.

## Main declarations

- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sieveHarmonicSum`: reciprocal-totient sum $L_k(Q)$.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sieveHarmonicSum_ge_totient_ratio`:
  coprimality bound.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sieveHarmonicSum_one_small_bounds` and
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sieveHarmonicSum_one_large_bound`: explicit lower
  bounds for $L_1(Q)$.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sieveHarmonicSum_abel_log_lower_bound`: weighted
  Abel-summation lower bound.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.ramanujan_sum_lower_bound`: local sifted lower
  bound.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sieveHarmonicSum_wit`: concrete non-vacuity witness.
-/

public section

open scoped Finset

namespace PaperLib.NumberTheory.LargeSieveSelbergPiltz

private lemma squarefree_prod_primes {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq _ hdp hdq ↦ Nat.isUnit_iff.mpr (Nat.dvd_one.mp
      ((Nat.dvd_gcd hdp hdq).trans (dvd_of_eq ((Nat.coprime_primes (h p hp) (h q hq)).mpr hpq)))))
    (fun p hp ↦ (h p hp).squarefree)

private lemma primeFactors_prod_primes {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S :=
  Nat.primeFactors_prod h

/-- Local Ramanujan-sum lower bound for an arithmetic progression avoiding multiples of primes
dividing `r`. -/
theorem ramanujan_sum_lower_bound {M : ℤ} {N r q a₀ : ℕ}
    (hr : 1 ≤ r) (hr_sq : Squarefree r) (hrq : Nat.Coprime r q)
    {A : Finset ℤ} (hA : A ⊆ Finset.Ioc M (M + N))
    (hcop : ∀ n ∈ A, ∀ p ∈ r.primeFactors, ¬ ((p : ℤ) ∣ (q : ℤ) * n + (a₀ : ℤ))) :
    ((#A : ℝ) ^ 2) / (r.totient : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 r).filter (Nat.Coprime · r),
        ‖CircleMethod.trigPoly (fun n ↦ if n ∈ A then (1 : ℂ) else 0) M N
          ((a : ℝ) / (r : ℝ))‖ ^ 2 := by
  classical
  let ω : ℕ → ℕ := fun p ↦ if p ∈ r.primeFactors then 1 else 0
  have hSift : LargeSieve.IsSiftedUpTo M N r ω A := LargeSieve.isSiftedUpTo_iff.mpr ⟨hA,
    fun p _ hp ↦ by
      by_cases hpr : p ∈ r.primeFactors
      · have : Fact p.Prime := ⟨hp⟩
        have hndvd : ¬ p ∣ q := fun hd ↦ hp.not_dvd_one <|
          (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpr) hd).trans (dvd_of_eq hrq.gcd_eq_one)
        have hq0 : (q : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        let h0 : ZMod p := -(a₀ : ZMod p) * (q : ZMod p)⁻¹
        have hne : ∀ n ∈ A, (n : ZMod p) ≠ h0 := fun n hn heq ↦ hcop n hn p hpr <| by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [heq]; dsimp [h0]
          rw [show (q : ZMod p) * (-(a₀ : ZMod p) * (q : ZMod p)⁻¹) =
              -(a₀ : ZMod p) * ((q : ZMod p) * (q : ZMod p)⁻¹) by ring,
            mul_inv_cancel₀ hq0, mul_one, neg_add_cancel]
        have hpos : 0 < Nat.card {h : ZMod p // ∀ n ∈ A, (n : ZMod p) ≠ h} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨h0, hne⟩⟩, Finite.of_fintype _⟩
        simp only [ω, hpr, ↓reduceIte]; exact ⟨hp.one_lt, hpos⟩
      · simp only [ω, hpr, ↓reduceIte]; exact ⟨hp.pos, Nat.zero_le _⟩⟩
  have hloc := LargeSieve.montgomery_local_lower_bound hSift hr hr_sq
    fun p hp ↦ Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  have hprod : ∏ p ∈ r.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p) = (r.totient : ℝ)⁻¹ := by
    have htot_r : (r.totient : ℝ) = (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors r)
    have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]; congr 1
      exact (Nat.prod_primeFactors_pow_factorization (by omega : r ≠ 0)).trans
        (Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.factorization_eq_one_of_squarefree hr_sq (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp), pow_one])
    rw [htot_r, hr_eq, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    simp only [ω, hp, ↓reduceIte, Nat.cast_one]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hprod, ← div_eq_mul_inv] at hloc; exact hloc

/-- Squarefree reciprocal-totient sieve sum
$L_k(Q) = \sum_{1 \le r \le Q,\, \mu^2(r) = 1,\, (r, k) = 1} \varphi(r)^{-1}$. -/
noncomputable def sieveHarmonicSum (k Q : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r k), ((r.totient : ℝ)⁻¹)

/-- Coprimality-restriction lower bound `L_k(Q) ≥ (φ(k) / k) L_1(Q)`. -/
theorem sieveHarmonicSum_ge_totient_ratio {k Q : ℕ} (hk : 1 ≤ k) :
    (k.totient : ℝ) / (k : ℝ) * sieveHarmonicSum 1 Q ≤ sieveHarmonicSum k Q := by
  classical
  have hdiv_sum : ∑ d ∈ k.divisors.filter Squarefree, ((d.totient : ℝ)⁻¹) =
      (k : ℝ) / (k.totient : ℝ) := by
    have htot_r : (k.totient : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors k)
    have hprod : (k : ℝ) / (k.totient : ℝ) = ∏ p ∈ k.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
      rw [htot_r, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr (by omega)), one_div,
        ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_ ?_ |>.symm
    · intro S hS; rw [Finset.mem_powerset] at hS
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
        squarefree_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (hS hp)⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hS).trans (Nat.prod_primeFactors_dvd k)
    · intro S₁ h₁ S₂ h₂ heq; rw [Finset.mem_powerset] at h₁ h₂
      rw [← primeFactors_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (h₁ hp),
        ← primeFactors_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (h₂ hp), heq]
    · intro d hd; simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 (by omega)), ?_⟩
      exact ((Nat.prod_primeFactors_pow_factorization hd.2.ne_zero).trans
        (Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.factorization_eq_one_of_squarefree hd.2 (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp), pow_one])).symm
    · intro S hS; rw [Finset.mem_powerset] at hS; set d := ∏ p ∈ S, p
      have hd_pf : d.primeFactors = S :=
        primeFactors_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors (hS hp)
      have htot_d : (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
        rw [← hd_pf]
        simpa using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors d)
      rw [htot_d, show (d : ℝ) = ∏ p ∈ S, (p : ℝ) by dsimp [d]; rw [Nat.cast_prod],
        ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hp)).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  let D_k := k.divisors.filter Squarefree
  let S_1 := (Finset.Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r 1)
  let S_k := (Finset.Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r k)
  let g : ℕ → ℕ × ℕ := fun n ↦ (Nat.gcd n k, n / Nat.gcd n k)
  have hle : sieveHarmonicSum 1 Q ≤ (∑ d ∈ D_k, ((d.totient : ℝ)⁻¹)) * sieveHarmonicSum k Q := by
    dsimp only [sieveHarmonicSum]; rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmem : ∀ n ∈ S_1, g n ∈ D_k ×ˢ S_k := fun n hn ↦ by
      simp only [S_1, Finset.mem_filter, Finset.mem_Icc] at hn
      have hd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n (by omega)
      have hdvd_n : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
      have hr_cop : Nat.Coprime (n / Nat.gcd n k) k := by
        refine Nat.coprime_of_dvd' fun p hp hpr hpk ↦ ?_
        have hp2 : p * p ∣ n := (Nat.mul_dvd_mul
          (Nat.dvd_gcd (hpr.trans (Nat.div_dvd_of_dvd hdvd_n)) hpk) hpr).trans
          (dvd_of_eq (Nat.mul_div_cancel' hdvd_n))
        exact absurd (hn.2.1 p hp2) hp.not_isUnit
      simp only [D_k, S_k, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_Icc, g]
      exact ⟨⟨⟨Nat.gcd_dvd_right n k, by omega⟩, hn.2.1.squarefree_of_dvd hdvd_n⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_n) hd_pos,
          (Nat.div_le_self n _).trans hn.1.2⟩,
          hn.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hdvd_n), hr_cop⟩⟩
    have hinj : Set.InjOn g S_1 := fun n₁ _ n₂ _ heq ↦ by
      have h1 : Nat.gcd n₁ k = Nat.gcd n₂ k := congrArg Prod.fst heq
      have h2 : n₁ / Nat.gcd n₁ k = n₂ / Nat.gcd n₂ k := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left n₁ k),
        ← Nat.mul_div_cancel' (Nat.gcd_dvd_left n₂ k), h2, h1]
    let fP : ℕ × ℕ → ℝ := fun x ↦ ((x.1.totient : ℝ)⁻¹) * ((x.2.totient : ℝ)⁻¹)
    calc ∑ n ∈ S_1, ((n.totient : ℝ)⁻¹)
        = ∑ n ∈ S_1, fP (g n) :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hsq : Squarefree n := (Finset.mem_filter.mp hn).2.1
            have hmul : (g n).1 * (g n).2 = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
            have hcop : Nat.Coprime (g n).1 (g n).2 := Nat.coprime_of_dvd' fun p hp h1 h2 ↦
              absurd (hsq p ((Nat.mul_dvd_mul h1 h2).trans (dvd_of_eq hmul))) hp.not_isUnit
            dsimp [fP]; rw [← mul_inv, ← Nat.cast_mul, ← Nat.totient_mul hcop, hmul]
      _ = ∑ x ∈ S_1.image g, fP x :=
          (Finset.sum_image (f := fP) fun a ha b hb h ↦ hinj ha hb h).symm
      _ ≤ ∑ x ∈ D_k ×ˢ S_k, fP x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
            fun _ _ _ ↦ by dsimp [fP]; positivity
  rw [hdiv_sum] at hle
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφ0 : (0 : ℝ) < (k.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  calc (k.totient : ℝ) / (k : ℝ) * sieveHarmonicSum 1 Q
      ≤ (k.totient : ℝ) / (k : ℝ) * ((k : ℝ) / (k.totient : ℝ) * sieveHarmonicSum k Q) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hφ0.le hk0.le)
    _ = sieveHarmonicSum k Q := by field_simp [hk0.ne', hφ0.ne']

private lemma log_one_add_div_one_sub_gt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t < Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x ↦ Real.log ((1 + x) / (1 - x)) - 2 * x
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (2 * x ^ 2 / (1 - x ^ 2)) x := fun x hx ↦ by
    have h1p : 1 + x ≠ 0 := by linarith [hx.1]
    have h1m : 1 - x ≠ 0 := by linarith [hx.2]
    have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have ha : HasDerivAt (fun y ↦ 1 + y) 1 x := (hasDerivAt_id' x).const_add (1 : ℝ)
    have hb : HasDerivAt (fun y ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun y ↦ (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      convert ha.div hb h1m using 1; ring
    have hl : HasDerivAt (fun y ↦ Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      convert hq.log (div_ne_zero h1p h1m) using 1; field_simp [h1p, h1m, h12]; ring
    have hlin : HasDerivAt (fun y ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    convert hl.sub hlin using 1; field_simp [h12]; ring
  have hgt : f 0 < f t := strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
      exact div_pos (mul_pos two_pos (sq_pos_of_pos hx.1)) (by nlinarith [hx.1, hx.2]))
    (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0
  dsimp [f] at hgt; simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero] at hgt; linarith

/-- Trapezoidal upper bound `log(1 + t) < t (2 + t) / (2 (1 + t))` for `t > 0`. -/
theorem log_one_add_lt_trap {t : ℝ} (ht0 : 0 < t) :
    Real.log (1 + t) < t * (2 + t) / (2 * (1 + t)) := by
  let f : ℝ → ℝ := fun x ↦ x * (2 + x) / (2 * (1 + x)) - Real.log (1 + x)
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (x ^ 2 / (2 * (1 + x) ^ 2)) x := fun x hx ↦ by
    have h1p : 1 + x ≠ 0 := by linarith [hx.1]
    have ha : HasDerivAt (fun y ↦ y * (2 + y)) (2 + 2 * x) x := by
      convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_add (2 : ℝ)) using 1; ring
    have hb : HasDerivAt (fun y ↦ 2 * (1 + y)) 2 x := by
      convert ((hasDerivAt_id' x).const_add (1 : ℝ)).const_mul (2 : ℝ) using 1; ring
    have hq : HasDerivAt (fun y ↦ y * (2 + y) / (2 * (1 + y)))
        ((4 + 4 * x + 2 * x ^ 2) / (2 * (1 + x)) ^ 2) x := by
          convert ha.div hb (by positivity) using 1; ring
    have hl : HasDerivAt (fun y ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add (1 : ℝ)).log h1p
    convert hq.sub hl using 1; field_simp [h1p]; ring
  have hgt : f 0 < f t := strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
      have hx0 : 0 < x := hx.1
      exact div_pos (sq_pos_of_pos hx0) (by positivity))
    (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0
  dsimp [f] at hgt; simp only [zero_mul, zero_div, add_zero, Real.log_one,
    sub_zero] at hgt; linarith

/-- Tight explicit upper and lower bounds for the `n`-th harmonic number around `log n + γ`. -/
theorem harmonic_tight_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant < (harmonic n : ℝ) ∧
      (harmonic n : ℝ) < Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) := by
  let a : ℕ → ℝ := fun m ↦ (harmonic (m + 1) : ℝ) - Real.log (((m + 1 : ℕ) : ℝ) + 1 / 2)
  let b : ℕ → ℝ := fun m ↦ (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) -
    1 / (2 * ((m + 1 : ℕ) : ℝ))
  have ha_anti : StrictAnti a := strictAnti_nat_of_succ_lt fun m ↦ by
    dsimp [a]; rw [harmonic_succ (m + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    set t : ℝ := 1 / (2 * (m : ℝ) + 4)
    have hlt := log_one_add_div_one_sub_gt (by dsimp [t]; positivity : 0 < t)
      (by dsimp [t]; rw [div_lt_one (by positivity)]; linarith)
    have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have hq : (1 + t) / (1 - t) = ((m : ℝ) + 2 + 1 / 2) / ((m : ℝ) + 1 + 1 / 2) := by
      rw [div_eq_div_iff (by linarith) (by positivity)]
      dsimp [t]
      field_simp [show (2 * (m : ℝ) + 4) ≠ 0 by positivity]
      ring
    rw [hq, Real.log_div (by positivity) (by positivity)] at hlt
    have h2t : 2 * t = ((m : ℝ) + 2)⁻¹ := by
      dsimp [t]; field_simp [show (m : ℝ) + 2 ≠ 0 by positivity]; ring
    have hcast1 : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
    have hcast2 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]; linarith
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [b]; rw [harmonic_succ (m + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    set t : ℝ := 1 / ((m : ℝ) + 1)
    have hlt := log_one_add_lt_trap (by dsimp [t]; positivity : 0 < t)
    have h1 : 1 + t = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
      dsimp [t]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
    have h2 : t * (2 + t) / (2 * (1 + t)) =
        ((m : ℝ) + 2)⁻¹ - 1 / (2 * ((m : ℝ) + 2)) + 1 / (2 * ((m : ℝ) + 1)) := by
      dsimp [t]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (m : ℝ) + 2 ≠
        0 by positivity]; ring
    rw [h2, h1, Real.log_div (by positivity) (by positivity)] at hlt
    have hcast1 : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
    have hcast2 : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]; linarith
  have hlim_b : Filter.Tendsto b Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_eulerMascheroniSeq'.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [one_div, mul_inv, mul_comm] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul (2 : ℝ)⁻¹
    have hsub := h1.sub h2; simp only [sub_zero] at hsub
    exact hsub.congr fun m ↦ by simp [b, Real.eulerMascheroniSeq']
  have hlim_a : Filter.Tendsto a Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_eulerMascheroniSeq'.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun m : ℕ ↦ Real.log (((m + 1 : ℕ) : ℝ) + 1 / 2) -
        Real.log ((m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun m ↦ sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))
        (fun m ↦ ?_) (by
          simpa [one_div, mul_inv, mul_comm] using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul
            (2 : ℝ)⁻¹)
      rw [← Real.log_div (by positivity) (by positivity)]
      calc Real.log ((((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ))
          ≤ (((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = ((m : ℝ) + 1)⁻¹ * (2 : ℝ)⁻¹ := by
            push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
    have hsub := h1.sub h2; simp only [sub_zero] at hsub
    exact hsub.congr fun m ↦ by dsimp [a, Real.eulerMascheroniSeq']; ring
  have ha_gt : Real.eulerMascheroniConstant < a (n - 1) :=
    lt_of_le_of_lt (le_of_tendsto hlim_a (Filter.eventually_atTop.mpr ⟨n,
      fun m hm ↦ ha_anti.antitone hm⟩))
      (ha_anti (by omega : n - 1 < n))
  have hb_lt : b (n - 1) < Real.eulerMascheroniConstant :=
    lt_of_lt_of_le (hb_mono (by omega : n - 1 < n))
      (ge_of_tendsto hlim_b (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hb_mono.monotone hm⟩))
  have hidx : n - 1 + 1 = n := by omega
  dsimp [a, b] at ha_gt hb_lt; rw [hidx] at ha_gt hb_lt
  exact ⟨by linarith, by linarith⟩

/-- Explicit numerical lower bound `0.5768 < γ` for the Euler–Mascheroni constant. -/
theorem eulerMascheroni_gt_const : (5768 / 10000 : ℝ) < Real.eulerMascheroniConstant := by
  have h16 := (harmonic_tight_bounds (n := 16) (by omega)).2
  have hH16 : (harmonic 16 : ℝ) = 2436559 / 720720 := by
    simp only [harmonic_succ, harmonic_zero, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Rat.cast_zero]
    norm_num
  have hlog16 : Real.log ((16 : ℕ) : ℝ) = 4 * Real.log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  rw [hH16, hlog16] at h16
  have hlog2 := Real.log_two_lt_d9
  norm_num at h16; linarith

private def smallPrimesList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def fastSqf (k : ℕ) : Bool := smallPrimesList.all (fun p ↦ k % (p * p) != 0)

private def fastPhi (k : ℕ) : ℕ :=
  let prod := smallPrimesList.foldl (fun acc p ↦ if k % p == 0 then acc * p else acc) 1
  let phiP := smallPrimesList.foldl (fun acc p ↦ if k % p == 0 then acc * (p - 1) else acc) 1
  let rem := k / prod
  phiP * (if rem == 1 then 1 else rem - 1)

private def checkL1Step : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, accL, accH => some (accL, accH)
  | fuel + 1, k, accL, accH =>
    let accL' := if fastSqf k then accL + 1000000 / fastPhi k else accL
    let accH' := accH + 1000000 / k + 1
    if (k < 2 || accH' + 416000 ≤ accL') && (k < 6 || accH' + 587000 ≤ accL') &&
        (k < 10 || accH' + 644000 ≤ accL') && (k < 30 || accH' + 706000 ≤ accL') then
      checkL1Step fuel (k + 1) accL' accH'
    else none

private lemma checkL1Step_add : ∀ f1 f2 k a b p1 p2,
    checkL1Step f1 k a b = some p1 → checkL1Step f2 (k + f1) p1.1 p1.2 = some p2 →
    checkL1Step (f1 + f2) k a b = some p2
  | 0, _, _, _, _, _, _, h1, h2 => by
    simp only [checkL1Step, Option.some.injEq] at h1; subst h1; simpa using h2
  | f1 + 1, f2, k, a, b, p1, p2, h1, h2 => by
    rw [show f1 + 1 + f2 = (f1 + f2) + 1 by omega]; dsimp only [checkL1Step] at h1 ⊢
    set accL' := if fastSqf k = true then a + 1000000 / fastPhi k else a
    set accH' := b + 1000000 / k + 1
    by_cases hc : ((decide (k < 2) || decide (accH' + 416000 ≤ accL')) &&
        (decide (k < 6) || decide (accH' + 587000 ≤ accL')) &&
        (decide (k < 10) || decide (accH' + 644000 ≤ accL')) &&
        (decide (k < 30) || decide (accH' + 706000 ≤ accL'))) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact checkL1Step_add f1 f2 (k + 1) accL' accH' p1 p2 h1
        (by rwa [show k + 1 + f1 = k + (f1 + 1) by omega])
    · simp only [hc] at h1; cases h1

private lemma checkL1Step_500 : checkL1Step 500 1 0 0 = some (7549370, 6793101) := by
  have c1 : checkL1Step 100 1 0 0 = some (5910522, 5187440) := by decide
  have c2 : checkL1Step 100 101 5910522 5187440 = some (6620118, 5878145) := by decide
  have c3 : checkL1Step 100 201 6620118 5878145 = some (7032756, 6282835) := by decide
  have c4 : checkL1Step 100 301 7032756 6282835 = some (7316666, 6570151) := by decide
  have c5 : checkL1Step 100 401 7316666 6570151 = some (7549370, 6793101) := by decide
  exact checkL1Step_add 400 100 1 0 0 _ _
    (checkL1Step_add 300 100 1 0 0 _ _
      (checkL1Step_add 200 100 1 0 0 _ _ (checkL1Step_add 100 100 1 0 0 _ _ c1 c2) c3) c4) c5

private lemma fastSqf_sound {k : ℕ} (hk1 : 1 ≤ k) (hk500 : k ≤ 500) (hf : fastSqf k = true) :
    Squarefree k := by
  rw [Nat.squarefree_iff_prime_squarefree]; intro p hp hpp
  have hle22 : p ≤ 22 := by
    by_contra hgt; push Not at hgt
    have := Nat.mul_le_mul (show 23 ≤ p by omega) (show 23 ≤ p by omega)
    have := Nat.le_of_dvd (by omega) hpp; omega
  have hmem : p ∈ smallPrimesList := by
    dsimp [smallPrimesList]
    interval_cases p <;> first | decide | (exfalso; revert hp; decide)
  have hne := List.all_eq_true.mp hf p hmem
  simp only [bne_iff_ne, ne_eq] at hne
  exact hne (Nat.mod_eq_zero_of_dvd hpp)

private lemma fastPhi_ge_totient {k : ℕ} (hk1 : 1 ≤ k) (hsq : Squarefree k) :
    k.totient ≤ fastPhi k ∧ 1 ≤ fastPhi k := by
  have hfold : ∀ (l : List ℕ) (prod0 phi0 : ℕ), l.Nodup → (∀ p ∈ l, Nat.Prime p) →
      prod0 ∣ k → prod0.totient = phi0 → 1 ≤ prod0 → 1 ≤ phi0 → (∀ p ∈ l, ¬ p ∣ prod0) →
      let prod := l.foldl (fun acc p ↦ if k % p == 0 then acc * p else acc) prod0
      let phiP := l.foldl (fun acc p ↦ if k % p == 0 then acc * (p - 1) else acc) phi0
      prod ∣ k ∧ prod.totient = phiP ∧ 1 ≤ prod ∧ 1 ≤ phiP := by
    intro l; induction l with
    | nil => intro prod0 phi0 _ _ hd ht h1 h2 _; exact ⟨hd, ht, h1, h2⟩
    | cons p tl ih =>
      intro prod0 phi0 hnd hpr hd ht h1 h2 hndvd; rw [List.nodup_cons] at hnd
      have hp : Nat.Prime p := hpr p List.mem_cons_self
      have htl_pr : ∀ q ∈ tl, Nat.Prime q := fun q hq ↦ hpr q (List.mem_cons_of_mem p hq)
      simp only [List.foldl_cons]
      by_cases hpk : k % p = 0
      · have hpd : p ∣ k := Nat.dvd_of_mod_eq_zero hpk
        have hcop : Nat.Coprime prod0 p :=
          (hp.coprime_iff_not_dvd.mpr (hndvd p List.mem_cons_self)).symm
        have htot_m : (prod0 * p).totient = phi0 * (p - 1) := by
          rw [Nat.totient_mul hcop, ht, Nat.totient_prime hp]
        simp only [hpk, beq_self_eq_true, ↓reduceIte]
        exact ih (prod0 * p) (phi0 * (p - 1)) hnd.2 htl_pr (hcop.mul_dvd_of_dvd_of_dvd hd hpd)
          htot_m (Nat.mul_pos h1 hp.pos) (Nat.mul_pos h2 (Nat.sub_pos_of_lt hp.one_lt))
          fun q hq hqm ↦ by
            rcases (htl_pr q hq).dvd_mul.mp hqm with hq0 | hqp
            · exact hndvd q (List.mem_cons_of_mem p hq) hq0
            · exact hnd.1
                (((hp.eq_one_or_self_of_dvd q hqp).resolve_left (htl_pr q hq).ne_one) ▸ hq)
      · have hbf : (k % p == 0) = false := beq_false_of_ne hpk
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact ih prod0 phi0 hnd.2 htl_pr hd ht h1 h2 fun q hq ↦ hndvd q (List.mem_cons_of_mem p hq)
  have hsp_pr : ∀ p ∈ smallPrimesList, Nat.Prime p := fun p hp ↦ by
    dsimp [smallPrimesList] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hdvd, htot, hprod1, hphi1⟩ := hfold smallPrimesList 1 1 (by decide) hsp_pr
    (one_dvd k) rfl (le_refl 1) (le_refl 1) fun p hp h ↦ (hsp_pr p hp).not_dvd_one h
  dsimp only [fastPhi]
  set prod := smallPrimesList.foldl (fun acc p ↦ if k % p == 0 then acc * p else acc) 1
  set phiP := smallPrimesList.foldl (fun acc p ↦ if k % p == 0 then acc * (p - 1) else acc) 1
  have hmul : prod * (k / prod) = k := Nat.mul_div_cancel' hdvd
  have hcop : Nat.Coprime prod (k / prod) := Nat.coprime_of_dvd' fun p hp h1 h2 ↦
    absurd (hsq p ((Nat.mul_dvd_mul h1 h2).trans (dvd_of_eq hmul))) hp.not_isUnit
  have hktot : k.totient = phiP * (k / prod).totient := by
    conv_lhs => rw [← hmul]
    rw [Nat.totient_mul hcop, htot]
  have hrem_pos : 1 ≤ k / prod := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hprod1
  by_cases hrem1 : (k / prod == 1) = true
  · have heq1 : k / prod = 1 := beq_iff_eq.mp hrem1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrem1 h), hktot, heq1, Nat.totient_one]; omega
  · have hne : k / prod ≠ 1 := by simpa using hrem1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrem1), hktot]
    have hlt1 : (k / prod).totient < k / prod := Nat.totient_lt (k / prod) (by omega)
    exact ⟨Nat.mul_le_mul_left phiP (by omega), Nat.mul_pos hphi1 (by omega)⟩

private lemma harmonic_eq_sum_Icc (m : ℕ) :
    (harmonic m : ℝ) = ∑ i ∈ Finset.Icc 1 m, ((i : ℝ)⁻¹) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

/-- Explicit piecewise lower bounds for `sieveHarmonicSum 1 n` on `1 ≤ n ≤ 500`. -/
theorem sieveHarmonicSum_one_small_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn500 : n ≤ 500) :
    Real.log (n : ℝ) + 99 / 100 ≤ sieveHarmonicSum 1 n ∧
      (6 ≤ n → Real.log (n : ℝ) + 116 / 100 ≤ sieveHarmonicSum 1 n) ∧
      (10 ≤ n → Real.log (n : ℝ) + 122 / 100 ≤ sieveHarmonicSum 1 n) ∧
      (30 ≤ n → Real.log (n : ℝ) + 128 / 100 ≤ sieveHarmonicSum 1 n) := by
  have hstep : ∀ fuel k accL accH out, checkL1Step fuel k accL accH = some out →
      ∀ j, j < fuel →
        let m := k + j
        let sL := accL + ∑ i ∈ Finset.Icc k m, if fastSqf i then 1000000 / fastPhi i else 0
        let sH := accH + ∑ i ∈ Finset.Icc k m, (1000000 / i + 1)
        (2 ≤ m → sH + 416000 ≤ sL) ∧ (6 ≤ m → sH + 587000 ≤ sL) ∧
          (10 ≤ m → sH + 644000 ≤ sL) ∧ (30 ≤ m → sH + 706000 ≤ sL) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ j hj; omega
    | succ fuel ih =>
      intro k accL accH out hok j hj; dsimp only [checkL1Step] at hok
      set accL' := if fastSqf k = true then accL + 1000000 / fastPhi k else accL
      set accH' := accH + 1000000 / k + 1
      by_cases hc : ((decide (k < 2) || decide (accH' + 416000 ≤ accL')) &&
          (decide (k < 6) || decide (accH' + 587000 ≤ accL')) &&
          (decide (k < 10) || decide (accH' + 644000 ≤ accL')) &&
          (decide (k < 30) || decide (accH' + 706000 ≤ accL'))) = true
      · simp only [hc, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases j with _ | j
        · simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
          have hL_eq : accL + (if fastSqf k = true then 1000000 / fastPhi k else 0) = accL' := by
            dsimp [accL']; split_ifs <;> omega
          have hH_eq : accH + (1000000 / k + 1) = accH' := by dsimp [accH']; omega
          rw [hL_eq, hH_eq]
          exact ⟨fun h ↦ hc.1.1.1.resolve_left (by omega), fun h ↦ hc.1.1.2.resolve_left (by omega),
            fun h ↦ hc.1.2.resolve_left (by omega), fun h ↦ hc.2.resolve_left (by omega)⟩
        · have hrec := ih (k + 1) accL' accH' out hok j (by omega)
          have hIcc : Finset.Icc k (k + (j + 1)) = insert k (Finset.Icc (k + 1) (k + 1 + j)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k ∉ Finset.Icc (k + 1) (k + 1 + j) := by simp only [Finset.mem_Icc]; omega
          have hsL : accL + ∑ i ∈ Finset.Icc k (k + (j + 1)),
                (if fastSqf i then 1000000 / fastPhi i else 0) =
              accL' + ∑ i ∈ Finset.Icc (k + 1) (k + 1 + j),
                if fastSqf i then 1000000 / fastPhi i else 0 := by
            rw [hIcc, Finset.sum_insert hnot]; dsimp [accL']; split_ifs <;> omega
          have hsH : accH + ∑ i ∈ Finset.Icc k (k + (j + 1)), (1000000 / i + 1) =
              accH' + ∑ i ∈ Finset.Icc (k + 1) (k + 1 + j), (1000000 / i + 1) := by
            rw [hIcc, Finset.sum_insert hnot]; dsimp [accH']; omega
          have hkeq : k + (j + 1) = k + 1 + j := by omega
          dsimp only; rw [hsL, hsH, hkeq]; exact hrec
      · simp only [hc] at hok; cases hok
  have hchk := hstep 500 1 0 0 _ checkL1Step_500 (n - 1) (by omega)
  simp only [zero_add, show 1 + (n - 1) = n by omega] at hchk
  have hL_le : ((∑ i ∈ Finset.Icc 1 n, if fastSqf i then 1000000 / fastPhi i else 0 : ℕ) : ℝ) /
      1000000 ≤ sieveHarmonicSum 1 n := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    dsimp only [sieveHarmonicSum]; rw [Finset.sum_filter, Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    by_cases hf : fastSqf i = true
    · have hsq := fastSqf_sound hi.1 (hi.2.trans hn500) hf
      have ⟨hφ_le, hφ_pos⟩ := fastPhi_ge_totient hi.1 hsq
      simp only [hf, ↓reduceIte, hsq, Nat.coprime_one_right_eq_true, and_self]
      have hdiv : ((1000000 / fastPhi i : ℕ) : ℝ) * (fastPhi i : ℝ) ≤ 1000000 := by
        exact_mod_cast Nat.div_mul_le_self 1000000 (fastPhi i)
      calc ((1000000 / fastPhi i : ℕ) : ℝ)
          ≤ 1000000 / (fastPhi i : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hφ_pos)).mpr hdiv
        _ ≤ (i.totient : ℝ)⁻¹ * 1000000 := by
          rw [mul_comm, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (by norm_num)
            (Nat.cast_pos.mpr (Nat.totient_pos.mpr hi.1)) (Nat.cast_le.mpr hφ_le)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]; split_ifs <;> positivity
  have hH_le : (harmonic n : ℝ) ≤
      ((∑ i ∈ Finset.Icc 1 n, (1000000 / i + 1) : ℕ) : ℝ) / 1000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), harmonic_eq_sum_Icc, Finset.sum_mul,
      Nat.cast_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_; simp only [Finset.mem_Icc] at hi
    have hlt : 1000000 < (1000000 / i + 1) * i := by
      have := Nat.div_add_mod 1000000 i; have := Nat.mod_lt 1000000 hi.1; nlinarith
    rw [inv_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hi.1)]; exact_mod_cast hlt.le
  have hH_lb : Real.log (n : ℝ) + 5768 / 10000 < (harmonic n : ℝ) := by
    have h1 := (harmonic_tight_bounds hn1).1
    have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1 / 2) :=
      Real.log_le_log (Nat.cast_pos.mpr hn1) (by linarith)
    linarith [eulerMascheroni_gt_const]
  refine ⟨?_, fun h6 ↦ ?_, fun h10 ↦ ?_, fun h30 ↦ ?_⟩
  · by_cases hn2 : n = 1
    · subst hn2
      have h1 : sieveHarmonicSum 1 1 = 1 := by
        dsimp only [sieveHarmonicSum]
        rw [show (Finset.Icc 1 1).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r 1) = {1} by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun h ↦ by omega, fun h ↦ by subst h; simp⟩]; simp
      simp [h1]; norm_num
    · have h2 : (((∑ i ∈ Finset.Icc 1 n, (1000000 / i + 1) : ℕ) : ℝ) + 416000) ≤
          ((∑ i ∈ Finset.Icc 1 n, if fastSqf i then 1000000 / fastPhi i else 0 : ℕ) : ℝ) := by
        exact_mod_cast hchk.1 (by omega)
      linarith
  · have h : (((∑ i ∈ Finset.Icc 1 n, (1000000 / i + 1) : ℕ) : ℝ) + 587000) ≤
        ((∑ i ∈ Finset.Icc 1 n, if fastSqf i then 1000000 / fastPhi i else 0 : ℕ) : ℝ) := by
      exact_mod_cast hchk.2.1 h6
    linarith
  · have h : (((∑ i ∈ Finset.Icc 1 n, (1000000 / i + 1) : ℕ) : ℝ) + 644000) ≤
        ((∑ i ∈ Finset.Icc 1 n, if fastSqf i then 1000000 / fastPhi i else 0 : ℕ) : ℝ) := by
      exact_mod_cast hchk.2.2.1 h10
    linarith
  · have h : (((∑ i ∈ Finset.Icc 1 n, (1000000 / i + 1) : ℕ) : ℝ) + 706000) ≤
        ((∑ i ∈ Finset.Icc 1 n, if fastSqf i then 1000000 / fastPhi i else 0 : ℕ) : ℝ) := by
      exact_mod_cast hchk.2.2.2 h30
    linarith

private lemma sum_inv_coprime_six_eq (Y : ℕ) :
    ∑ b ∈ (Finset.Icc 1 Y).filter (Nat.Coprime · 6), ((b : ℝ)⁻¹) =
      (harmonic Y : ℝ) - (1 / 2 : ℝ) * (harmonic (Y / 2) : ℝ) -
        (1 / 3 : ℝ) * (harmonic (Y / 3) : ℝ) + (1 / 6 : ℝ) * (harmonic (Y / 6) : ℝ) := by
  have hdvd_sum : ∀ d : ℕ, 1 ≤ d → ∑ b ∈ (Finset.Icc 1 Y).filter (d ∣ ·), ((b : ℝ)⁻¹) =
      ((d : ℝ)⁻¹) * (harmonic (Y / d) : ℝ) := fun d hd ↦ by
    rw [harmonic_eq_sum_Icc, Finset.mul_sum]
    refine Finset.sum_bij (fun b _ ↦ b / d)
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hb.1.1 hb.2) hd, Nat.div_le_div_right hb.1.2⟩)
      (fun b₁ h₁ b₂ h₂ heq ↦ by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq])
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨d * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hj.1,
          (Nat.mul_le_mul_left d hj.2).trans (Nat.mul_div_le Y d)⟩, dvd_mul_right d j⟩,
          Nat.mul_div_cancel_left j hd⟩)
      (fun b hb ↦ by rw [← mul_inv, ← Nat.cast_mul,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2])
  have h1 := hdvd_sum 2 (by omega); have h2 := hdvd_sum 3 (by omega); have h3 :=
    hdvd_sum 6 (by omega)
  simp only [Finset.sum_filter, Nat.cast_ofNat, one_div] at h1 h2 h3 ⊢
  rw [harmonic_eq_sum_Icc, ← h1, ← h2, ← h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hcop6 : Nat.Coprime b 6 ↔ ¬ (2 ∣ b) ∧ ¬ (3 ∣ b) := by
    refine ⟨fun hc ↦ ⟨fun h2 ↦ by have := Nat.dvd_gcd h2 (by decide : 2 ∣ 6); omega,
      fun h3 ↦ by have := Nat.dvd_gcd h3 (by decide : 3 ∣ 6); omega⟩, fun ⟨h2, h3⟩ ↦ ?_⟩
    set g := Nat.gcd b 6
    have hg : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 6 := by
      have hd : g ∣ 6 := Nat.gcd_dvd_right b 6
      have hpos : 0 < g := Nat.gcd_pos_of_pos_right b (by omega)
      have hle : g ≤ 6 := Nat.le_of_dvd (by omega) hd
      interval_cases g <;> simp_all
    rcases hg with h | h | h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_left b 6) h2
    · exact absurd (h ▸ Nat.gcd_dvd_left b 6) h3
    · exact absurd ((by decide : 2 ∣ 6).trans (h ▸ Nat.gcd_dvd_left b 6)) h2
  have h6d : (6 ∣ b) ↔ (2 ∣ b) ∧ (3 ∣ b) := ⟨fun h ↦ ⟨(by decide : 2 ∣ 6).trans h,
    (by decide : 3 ∣ 6).trans h⟩,
    fun ⟨h2, h3⟩ ↦ (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3⟩
  by_cases h2b : 2 ∣ b <;> by_cases h3b : 3 ∣ b <;> simp [hcop6, h6d, h2b, h3b]

private lemma sum_geom_Icc_le_inv_sub_one {p K : ℕ} (hp : 2 ≤ p) :
    ∑ j ∈ Finset.Icc 1 K, ((p : ℝ)⁻¹) ^ j ≤ ((p : ℝ) - 1)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set r : ℝ := (p : ℝ)⁻¹
  have hr0 : 0 < r := by dsimp [r]; positivity
  have htel : (1 - r) * ∑ j ∈ Finset.Icc 1 K, r ^ j = r - r ^ (K + 1) := by
    clear hp hp2 hr0
    induction K with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]; ring
  have hle : ∑ j ∈ Finset.Icc 1 K, r ^ j ≤ r / (1 - r) :=
    (le_div_iff₀ (by dsimp [r]; rw [sub_pos, inv_lt_one_iff₀]; right; linarith)).mpr
      (by rw [mul_comm, htel]; linarith [pow_nonneg hr0.le (K + 1)])
  exact hle.trans_eq (by
    dsimp [r]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith])

private lemma sum_inv_primeFactors_eq_le (Y : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    ∑ b ∈ (Finset.Icc 1 Y).filter (fun b ↦ b.primeFactors = T), ((b : ℝ)⁻¹) ≤
      ∏ p ∈ T, ((p : ℝ) - 1)⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 Y).filter (fun b ↦ b.primeFactors = ∅) ⊆ {1} := fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hb ⊢
      rcases Nat.primeFactors_eq_empty.mp hb.2 with rfl | rfl <;> omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (by simp)
  | insert p T' hpT' ih =>
    have hp : Nat.Prime p := hT p (Finset.mem_insert_self p T')
    have hT' : ∀ q ∈ T', Nat.Prime q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    let S := (Finset.Icc 1 Y).filter (fun b ↦ b.primeFactors = insert p T')
    let S' := (Finset.Icc 1 Y).filter (fun b ↦ b.primeFactors = T')
    let ψ : ℕ → ℕ × ℕ := fun b ↦ (b.factorization p, b / p ^ b.factorization p)
    have hmem : ∀ b ∈ S, ψ b ∈ Finset.Icc 1 Y ×ˢ S' := fun b hb ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hpmem : p ∈ b.primeFactors := by rw [hb.2]; exact Finset.mem_insert_self p T'
      have he_pos : 1 ≤ b.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization b ▸ hpmem))
      have hdvd : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
      have he_le : b.factorization p ≤ Y := by
        have h1 : 2 ^ b.factorization p ≤ b :=
          (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hb.1.1 hdvd)
        have h2 : b.factorization p < 2 ^ b.factorization p := Nat.lt_two_pow_self
        omega
      set c := b / p ^ b.factorization p
      have hbc : p ^ b.factorization p * c = b := Nat.mul_div_cancel' hdvd
      have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hb.1.1 hdvd) (pow_pos hp.pos _)
      have hc_le : c ≤ Y := (Nat.div_le_self b _).trans hb.1.2
      have hcop : Nat.Coprime (p ^ b.factorization p) c :=
        (Nat.coprime_ordCompl hp hb0).pow_left _
      have hc_pf : c.primeFactors = T' := by
        have hmul_pf : b.primeFactors = (p ^ b.factorization p).primeFactors ∪ c.primeFactors := by
          conv_lhs => rw [← hbc]
          exact Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega)
        have hpp_pf : (p ^ b.factorization p).primeFactors = {p} := by
          rw [Nat.primeFactors_pow _ (by omega), hp.primeFactors]
        have hp_not_c : p ∉ c.primeFactors := fun hpc ↦
          hp.not_dvd_one <| (Nat.dvd_gcd (dvd_pow_self p (by omega))
            (Nat.dvd_of_mem_primeFactors hpc)).trans (dvd_of_eq hcop.gcd_eq_one)
        rw [hb.2, hpp_pf] at hmul_pf
        ext q; constructor
        · intro hq
          have : q ∈ insert p T' := by rw [hmul_pf]; exact Finset.mem_union_right _ hq
          exact (Finset.mem_insert.mp this).resolve_left fun hqp ↦ hp_not_c (hqp ▸ hq)
        · intro hq
          have : q ∈ ({p} ∪ c.primeFactors : Finset ℕ) := by
            rw [← hmul_pf]; exact Finset.mem_insert_of_mem hq
          rcases Finset.mem_union.mp this with hqp | hqc
          · exact absurd ((Finset.mem_singleton.mp hqp) ▸ hq) hpT'
          · exact hqc
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩, hc_pf⟩⟩
    have hinj : Set.InjOn ψ S := fun b₁ _ b₂ _ heq ↦ by
      have h1 : b₁.factorization p = b₂.factorization p := congrArg Prod.fst heq
      have h2 : b₁ / p ^ b₁.factorization p = b₂ / p ^ b₂.factorization p := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd b₁ p),
        ← Nat.mul_div_cancel' (Nat.ordProj_dvd b₂ p), h2, h1]
    let fP : ℕ × ℕ → ℝ := fun x ↦ ((p : ℝ)⁻¹) ^ x.1 * ((x.2 : ℝ)⁻¹)
    have hsum_le : ∑ b ∈ S, ((b : ℝ)⁻¹) ≤
        (∑ e ∈ Finset.Icc 1 Y, ((p : ℝ)⁻¹) ^ e) * ∑ c ∈ S', ((c : ℝ)⁻¹) := by
      calc ∑ b ∈ S, ((b : ℝ)⁻¹)
          = ∑ b ∈ S, fP (ψ b) := Finset.sum_congr rfl fun b _ ↦ by
            have hbc : p ^ b.factorization p * (b / p ^ b.factorization p) = b :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
            dsimp [fP, ψ]; rw [inv_pow, ← mul_inv, ← Nat.cast_pow, ← Nat.cast_mul, hbc]
        _ = ∑ x ∈ S.image ψ, fP x :=
            (Finset.sum_image (f := fP) fun a ha b hb h ↦ hinj ha hb h).symm
        _ ≤ ∑ x ∈ Finset.Icc 1 Y ×ˢ S', fP x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
              fun _ _ _ ↦ by dsimp [fP]; positivity
        _ = (∑ e ∈ Finset.Icc 1 Y, ((p : ℝ)⁻¹) ^ e) * ∑ c ∈ S', ((c : ℝ)⁻¹) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.prod_insert hpT']
    exact hsum_le.trans (mul_le_mul (sum_geom_Icc_le_inv_sub_one hp.two_le) (ih hT')
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (inv_nonneg.mpr (by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith)))

private lemma sum_inv_coprime_six_fiber_le (Y s : ℕ) (hs_sq : Squarefree s) (hs_pos : 1 ≤ s) :
    ∑ b ∈ ((Finset.Icc 1 Y).filter (Nat.Coprime · 6)).filter
        (fun b ↦ (∏ p ∈ b.primeFactors, p) = s), ((b : ℝ)⁻¹) ≤ (s.totient : ℝ)⁻¹ := by
  classical
  have hsub : ((Finset.Icc 1 Y).filter (Nat.Coprime · 6)).filter
      (fun b ↦ (∏ p ∈ b.primeFactors, p) = s) ⊆
      (Finset.Icc 1 Y).filter (fun b ↦ b.primeFactors = s.primeFactors) := fun b hb ↦ by
    simp only [Finset.mem_filter] at hb ⊢
    refine ⟨hb.1.1, ?_⟩
    rw [← hb.2]
    exact (primeFactors_prod_primes fun q hq ↦ Nat.prime_of_mem_primeFactors hq).symm
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_inv_primeFactors_eq_le Y s.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  have htot_eq : ∏ p ∈ s.primeFactors, ((p : ℝ) - 1)⁻¹ = (s.totient : ℝ)⁻¹ := by
    have htot_r : (s.totient : ℝ) = (s : ℝ) * ∏ p ∈ s.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa using congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors s)
    have hs_eq : (s : ℝ) = ∏ p ∈ s.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]; congr 1
      exact (Nat.prod_primeFactors_pow_factorization (by omega : s ≠ 0)).trans
        (Finset.prod_congr rfl fun p hp ↦ by
          rw [Nat.factorization_eq_one_of_squarefree hs_sq (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp), pow_one])
    rw [htot_r, hs_eq, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  exact hle.trans_eq htot_eq

private lemma sum_inv_coprime_six_le_Lsum6 (Y : ℕ) :
    ∑ b ∈ (Finset.Icc 1 Y).filter (Nat.Coprime · 6), ((b : ℝ)⁻¹) ≤ sieveHarmonicSum 6 Y := by
  classical
  let B := (Finset.Icc 1 Y).filter (Nat.Coprime · 6)
  let S := (Finset.Icc 1 Y).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r 6)
  let rad : ℕ → ℕ := fun b ↦ ∏ p ∈ b.primeFactors, p
  have hrad_mem : ∀ b ∈ B, rad b ∈ S := fun b hb ↦ by
    simp only [B, S, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    have hdvd : rad b ∣ b := Nat.prod_primeFactors_dvd b
    exact ⟨⟨Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos,
      (Nat.le_of_dvd hb.1.1 hdvd).trans hb.1.2⟩,
      squarefree_prod_primes fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
        hb.2.coprime_dvd_left hdvd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]; dsimp only [sieveHarmonicSum]
  refine Finset.sum_le_sum fun s hs ↦
    sum_inv_coprime_six_fiber_le Y s (Finset.mem_filter.mp hs).2.1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1

/-- Explicit lower bound `log Q + 1.075 ≤ sieveHarmonicSum 1 Q` for all `Q ≥ 500`. -/
theorem sieveHarmonicSum_one_large_bound {Q : ℕ} (hQ : 500 ≤ Q) :
    Real.log (Q : ℝ) + 1075 / 1000 ≤ sieveHarmonicSum 1 Q := by
  classical
  have hdecomp : sieveHarmonicSum 6 Q + sieveHarmonicSum 6 (Q / 2) +
    (1 / 2 : ℝ) * sieveHarmonicSum 6 (Q / 3) +
      (1 / 2 : ℝ) * sieveHarmonicSum 6 (Q / 6) ≤ sieveHarmonicSum 1 Q := by
    let D6 : Finset ℕ := {1, 2, 3, 6}
    let P := D6.sigma fun r ↦ (Finset.Icc 1 (Q / r)).filter (fun s ↦ Squarefree s ∧ Nat.Coprime s 6)
    let T := (Finset.Icc 1 Q).filter (fun n ↦ Squarefree n ∧ Nat.Coprime n 1)
    have hmem : ∀ p ∈ P, p.1 * p.2 ∈ T := fun ⟨r, s⟩ hp ↦ by
      simp only [P, D6, Finset.mem_sigma, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_Icc] at hp
      have hr_sq : Squarefree r := by
        rcases hp.1 with rfl | rfl | rfl | rfl
        · exact squarefree_one
        · exact (by decide : Nat.Prime 2).squarefree
        · exact (by decide : Nat.Prime 3).squarefree
        · exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
            ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 3).squarefree⟩
      have hr_pos : 1 ≤ r := by rcases hp.1 with rfl | rfl | rfl | rfl <;> omega
      have hr_dvd6 : r ∣ 6 := by rcases hp.1 with rfl | rfl | rfl | rfl <;> decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr_pos hp.2.1.1,
        (Nat.mul_le_mul_left r hp.2.1.2).trans (Nat.mul_div_le Q r)⟩,
        (Nat.squarefree_mul (hp.2.2.2.coprime_dvd_right hr_dvd6).symm).mpr ⟨hr_sq, hp.2.2.1⟩,
        Nat.coprime_one_right _⟩
    have hinj : Set.InjOn (fun p : (r : ℕ) × ℕ ↦ p.1 * p.2) P :=
      fun ⟨r₁, s₁⟩ h₁ ⟨r₂, s₂⟩ h₂ heq ↦ by
      simp only [Finset.mem_coe, P, D6, Finset.mem_sigma, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter] at h₁ h₂
      have hd1 : r₁ ∣ 6 := by rcases h₁.1 with rfl | rfl | rfl | rfl <;> decide
      have hd2 : r₂ ∣ 6 := by rcases h₂.1 with rfl | rfl | rfl | rfl <;> decide
      have hg1 : Nat.gcd (r₁ * s₁) 6 = r₁ := by
        rw [Nat.Coprime.gcd_mul_right_cancel r₁ h₁.2.2.2, Nat.gcd_eq_left hd1]
      have hg2 : Nat.gcd (r₂ * s₂) 6 = r₂ := by
        rw [Nat.Coprime.gcd_mul_right_cancel r₂ h₂.2.2.2, Nat.gcd_eq_left hd2]
      have hr_eq : r₁ = r₂ := by rw [← hg1, ← hg2]; exact congrArg (Nat.gcd · 6) heq
      have hr_pos : 0 < r₁ := by rcases h₁.1 with rfl | rfl | rfl | rfl <;> omega
      exact Sigma.ext hr_eq (heq_of_eq (Nat.eq_of_mul_eq_mul_left hr_pos (hr_eq ▸ heq)))
    have hsum_eq : ∑ p ∈ P, (((p.1 * p.2).totient : ℝ)⁻¹) =
        sieveHarmonicSum 6 Q + sieveHarmonicSum 6 (Q / 2) +
          (1 / 2 : ℝ) * sieveHarmonicSum 6 (Q / 3) + (1 / 2 : ℝ) * sieveHarmonicSum 6 (Q / 6) := by
      rw [Finset.sum_sigma]
      have hinner : ∀ r ∈ D6, ∑ s ∈ (Finset.Icc 1 (Q / r)).filter (fun s ↦ Squarefree s ∧
        Nat.Coprime s 6),
            (((r * s).totient : ℝ)⁻¹) = ((r.totient : ℝ)⁻¹) * sieveHarmonicSum 6 (Q / r) :=
              fun r hr ↦ by
        have hd : r ∣ 6 := by
          simp only [D6, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> decide
        dsimp only [sieveHarmonicSum]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Nat.totient_mul ((Finset.mem_filter.mp hs).2.2.coprime_dvd_right hd).symm,
          Nat.cast_mul, mul_inv]
      rw [Finset.sum_congr rfl hinner]
      simp only [D6, Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
        Finset.sum_insert (by simp : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
        Finset.sum_insert (by simp : (3 : ℕ) ∉ ({6} : Finset ℕ)), Finset.sum_singleton, Nat.div_one]
      have : Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧ Nat.totient 6 = 2 := by
        decide
      rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; norm_num; ring
    let fT : ℕ → ℝ := fun n ↦ (n.totient : ℝ)⁻¹
    calc _ = ∑ p ∈ P, fT (p.1 * p.2) := hsum_eq.symm
      _ = ∑ n ∈ P.image (fun p : (r : ℕ) × ℕ ↦ p.1 * p.2), fT n :=
          (Finset.sum_image (f := fT) fun a ha b hb h ↦ hinj ha hb h).symm
      _ ≤ sieveHarmonicSum 1 Q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
          fun _ _ _ ↦ by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ500 : (500 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hblk : ∀ r ∈ ({1, 2, 3, 6} : Finset ℕ),
      (1 / 3 : ℝ) * (Real.log (Q : ℝ) - Real.log (r : ℝ) + Real.eulerMascheroniConstant) +
        (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 - (1 / 6 : ℝ) * Real.log 6 -
        4 * (r : ℝ) / (1000 - 6 * (r : ℝ)) ≤ sieveHarmonicSum 6 (Q / r) := fun r hr ↦ by
    have h6 := (sum_inv_coprime_six_eq (Q / r)).symm.le.trans (sum_inv_coprime_six_le_Lsum6 (Q / r))
    simp only [Nat.div_div_eq_div_mul, Finset.mem_insert, Finset.mem_singleton] at h6 hr
    have hr6 : r ≤ 6 ∧ 1 ≤ r := by rcases hr with rfl | rfl | rfl | rfl <;> omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr6.2
    have hr_le6 : (r : ℝ) ≤ 6 := by exact_mod_cast hr6.1
    have hden_r : (0 : ℝ) < 1000 - 6 * (r : ℝ) := by linarith
    have hdiv_b : ∀ d ∈ ({1, 2, 3, 6} : Finset ℕ),
        (Q : ℝ) / ((r : ℝ) * (d : ℝ)) - 1 < ((Q / (r * d) : ℕ) : ℝ) ∧
          ((Q / (r * d) : ℕ) : ℝ) ≤ (Q : ℝ) / ((r : ℝ) * (d : ℝ)) ∧ 13 ≤ Q / (r * d) :=
            fun d hd ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have hd6 : d ≤ 6 ∧ 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd6.2
      have hmul_pos : (0 : ℝ) < (r : ℝ) * (d : ℝ) := mul_pos hr_pos hd_pos
      have h1 : ((Q / (r * d) : ℕ) : ℝ) ≤ (Q : ℝ) / ((r : ℝ) * (d : ℝ)) :=
        (le_div_iff₀ hmul_pos).mpr (by exact_mod_cast Nat.div_mul_le_self Q (r * d))
      have hlt : (Q : ℝ) < (((Q / (r * d) : ℕ) : ℝ) + 1) * ((r : ℝ) * (d : ℝ)) := by
        have hnat : Q < (Q / (r * d) + 1) * (r * d) := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ Q (Nat.mul_pos hr6.2 hd6.2)
        exact_mod_cast hnat
      have hle36 : r * d ≤ 36 := Nat.mul_le_mul hr6.1 hd6.1
      have hm13 : 13 * (r * d) ≤ Q := by linarith
      exact ⟨by linarith [(div_lt_iff₀ hmul_pos).mpr hlt], h1,
        (Nat.le_div_iff_mul_le (Nat.mul_pos hr6.2 hd6.2)).mpr hm13⟩
    have hlo : ∀ d ∈ ({1, 6} : Finset ℕ),
        Real.log (Q : ℝ) - Real.log (r : ℝ) - Real.log (d : ℝ) +
          Real.eulerMascheroniConstant - (r : ℝ) * (d : ℝ) / (1000 - 6 * (r : ℝ)) ≤
            (harmonic (Q / (r * d)) : ℝ) := fun d hd ↦ by
      have hd4 : d ∈ ({1, 2, 3, 6} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢; tauto
      obtain ⟨hgt, _, hm13⟩ := hdiv_b d hd4
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        simp only [Finset.mem_insert,
          Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
      have hd_le6 : (d : ℝ) ≤ 6 := by
        simp only [Finset.mem_insert,
          Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
      set y := (Q : ℝ) / ((r : ℝ) * (d : ℝ))
      have hy13 : (13 : ℝ) ≤ y := by
        have : (13 : ℝ) ≤ ((Q / (r * d) : ℕ) : ℝ) := by exact_mod_cast hm13
        linarith [(hdiv_b d hd4).2.1]
      have htb := (harmonic_tight_bounds (by omega : 1 ≤ Q / (r * d))).1
      have hlog_ge : Real.log y - (r : ℝ) * (d : ℝ) / (1000 - 6 * (r : ℝ)) ≤
          Real.log (((Q / (r * d) : ℕ) : ℝ) + 1 / 2) := by
        have h1 : Real.log (y - 1 / 2) ≤ Real.log (((Q / (r * d) : ℕ) : ℝ) + 1 / 2) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2 : Real.log y - Real.log (y - 1 / 2) ≤ (1 / 2 : ℝ) / (y - 1 / 2) := by
          rw [← Real.log_div (by linarith) (by linarith)]
          calc Real.log (y / (y - 1 / 2)) ≤ y / (y - 1 / 2) - 1 :=
                Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
            _ = (1 / 2 : ℝ) / (y - 1 / 2) := by
                rw [div_sub_one (by linarith)]; ring_nf
        have h3 : (1 / 2 : ℝ) / (y - 1 / 2) ≤ (r : ℝ) * (d : ℝ) / (1000 - 6 * (r : ℝ)) := by
          rw [div_le_div_iff₀ (by linarith) hden_r]
          have hy_mul : (r : ℝ) * (d : ℝ) * y = (Q : ℝ) := by
            dsimp [y]; field_simp [hr_pos.ne', hd_pos.ne']
          have hrd_le : (r : ℝ) * (d : ℝ) ≤ 6 * (r : ℝ) := by nlinarith
          nlinarith
        linarith
      have hlogy : Real.log y = Real.log (Q : ℝ) - Real.log (r : ℝ) - Real.log (d : ℝ) := by
        dsimp [y]; rw [Real.log_div hQ_pos.ne' (mul_pos hr_pos hd_pos).ne',
          Real.log_mul hr_pos.ne' hd_pos.ne']; ring
      linarith
    have hhi : ∀ d ∈ ({2, 3} : Finset ℕ),
        (harmonic (Q / (r * d)) : ℝ) ≤
          Real.log (Q : ℝ) - Real.log (r : ℝ) - Real.log (d : ℝ) +
            Real.eulerMascheroniConstant + (r : ℝ) * (d : ℝ) / (1000 - 6 * (r : ℝ)) :=
          fun d hd ↦ by
      have hd4 : d ∈ ({1, 2, 3, 6} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢; tauto
      obtain ⟨hgt, hle, hm13⟩ := hdiv_b d hd4
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        simp only [Finset.mem_insert,
          Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
      have hd_le3 : (d : ℝ) ≤ 3 := by
        simp only [Finset.mem_insert,
          Finset.mem_singleton] at hd; rcases hd with rfl | rfl <;> norm_num
      have htb := (harmonic_tight_bounds (by omega : 1 ≤ Q / (r * d))).2
      set m : ℝ := ((Q / (r * d) : ℕ) : ℝ)
      have hm_ge : (13 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast hm13
      have hlogm_le : Real.log m ≤ Real.log (Q : ℝ) - Real.log (r : ℝ) - Real.log (d : ℝ) := by
        calc Real.log m ≤ Real.log ((Q : ℝ) / ((r : ℝ) * (d : ℝ))) :=
          Real.log_le_log (by linarith) hle
          _ = Real.log (Q : ℝ) - Real.log (r : ℝ) - Real.log (d : ℝ) := by
            rw [Real.log_div hQ_pos.ne' (mul_pos hr_pos hd_pos).ne',
              Real.log_mul hr_pos.ne' hd_pos.ne']; ring
      have herr : 1 / (2 * m) ≤ (r : ℝ) * (d : ℝ) / (1000 - 6 * (r : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) hden_r]
        have hmr : (Q : ℝ) - (r : ℝ) * (d : ℝ) < m * ((r : ℝ) * (d : ℝ)) := by
          have hmul := mul_lt_mul_of_pos_right hgt (mul_pos hr_pos hd_pos)
          have hQeq : ((Q : ℝ) / ((r : ℝ) * (d : ℝ)) - 1) * ((r : ℝ) * (d : ℝ)) =
              (Q : ℝ) - (r : ℝ) * (d : ℝ) := by field_simp [hr_pos.ne', hd_pos.ne']
          linarith
        have hrd_le : 2 * ((r : ℝ) * (d : ℝ)) ≤ 6 * (r : ℝ) := by nlinarith
        nlinarith
      linarith
    have h1 := hlo 1 (by simp); simp only [mul_one, Nat.cast_one, Real.log_one, sub_zero] at h1
    have h2 := hhi 2 (by simp); simp only [Nat.cast_ofNat] at h2
    have h3 := hhi 3 (by simp); simp only [Nat.cast_ofNat] at h3
    have h6' := hlo 6 (by simp); simp only [Nat.cast_ofNat] at h6'
    have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have herr_comb : (r : ℝ) / (1000 - 6 * (r : ℝ)) +
        (1 / 2 : ℝ) * ((r : ℝ) * 2 / (1000 - 6 * (r : ℝ))) +
        (1 / 3 : ℝ) * ((r : ℝ) * 3 / (1000 - 6 * (r : ℝ))) +
        (1 / 6 : ℝ) * ((r : ℝ) * 6 / (1000 - 6 * (r : ℝ))) =
        4 * (r : ℝ) / (1000 - 6 * (r : ℝ)) := by ring
    linarith
  have hb1 := hblk 1 (by simp); have hb2 := hblk 2 (by simp)
  have hb3 := hblk 3 (by simp); have hb6 := hblk 6 (by simp)
  simp only [Nat.cast_one, Real.log_one, sub_zero, Nat.cast_ofNat] at hb1 hb2 hb3 hb6
  have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog3 : (10985 / 10000 : ℝ) < Real.log 3 := by
    have h98 : (2 / 17 : ℝ) < Real.log (9 / 8 : ℝ) := by
      have h := log_one_add_div_one_sub_gt (t := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
      norm_num at h; exact h
    have hrew : Real.log (9 / 8 : ℝ) = 2 * Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
        Real.log_pow, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  have hγ := eulerMascheroni_gt_const
  have hlog2 := Real.log_two_gt_d9
  have hQ1 : Q / 1 = Q := Nat.div_one Q
  rw [hQ1] at hb1
  linarith


/-- Elementary upper bound on the number of primes up to `Q`. -/
theorem primes_le_Q_card_le (Q : ℕ) :
    (#((Finset.Icc 1 Q).filter Nat.Prime) : ℝ) ≤ (Q : ℝ) / 3 + 4 := by
  let S := (Finset.Icc 1 Q).filter Nat.Prime
  let S1 := S.filter (fun p ↦ p = 2 ∨ p = 3)
  let S2 := S.filter (fun p ↦ ¬ (p = 2 ∨ p = 3))
  have hsplit : #S = #S1 + #S2 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hS1 : #S1 ≤ 2 := by
    have hsub : S1 ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
      simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp ⊢; exact hp.2
    exact (Finset.card_le_card hsub).trans (by decide)
  have hS2 : #S2 ≤ 2 * (Q / 6 + 1) := by
    let f : ℕ → ℕ × ℕ := fun p ↦ (p / 6, p % 6)
    let R := (Finset.range (Q / 6 + 1)) ×ˢ ({1, 5} : Finset ℕ)
    have hf_mem : ∀ p ∈ S2, f p ∈ R := fun p hp ↦ by
      simp only [S2, S, Finset.mem_filter, Finset.mem_Icc] at hp
      have h2 : ¬ (2 ∣ p) := fun h ↦ hp.2 (Or.inl (((hp.1.2.eq_one_or_self_of_dvd 2 h).resolve_left
        (by omega)).symm))
      have h3 : ¬ (3 ∣ p) := fun h ↦ hp.2 (Or.inr (((hp.1.2.eq_one_or_self_of_dvd 3 h).resolve_left
        (by omega)).symm))
      simp only [R, Finset.mem_product, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        f]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hp.1.1.2), by omega⟩
    have hf_inj : Set.InjOn f S2 := fun p₁ _ p₂ _ heq ↦ by
      have h1 : p₁ / 6 = p₂ / 6 := congrArg Prod.fst heq
      have h2 : p₁ % 6 = p₂ % 6 := congrArg Prod.snd heq
      omega
    calc #S2 ≤ #R :=
      Finset.card_le_card_of_injOn f (fun p hp ↦ Finset.mem_coe.mpr (hf_mem p hp)) hf_inj
      _ = 2 * (Q / 6 + 1) := by simp [R]; ring
  have hdiv : ((Q / 6 : ℕ) : ℝ) ≤ (Q : ℝ) / 6 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by exact_mod_cast Nat.div_mul_le_self Q 6)
  have hcard : (#S : ℝ) ≤ 2 + 2 * (((Q / 6 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (by omega : #S ≤ 2 + 2 * (Q / 6 + 1))
  linarith

/-- Abel summation identity for weighted sums over `1 ≤ r ≤ Q`. -/
theorem sieveHarmonicSum_abel_sum_weights {Q : ℕ} (hQ : 1 ≤ Q) (f w : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 Q, f r * w r =
      w Q * (∑ r ∈ Finset.Icc 1 Q, f r) +
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (∑ r ∈ Finset.Icc 1 m, f r) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, Q = k + 1 := ⟨Q - 1, by omega⟩
  clear hQ
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have hIcc1 : Finset.Icc 1 (k + 1 + 1) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp only [Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih]
    conv_rhs => arg 2; rw [hIcc2, Finset.sum_insert hnot2]
    ring

/-- Abel-summation lower bound for weighted logarithmic sieve sums. -/
theorem sieveHarmonicSum_abel_log_lower_bound {N Q : ℕ} {a c0 : ℝ} (hN : 1 ≤ N) (hQ : 44 ≤ Q)
    (ha : 0 < a) (hc0 : 1 ≤ c0) (haQ : a * (Q : ℝ) ≤ (N : ℝ)) :
    (c0 - (c0 - 1) * (a / (N : ℝ)) + Real.log (Q : ℝ) - Real.log 2 -
        (a / (2 * (N : ℝ))) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) ≤
      ((N : ℝ) + a * (Q : ℝ))⁻¹ * (Real.log (Q : ℝ) + c0) +
        ∑ m ∈ Finset.Icc 1 (Q - 1),
          (((N : ℝ) + a * (m : ℝ))⁻¹ - ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ))⁻¹) *
            (Real.log (m : ℝ) + c0) := by
  let w : ℕ → ℝ := fun m ↦ ((N : ℝ) + a * (m : ℝ))⁻¹
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : w Q * (Real.log (Q : ℝ) + c0) +
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (Real.log (m : ℝ) + c0) =
      w 1 * c0 + ∑ m ∈ Finset.Icc 1 (Q - 1), w (m + 1) * (Real.log ((m +
        1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    let g : ℕ → ℝ := fun m ↦ if m = 1 then c0 else Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)
    have hpart : ∀ k : ℕ, 1 ≤ k → ∑ r ∈ Finset.Icc 1 k, g r = Real.log (k : ℝ) + c0 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      clear hk
      induction m with
      | zero => simp [g]
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [g, show m + 2 ≠ 1 by omega, ↓reduceIte, show m + 2 - 1 = m + 1 by omega]; ring
    have h1 := sieveHarmonicSum_abel_sum_weights (by omega : 1 ≤ Q) g w
    rw [hpart Q (by omega)] at h1
    have hsum1 : ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (∑ r ∈ Finset.Icc 1 m, g r) =
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (Real.log (m : ℝ) + c0) :=
      Finset.sum_congr rfl fun m hm ↦ by rw [hpart m (Finset.mem_Icc.mp hm).1]
    rw [hsum1] at h1
    rw [← h1, show Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [g, ↓reduceIte]; rw [mul_comm c0 (w 1)]; congr 1
    refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
      (fun m hm ↦ ?_) (fun r hr ↦ ?_)
    · simp only [Finset.mem_Icc] at hr ⊢; omega
    · simp only [Finset.mem_Icc] at hr₁ hr₂; omega
    · simp only [Finset.mem_Icc] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_Icc] at hr
      simp only [show r ≠ 1 by omega, ↓reduceIte, show r - 1 + 1 = r by omega]; ring
  rw [show ((N : ℝ) + a * (Q : ℝ))⁻¹ * (Real.log (Q : ℝ) + c0) +
      ∑ m ∈ Finset.Icc 1 (Q - 1),
        (((N : ℝ) + a * (m : ℝ))⁻¹ - ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ))⁻¹) *
          (Real.log (m : ℝ) + c0) =
      w Q * (Real.log (Q : ℝ) + c0) +
        ∑ m ∈ Finset.Icc 1 (Q - 1), (w m - w (m + 1)) * (Real.log (m : ℝ) + c0) from rfl, hrew]
  have htel : ∑ m ∈ Finset.Icc 1 (Q - 1),
      ((1 / (N : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) -
        (1 / (N : ℝ)) * (Real.log ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) -
          Real.log ((N : ℝ) + a * (m : ℝ)))) =
      (Real.log (Q : ℝ) - (Real.log ((N : ℝ) + a * (Q : ℝ)) - Real.log ((N : ℝ) +
        a))) / (N : ℝ) := by
    have htele_gen : ∀ (F : ℕ → ℝ) (n : ℕ), 1 ≤ n →
        ∑ m ∈ Finset.Icc 1 (n - 1), (F (m + 1) - F m) = F n - F 1 := fun F n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      clear hn
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; ring
    have h1 := htele_gen (fun m ↦ Real.log (m : ℝ)) Q (by omega)
    have h2 := htele_gen (fun m ↦ Real.log ((N : ℝ) + a * (m : ℝ))) Q (by omega)
    rw [Nat.cast_one, Real.log_one, sub_zero] at h1
    rw [Nat.cast_one, mul_one] at h2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]; ring
  have hterm : ∀ m ∈ Finset.Icc 1 (Q - 1),
      ((1 / (N : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) -
        (1 / (N : ℝ)) * (Real.log ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) -
          Real.log ((N : ℝ) + a * (m : ℝ)))) -
      w (m + 1) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
      (a / (2 * (N : ℝ) ^ 2)) * ((m : ℝ)⁻¹) := fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_pos : (0 : ℝ) < (N : ℝ) + a * ((m + 1 : ℕ) : ℝ) := by positivity
    have hDm_pos : (0 : ℝ) < (N : ℝ) + a * (m : ℝ) := by positivity
    have hlog1 : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤
        (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      have ht := log_one_add_lt_trap (inv_pos.mpr hm_pos)
      have h1 : 1 + (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']
      have h2 : (m : ℝ)⁻¹ * (2 + (m : ℝ)⁻¹) / (2 * (1 + (m : ℝ)⁻¹)) =
          (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by linarith]
      rw [h2, h1, Real.log_div hmp1_pos.ne' hm_pos.ne'] at ht; exact ht.le
    have hlog2 : a / ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) ≤
        Real.log ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) - Real.log ((N : ℝ) + a * (m : ℝ)) := by
      rw [← Real.log_div hD_pos.ne' hDm_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hD_pos hDm_pos)
      have h2 : 1 - (((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) / ((N : ℝ) + a * (m : ℝ)))⁻¹ =
          a / ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hD_pos.ne', hDm_pos.ne']; ring
      linarith
    have hcoef : 1 / (N : ℝ) - w (m + 1) =
        a * ((m + 1 : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ))) := by
      dsimp [w]; field_simp [hN_pos.ne', hD_pos.ne']; ring
    have hdiff : (1 / (N : ℝ) - w (m + 1)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) -
        (1 / (N : ℝ)) * (Real.log ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) -
          Real.log ((N : ℝ) + a * (m : ℝ))) ≤
        a / (2 * (N : ℝ) * ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) * (m : ℝ)) := by
      have hA : (1 / (N : ℝ) - w (m + 1)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
          (a * ((m + 1 : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)))) *
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
        rw [hcoef]; exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
      have hB : (1 / (N : ℝ)) * (a / ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ))) ≤
          (1 / (N : ℝ)) * (Real.log ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) -
            Real.log ((N : ℝ) + a * (m : ℝ))) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have hsim : (a * ((m + 1 : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)))) *
            ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m + 1 : ℕ) : ℝ))) -
          (1 / (N : ℝ)) * (a / ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ))) =
          a / (2 * (N : ℝ) * ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) * (m : ℝ)) := by
        field_simp [hN_pos.ne', hD_pos.ne', hm_pos.ne', hmp1_pos.ne']; ring
      linarith
    have hmono : a / (2 * (N : ℝ) * ((N : ℝ) + a * ((m + 1 : ℕ) : ℝ)) * (m : ℝ)) ≤
        (a / (2 * (N : ℝ) ^ 2)) * ((m : ℝ)⁻¹) := by
      rw [show (a / (2 * (N : ℝ) ^ 2)) * ((m : ℝ)⁻¹) = a / (2 * (N : ℝ) * (N : ℝ) * (m : ℝ)) by
        field_simp [hN_pos.ne', hm_pos.ne']]
      have hpos_a : 0 < a * ((m + 1 : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_left ha.le (by positivity)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hm_pos.le)
    linarith
  have hsum_err : (Real.log (Q : ℝ) - (Real.log ((N : ℝ) + a * (Q : ℝ)) - Real.log ((N : ℝ) + a))) /
      (N : ℝ) - ∑ m ∈ Finset.Icc 1 (Q - 1),
        w (m + 1) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
      (a / (2 * (N : ℝ) ^ 2)) * (Real.log (Q : ℝ) + 108 / 100) := by
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, htel, ← Finset.mul_sum, ← harmonic_eq_sum_Icc] at h1
    have hH : (harmonic (Q - 1) : ℝ) ≤ Real.log (Q : ℝ) + 108 / 100 := by
      have htb := (harmonic_tight_bounds (by omega : 1 ≤ Q - 1)).2
      have hγ : Real.eulerMascheroniConstant < 1 := by
        have h1 := (harmonic_tight_bounds (n := 1) (by omega)).1
        have hH1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ]
        have hlog_pos : 0 ≤ Real.log ((1 : ℝ) + 1 / 2) := Real.log_nonneg (by norm_num)
        rw [Nat.cast_one, hH1] at h1; linarith
      have hlog_le : Real.log ((Q - 1 : ℕ) : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
      have hinv : 1 / (2 * ((Q - 1 : ℕ) : ℝ)) ≤ 8 / 100 := by
        have h43 : (43 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 43 ≤ Q - 1)
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  -- Also bound -(log(N+a*Q) - log(N+a)) / N + w 1 * c0:
  -- N + a*Q ≤ 2*N => log(N+a*Q) - log(N+a) ≤ log(2*N/(N+a)) = log 2 - log(1 + a/N) ≤ log 2 -
  -- a/(N+a)
  have hlog_tail : Real.log ((N : ℝ) + a * (Q : ℝ)) - Real.log ((N : ℝ) + a) ≤
      Real.log 2 - a / ((N : ℝ) + a) := by
    have hle1 : Real.log ((N : ℝ) + a * (Q : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h1 : Real.log (2 * (N : ℝ)) - Real.log ((N : ℝ) + a) =
        Real.log 2 - Real.log (((N : ℝ) + a) / (N : ℝ)) := by
      rw [Real.log_mul two_ne_zero hN_pos.ne', Real.log_div (by positivity) hN_pos.ne']; ring
    have h2 : a / ((N : ℝ) + a) ≤ Real.log (((N : ℝ) + a) / (N : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (N : ℝ) + a) hN_pos)
      have heq : 1 - (((N : ℝ) + a) / (N : ℝ))⁻¹ = a / ((N : ℝ) + a) := by
        field_simp [hN_pos.ne', (show (N : ℝ) + a ≠ 0 by positivity)]; ring
      linarith
    linarith
  have hw1 : (c0 - (c0 - 1) * (a / (N : ℝ))) / (N : ℝ) ≤
      w 1 * c0 + (a / ((N : ℝ) + a)) / (N : ℝ) := by
    have hrew1 : w 1 * c0 + (a / ((N : ℝ) + a)) / (N : ℝ) =
        (c0 - (c0 - 1) * (a / ((N : ℝ) + a))) / (N : ℝ) := by
      dsimp [w]; rw [Nat.cast_one, mul_one]
      field_simp [hN_pos.ne', (show (N : ℝ) + a ≠ 0 by positivity)]; ring
    rw [hrew1]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have ha_le : a / ((N : ℝ) + a) ≤ a / (N : ℝ) :=
      div_le_div_of_nonneg_left ha.le hN_pos (by linarith)
    nlinarith
  have herr_rew : (a / (2 * (N : ℝ) ^ 2)) * (Real.log (Q : ℝ) + 108 / 100) =
      ((a / (2 * (N : ℝ))) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) := by ring
  have hcomb : (c0 - (c0 - 1) * (a / (N : ℝ)) + Real.log (Q : ℝ) - Real.log 2 -
        (a / (2 * (N : ℝ))) * (Real.log (Q : ℝ) + 108 / 100)) / (N : ℝ) =
      (c0 - (c0 - 1) * (a / (N : ℝ))) / (N : ℝ) +
        (Real.log (Q : ℝ) - (Real.log 2 - a / ((N : ℝ) + a))) / (N : ℝ) -
        (a / ((N : ℝ) + a)) / (N : ℝ) -
        (a / (2 * (N : ℝ) ^ 2)) * (Real.log (Q : ℝ) + 108 / 100) := by ring
  have hlog_div : (Real.log (Q : ℝ) - (Real.log 2 - a / ((N : ℝ) + a))) / (N : ℝ) ≤
      (Real.log (Q : ℝ) - (Real.log ((N : ℝ) + a * (Q : ℝ)) - Real.log ((N : ℝ) + a))) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hN_pos.le
  linarith



/-- Definitional unfolding lemma for `sieveHarmonicSum`. -/
theorem sieveHarmonicSum_def (k Q : ℕ) :
    sieveHarmonicSum k Q =
      ∑ r ∈ (Finset.Icc 1 Q).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r k),
        ((r.totient : ℝ)⁻¹) := by
  rfl

/-- At truncation `Q = 0`, `sieveHarmonicSum k 0 = 0`. -/
@[simp]
theorem sieveHarmonicSum_zero (k : ℕ) : sieveHarmonicSum k 0 = 0 := by
  rw [sieveHarmonicSum_def]; simp

/-- `sieveHarmonicSum k Q` is always nonnegative. -/
theorem sieveHarmonicSum_nonneg (k Q : ℕ) : 0 ≤ sieveHarmonicSum k Q := by
  rw [sieveHarmonicSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Non-vacuity witness evaluating `sieveHarmonicSum 1 3 = 5 / 2` and
`sieveHarmonicSum 2 3 = 3 / 2`. -/
theorem sieveHarmonicSum_wit :
    sieveHarmonicSum 1 3 = 5 / 2 ∧ sieveHarmonicSum 2 3 = 3 / 2 := by
  have h1 : (Finset.Icc 1 3).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r 1) = {1, 2, 3} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, squarefree_one, Nat.coprime_one_right 1⟩
      · exact ⟨⟨by omega, by omega⟩, (by decide : Nat.Prime 2).squarefree, Nat.coprime_one_right 2⟩
      · exact ⟨⟨by omega, by omega⟩, (by decide : Nat.Prime 3).squarefree, Nat.coprime_one_right 3⟩
  have h2 : (Finset.Icc 1 3).filter (fun r ↦ Squarefree r ∧ Nat.Coprime r 2) = {1, 3} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1', h3'⟩, _, hcop⟩
      have hne2 : r ≠ 2 := by
        intro hr; subst hr; norm_num [Nat.Coprime] at hcop
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, squarefree_one, by decide⟩
      · exact ⟨⟨by omega, by omega⟩, (by decide : Nat.Prime 3).squarefree, by decide⟩
  have ht1 : Nat.totient 1 = 1 := by decide
  have ht2 : Nat.totient 2 = 1 := by decide
  have ht3 : Nat.totient 3 = 2 := by decide
  constructor
  · rw [sieveHarmonicSum_def, h1]; simp [ht1, ht2, ht3]; norm_num
  · rw [sieveHarmonicSum_def, h2]; simp [ht1, ht3]; norm_num

end PaperLib.NumberTheory.LargeSieveSelbergPiltz

end
