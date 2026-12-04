module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Soundararajan Double-Sum and Modular-Root Helpers

Under standard Lean axioms, elementary and Pólya–Vinogradov helpers for Soundararajan (2000) Case
2 (`g = 2 * g₀`,
`g₀ ≥ 3` odd):
1. `card_sols_sq_add_mul_sq_le_divisors`: coprime solutions to `m ^ 2 + t' ^ 2 * d₀ = n ^ g₀`
   are bounded by `d(n)`.
2. `sqRootsModSq`: exact Jacobi-symbol expansion for `r ^ 2 ≡ a (mod t ^ 2)`, divisor bounds,
   prime-lift bounds, and arithmetic-progression counting bounds.
-/

public section

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace TauCeti.SoundararajanOrder

/-! ### Part 1: Divisor Bound on Coprime Solutions to `m ^ 2 + t' ^ 2 * d₀ = n ^ g₀` -/

/-- For odd squarefree `n ≥ 1`, `d₀ ≥ 1`, and `g₀ ≥ 1`, the number of pairs `(m, t')` in
`[1, M] × [1, T]` with `Nat.Coprime m n` and `m ^ 2 + t' ^ 2 * d₀ = n ^ g₀` is at most
`n.divisors.card`. -/
theorem card_sols_sq_add_mul_sq_le_divisors {n d₀ g₀ : ℕ} (hn_odd : Odd n)
    (hn_sf : Squarefree n) (hn1 : 1 ≤ n) (hd₀1 : 1 ≤ d₀) (hg₀1 : 1 ≤ g₀) (M T : ℕ) :
    ((Finset.Icc 1 M ×ˢ Finset.Icc 1 T).filter
      (fun p ↦ Nat.Coprime p.1 n ∧ p.1 ^ 2 + p.2 ^ 2 * d₀ = n ^ g₀)).card ≤
      n.divisors.card := by
  set S := (Finset.Icc 1 M ×ˢ Finset.Icc 1 T).filter
    (fun p ↦ Nat.Coprime p.1 n ∧ p.1 ^ 2 + p.2 ^ 2 * d₀ = n ^ g₀)
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
  · rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
  have hmem_prop : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 n ∧
      Nat.Coprime p.2 n ∧ Nat.Coprime p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 * d₀ = n ^ g₀ := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, hcop1, heq⟩
    have hcop2 : Nat.Coprime p.2 n := by
      refine Nat.coprime_of_dvd fun q hq hq2 hqn ↦ ?_
      have hqm2 : q ∣ p.1 ^ 2 := by
        have hA : q ∣ n ^ g₀ := dvd_pow hqn (by omega)
        have hB : q ∣ p.2 ^ 2 * d₀ := dvd_mul_of_dvd_left (dvd_pow hq2 two_ne_zero) d₀
        have : p.1 ^ 2 = n ^ g₀ - p.2 ^ 2 * d₀ := by omega
        rw [this]; exact Nat.dvd_sub hA hB
      exact hq.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow hqm2) hqn)
    have hcop12 : Nat.Coprime p.1 p.2 := by
      refine Nat.coprime_of_dvd fun q hq hq1 hq2 ↦ ?_
      have hqng : q ∣ n ^ g₀ := by
        rw [← heq]
        exact dvd_add (dvd_pow hq1 two_ne_zero) (dvd_mul_of_dvd_left (dvd_pow hq2 two_ne_zero) d₀)
      exact hq.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd hq1 (hq.dvd_of_dvd_pow hqng))
    exact ⟨h1, h2, hcop1, hcop2, hcop12, heq⟩
  obtain ⟨hm₀1, ht₀1, hcop_m₀n, hcop_t₀n, _, heq₀⟩ := hmem_prop p₀ hp₀
  set m₀ := p₀.1
  set t₀ := p₀.2
  let φ : ℕ × ℕ → ℕ :=
    fun p ↦ Nat.gcd n ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ)).natAbs
  have hpow_dvd : ∀ p ∈ S,
      let a := φ p
      let b := n / a
      ((a : ℤ) ^ g₀) ∣ (m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ) ∧
        ((b : ℤ) ^ g₀) ∣ (m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ) := by
    intro p hp a b
    obtain ⟨_, _, _, hcop_tn, _, heqp⟩ := hmem_prop p hp
    have ha_dvd : a ∣ n := Nat.gcd_dvd_left _ _
    have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
    have hcop_ab : Nat.Coprime a b := by
      refine Nat.coprime_of_dvd fun q hq hqa hqb ↦ ?_
      have hqq : q * q ∣ n := hab ▸ mul_dvd_mul hqa hqb
      exact hq.not_isUnit (hn_sf q hqq)
    have hprod_dvd : ((n : ℤ) ^ g₀) ∣
        ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ)) *
          ((m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ)) := by
      refine ⟨(p.2 : ℤ) ^ 2 - (t₀ : ℤ) ^ 2, ?_⟩
      have h0Z : (m₀ : ℤ) ^ 2 + (t₀ : ℤ) ^ 2 * (d₀ : ℤ) = (n : ℤ) ^ g₀ := by exact_mod_cast heq₀
      have hpZ : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 * (d₀ : ℤ) = (n : ℤ) ^ g₀ := by exact_mod_cast heqp
      linear_combination (p.2 : ℤ) ^ 2 * h0Z - (t₀ : ℤ) ^ 2 * hpZ
    have hnot_both : ∀ q : ℕ, q.Prime → q ∣ n →
        ¬ ((q : ℤ) ∣ (m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ) ∧
          (q : ℤ) ∣ (m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ)) := by
      intro q hq hqn ⟨h1, h2⟩
      have h2m₀t : (q : ℤ) ∣ 2 * (m₀ : ℤ) * (p.2 : ℤ) := by
        convert dvd_add h1 h2 using 1; ring
      have h2m₀tN : q ∣ 2 * m₀ * p.2 := by exact_mod_cast h2m₀t
      rcases hq.dvd_mul.mp h2m₀tN with h2m | hqt
      · rcases hq.dvd_mul.mp h2m with hq2 | hqm₀
        · have hqeq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
          rw [hqeq2] at hqn
          rcases hn_odd with ⟨k, hk⟩; omega
        · exact hq.not_dvd_one (hcop_m₀n.gcd_eq_one ▸ Nat.dvd_gcd hqm₀ hqn)
      · exact hq.not_dvd_one (hcop_tn.gcd_eq_one ▸ Nat.dvd_gcd hqt hqn)
    constructor
    · have hcop_a : IsCoprime ((a : ℤ) ^ g₀) ((m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ)) := by
        refine IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
        by_contra hne
        let q := (Int.gcd (a : ℤ) ((m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ))).minFac
        have hq : q.Prime := Nat.minFac_prime hne
        have hqg : q ∣ Int.gcd (a : ℤ) ((m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ)) :=
          Nat.minFac_dvd _
        have hqa : q ∣ a := by
          have := dvd_trans (Int.natCast_dvd_natCast.mpr hqg) (Int.gcd_dvd_left _ _)
          exact Int.natCast_dvd_natCast.mp this
        have hqplus : (q : ℤ) ∣ (m₀ : ℤ) * (p.2 : ℤ) + (p.1 : ℤ) * (t₀ : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hqg) (Int.gcd_dvd_right _ _)
        have hqminus : (q : ℤ) ∣ (m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ) := by
          have h1 : q ∣ ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ)).natAbs :=
            dvd_trans hqa (Nat.gcd_dvd_right _ _)
          exact Int.natCast_dvd.mpr h1
        exact hnot_both q hq (dvd_trans hqa ha_dvd) ⟨hqminus, hqplus⟩
      have ha_ng : ((a : ℤ) ^ g₀) ∣ (n : ℤ) ^ g₀ := pow_dvd_pow_of_dvd (by exact_mod_cast ha_dvd) _
      exact hcop_a.dvd_of_dvd_mul_right (dvd_trans ha_ng hprod_dvd)
    · have hb_dvd : b ∣ n := Nat.div_dvd_of_dvd ha_dvd
      have hcop_b : IsCoprime ((b : ℤ) ^ g₀) ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ)) := by
        refine IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
        by_contra hne
        let q := (Int.gcd (b : ℤ) ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ))).minFac
        have hq : q.Prime := Nat.minFac_prime hne
        have hqg : q ∣ Int.gcd (b : ℤ) ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ)) :=
          Nat.minFac_dvd _
        have hqb : q ∣ b := by
          have := dvd_trans (Int.natCast_dvd_natCast.mpr hqg) (Int.gcd_dvd_left _ _)
          exact Int.natCast_dvd_natCast.mp this
        have hqminus : q ∣ ((m₀ : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) * (t₀ : ℤ)).natAbs :=
          Int.natCast_dvd.mp (dvd_trans (Int.natCast_dvd_natCast.mpr hqg) (Int.gcd_dvd_right _ _))
        have hqa : q ∣ a := Nat.dvd_gcd (dvd_trans hqb hb_dvd) hqminus
        exact hq.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
      have hb_ng : ((b : ℤ) ^ g₀) ∣ (n : ℤ) ^ g₀ := pow_dvd_pow_of_dvd (by exact_mod_cast hb_dvd) _
      exact hcop_b.dvd_of_dvd_mul_left (dvd_trans hb_ng hprod_dvd)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p _
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩)
  · intro p₁ hp₁ p₂ hp₂ hφeq
    have hp₁' : p₁ ∈ S := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ S := Finset.mem_coe.mp hp₂
    obtain ⟨hm₁1, ht₁1, _, _, hcop₁, heq₁⟩ := hmem_prop p₁ hp₁'
    obtain ⟨hm₂1, ht₂1, _, _, hcop₂, heq₂⟩ := hmem_prop p₂ hp₂'
    set a := φ p₁
    set b := n / a
    have ha_dvd : a ∣ n := Nat.gcd_dvd_left _ _
    have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
    have hcop_ab : Nat.Coprime a b := by
      refine Nat.coprime_of_dvd fun q hq hqa hqb ↦ ?_
      exact hq.not_isUnit (hn_sf q (hab ▸ mul_dvd_mul hqa hqb))
    obtain ⟨h1a, h1b⟩ := hpow_dvd p₁ hp₁'
    obtain ⟨h2a, h2b⟩ := hpow_dvd p₂ hp₂'
    rw [← hφeq] at h2a h2b
    have hcomb_a : ((a : ℤ) ^ g₀) ∣
        (t₀ : ℤ) * ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)) := by
      have hsub := dvd_add (dvd_mul_of_dvd_left h1a (-(p₂.2 : ℤ)))
        (dvd_mul_of_dvd_left h2a (p₁.2 : ℤ))
      convert hsub using 1; ring
    have hcomb_b : ((b : ℤ) ^ g₀) ∣
        (t₀ : ℤ) * ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)) := by
      have hsub := dvd_sub (dvd_mul_of_dvd_left h1b (p₂.2 : ℤ))
        (dvd_mul_of_dvd_left h2b (p₁.2 : ℤ))
      convert hsub using 1; ring
    have hcop_ab_pow : IsCoprime ((a : ℤ) ^ g₀) ((b : ℤ) ^ g₀) := by
      have : Nat.Coprime (a ^ g₀) (b ^ g₀) := hcop_ab.pow g₀ g₀
      exact_mod_cast this.isCoprime
    have hng_mul : ((n : ℤ) ^ g₀) ∣
        (t₀ : ℤ) * ((p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ)) := by
      have hmul : ((a : ℤ) ^ g₀) * ((b : ℤ) ^ g₀) = (n : ℤ) ^ g₀ := by
        rw [← mul_pow]; exact_mod_cast congrArg (· ^ g₀) hab
      rw [← hmul]
      exact hcop_ab_pow.mul_dvd hcomb_a hcomb_b
    have hcop_ngt₀ : IsCoprime ((n : ℤ) ^ g₀) (t₀ : ℤ) := by
      have : Nat.Coprime (n ^ g₀) t₀ := hcop_t₀n.symm.pow_left g₀
      exact_mod_cast this.isCoprime
    have hng_diff : ((n : ℤ) ^ g₀) ∣ (p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ) :=
      hcop_ngt₀.dvd_of_dvd_mul_left hng_mul
    have h12_lt : p₁.1 * p₂.2 < n ^ g₀ := by
      have h1 : p₁.1 ^ 2 < n ^ g₀ := by
        have : 1 ≤ p₁.2 ^ 2 * d₀ := Nat.mul_pos (pow_pos ht₁1 2) hd₀1
        omega
      have h2 : p₂.2 ^ 2 < n ^ g₀ := by
        have : p₂.2 ^ 2 ≤ p₂.2 ^ 2 * d₀ := Nat.le_mul_of_pos_right _ hd₀1
        have : 1 ≤ p₂.1 ^ 2 := Nat.one_le_pow 2 _ hm₂1
        omega
      have hsq : (p₁.1 * p₂.2) ^ 2 < (n ^ g₀) ^ 2 := by
        rw [mul_pow, sq (n ^ g₀)]
        exact Nat.mul_lt_mul'' h1 h2
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge 2) hsq
    have h21_lt : p₂.1 * p₁.2 < n ^ g₀ := by
      have h1 : p₂.1 ^ 2 < n ^ g₀ := by
        have : 1 ≤ p₂.2 ^ 2 * d₀ := Nat.mul_pos (pow_pos ht₂1 2) hd₀1
        omega
      have h2 : p₁.2 ^ 2 < n ^ g₀ := by
        have : p₁.2 ^ 2 ≤ p₁.2 ^ 2 * d₀ := Nat.le_mul_of_pos_right _ hd₀1
        have : 1 ≤ p₁.1 ^ 2 := Nat.one_le_pow 2 _ hm₁1
        omega
      have hsq : (p₂.1 * p₁.2) ^ 2 < (n ^ g₀) ^ 2 := by
        rw [mul_pow, sq (n ^ g₀)]
        exact Nat.mul_lt_mul'' h1 h2
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Nat.pow_le_pow_left hge 2) hsq
    have hdiff0 : (p₁.1 : ℤ) * (p₂.2 : ℤ) - (p₂.1 : ℤ) * (p₁.2 : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hng_diff
      have h12Z : (p₁.1 : ℤ) * (p₂.2 : ℤ) < (n : ℤ) ^ g₀ := by exact_mod_cast h12_lt
      have h21Z : (p₂.1 : ℤ) * (p₁.2 : ℤ) < (n : ℤ) ^ g₀ := by exact_mod_cast h21_lt
      have h12_nn : (0 : ℤ) ≤ (p₁.1 : ℤ) * (p₂.2 : ℤ) := by positivity
      have h21_nn : (0 : ℤ) ≤ (p₂.1 : ℤ) * (p₁.2 : ℤ) := by positivity
      have hpos_ng : (0 : ℤ) < (n : ℤ) ^ g₀ := pow_pos (by omega) g₀
      have hk0 : k = 0 := by
        have hlo : -((n : ℤ) ^ g₀) < (n : ℤ) ^ g₀ * k := by linarith
        have hhi : (n : ℤ) ^ g₀ * k < (n : ℤ) ^ g₀ := by linarith
        have h1 : -1 < k := by
          by_contra hle; push Not at hle
          have : (n : ℤ) ^ g₀ * k ≤ (n : ℤ) ^ g₀ * (-1) :=
            mul_le_mul_of_nonneg_left hle hpos_ng.le
          linarith
        have h2 : k < 1 := by
          by_contra hge; push Not at hge
          have : (n : ℤ) ^ g₀ * 1 ≤ (n : ℤ) ^ g₀ * k :=
            mul_le_mul_of_nonneg_left hge hpos_ng.le
          linarith
        omega
      rw [hk0, mul_zero] at hk
      exact hk
    have hmul_eq : p₁.1 * p₂.2 = p₂.1 * p₁.2 := by
      have : (p₁.1 : ℤ) * (p₂.2 : ℤ) = (p₂.1 : ℤ) * (p₁.2 : ℤ) := by linarith
      exact_mod_cast this
    have hm_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm
      (hcop₁.dvd_of_dvd_mul_right ⟨p₂.2, hmul_eq.symm⟩)
      (hcop₂.dvd_of_dvd_mul_right ⟨p₁.2, hmul_eq⟩)
    have ht_eq : p₁.2 = p₂.2 := by
      rw [hm_eq] at hmul_eq
      exact (Nat.mul_left_cancel hm₂1 hmul_eq).symm
    exact Prod.ext hm_eq ht_eq

/-! ### Part 2: Modular Square Roots `sqRootsModSq` and Jacobi-Symbol Expansion -/

/-- Residues `r ∈ [0, t ^ 2)` satisfying `r ^ 2 ≡ a (mod t ^ 2)`. -/
def sqRootsModSq (a t : ℕ) : Finset ℕ :=
  (Finset.range (t ^ 2)).filter (fun r ↦ r ^ 2 % t ^ 2 = a % t ^ 2)

/-- For an odd prime `p`, `k ≥ 1`, and `p ∤ a`, `r ^ 2 ≡ a (mod p ^ k)` has at most `2` solutions
in `[0, p ^ k)`. -/
theorem card_sq_modEq_prime_pow_le_two {p k a : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hk : 1 ≤ k) (hpa : ¬ (p ∣ a)) :
    ((Finset.range (p ^ k)).filter (fun r ↦ r ^ 2 % p ^ k = a % p ^ k)).card ≤ 2 := by
  set S := (Finset.range (p ^ k)).filter (fun r ↦ r ^ 2 % p ^ k = a % p ^ k)
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨r₀, hr₀⟩
  · rw [hEmpty, Finset.card_empty]; omega
  have hr₀_mem := Finset.mem_filter.mp hr₀
  have hr₀_lt : r₀ < p ^ k := Finset.mem_range.mp hr₀_mem.1
  have hpr₀ : ¬ (p ∣ r₀) := by
    intro hdiv
    have h1 : p ∣ r₀ ^ 2 := dvd_pow hdiv two_ne_zero
    have hmod : r₀ ^ 2 ≡ a [MOD p] :=
      Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) hr₀_mem.2
    exact hpa ((Nat.ModEq.dvd_iff hmod dvd_rfl).mp h1)
  have hsub : S ⊆ {r₀, (p ^ k - r₀) % p ^ k} := by
    intro r hr
    have hr_mem := Finset.mem_filter.mp hr
    have hr_lt : r < p ^ k := Finset.mem_range.mp hr_mem.1
    have hmod : (r : ℤ) ^ 2 ≡ (r₀ : ℤ) ^ 2 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      have : r ^ 2 ≡ r₀ ^ 2 [MOD p ^ k] := hr_mem.2.trans hr₀_mem.2.symm
      exact_mod_cast this
    rw [Int.modEq_iff_dvd, Nat.cast_pow] at hmod
    have hfac : ((p : ℤ) ^ k) ∣ ((r₀ : ℤ) - (r : ℤ)) * ((r₀ : ℤ) + (r : ℤ)) := by
      convert hmod using 1; ring
    have hnot_both : ¬ ((p : ℤ) ∣ (r₀ : ℤ) - (r : ℤ)) ∨ ¬ ((p : ℤ) ∣ (r₀ : ℤ) + (r : ℤ)) := by
      by_contra h
      push Not at h
      have h2r₀ : (p : ℤ) ∣ 2 * (r₀ : ℤ) := by convert dvd_add h.1 h.2 using 1; ring
      have h2r₀N : p ∣ 2 * r₀ := by exact_mod_cast h2r₀
      rcases hp.dvd_mul.mp h2r₀N with hp2 | hpr
      · exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
      · exact hpr₀ hpr
    have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcases : ((p : ℤ) ^ k) ∣ (r₀ : ℤ) - (r : ℤ) ∨ ((p : ℤ) ^ k) ∣ (r₀ : ℤ) + (r : ℤ) := by
      rcases hnot_both with h1 | h2
      · right
        exact ((hp_primeZ.coprime_iff_not_dvd.mpr h1).pow_left).dvd_of_dvd_mul_left hfac
      · left
        exact ((hp_primeZ.coprime_iff_not_dvd.mpr h2).pow_left).dvd_of_dvd_mul_right hfac
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨j, hj⟩ | ⟨j, hj⟩
    · left
      have hj0 : j = 0 := by
        have hlo : -((p : ℤ) ^ k) < (p : ℤ) ^ k * j := by
          have : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := Nat.cast_pow p k
          omega
        have hhi : (p : ℤ) ^ k * j < (p : ℤ) ^ k := by
          have : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := Nat.cast_pow p k
          omega
        have hpos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
        have h1 : -1 < j := by nlinarith
        have h2 : j < 1 := by nlinarith
        omega
      rw [hj0, mul_zero] at hj; omega
    · right
      have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 ↦ hpr₀ (h0 ▸ dvd_zero p)
      have hj1 : j = 1 := by
        have hpos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
        have hlo : 0 < (p : ℤ) ^ k * j := by omega
        have hhi : (p : ℤ) ^ k * j < 2 * (p : ℤ) ^ k := by
          have : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := Nat.cast_pow p k
          omega
        have h1 : 0 < j := by nlinarith
        have h2 : j < 2 := by nlinarith
        omega
      rw [hj1, mul_one] at hj
      have hN : p ^ k = r₀ + r := by exact_mod_cast hj.symm
      have heq : r = p ^ k - r₀ := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Exact root count modulo `p ^ 2` for odd prime `p ∤ a`:
`#(sqRootsModSq a p) = 1 + jacobiSym a p`. -/
theorem card_sqRootsModSq_prime {p a : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hpa : ¬ (p ∣ a)) :
    ((sqRootsModSq a p).card : ℝ) = 1 + (jacobiSym (a : ℤ) p : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hja_ne0 : jacobiSym (a : ℤ) p ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    intro h0
    have hz : ((a : ℤ) : ZMod p) = 0 := (legendreSym.eq_zero_iff p (a : ℤ)).mp h0
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hz
    exact hpa hz
  rcases jacobiSym.trichotomy (a : ℤ) p with h0 | h1 | hm1
  · exact absurd h0 hja_ne0
  · rw [h1]; push_cast
    have hleg : legendreSym p (a : ℤ) = 1 := by
      rwa [← jacobiSym.legendreSym.to_jacobiSym] at h1
    have ha_ne0 : ((a : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hpa
    have hsq : IsSquare ((a : ℤ) : ZMod p) := by
      simpa using (legendreSym.eq_one_iff' p (by simpa using ha_ne0)).mp hleg
    obtain ⟨x, hx⟩ := hsq
    let r₀ : ℕ := x.val
    have hr₀_lt : r₀ < p := x.val_lt
    have hr₀_mod : r₀ ^ 2 ≡ a [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hx' : (r₀ : ZMod p) = x := ZMod.natCast_zmod_val x
      rw [hx', sq, ← hx, Int.cast_natCast]
    have hpr₀ : ¬ (p ∣ r₀) := by
      intro hdiv
      exact hpa ((Nat.ModEq.dvd_iff hr₀_mod dvd_rfl).mp (dvd_pow hdiv two_ne_zero))
    have hcop_2r₀ : Nat.Coprime (2 * r₀) p := by
      have hp2 : ¬ (p ∣ 2) := fun h ↦ hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      exact ((hp.coprime_iff_not_dvd.mpr hp2).mul_right (hp.coprime_iff_not_dvd.mpr hpr₀)).symm
    -- Hensel lift `r₀` to `r₁ ∈ [0, p ^ 2)` with `r₁ ^ 2 ≡ a (mod p ^ 2)`
    have hdvd_p : (p : ℤ) ∣ (a : ℤ) - (r₀ : ℤ) ^ 2 := by
      have : (r₀ : ℤ) ^ 2 ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hr₀_mod
      exact Int.modEq_iff_dvd.mp this
    obtain ⟨q, hq⟩ := hdvd_p
    let u : ℤ := Nat.gcdA (2 * r₀) p * q
    have hu_mod : (2 * (r₀ : ℤ)) * u ≡ q [ZMOD (p : ℤ)] := by
      have hbez := Nat.gcd_eq_gcd_ab (2 * r₀) p
      rw [hcop_2r₀.gcd_eq_one, Nat.cast_one] at hbez
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB (2 * r₀) p * q, ?_⟩
      dsimp only [u]; push_cast at hbez ⊢
      linear_combination q * hbez
    let r₁Z : ℤ := ((r₀ : ℤ) + (p : ℤ) * u) % ((p ^ 2 : ℕ) : ℤ)
    have hp2_posZ : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos 2
    have hr₁Z_nn : 0 ≤ r₁Z := Int.emod_nonneg _ hp2_posZ.ne'
    have hr₁Z_lt : r₁Z < ((p ^ 2 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hp2_posZ
    let r₁ : ℕ := r₁Z.toNat
    have hr₁_cast : (r₁ : ℤ) = r₁Z := Int.toNat_of_nonneg hr₁Z_nn
    have hr₁_lt : r₁ < p ^ 2 := by exact_mod_cast hr₁_cast ▸ hr₁Z_lt
    have hr₁_sq : r₁ ^ 2 % p ^ 2 = a % p ^ 2 := by
      change r₁ ^ 2 ≡ a [MOD p ^ 2]
      rw [← Int.natCast_modEq_iff]
      have h1 : (r₁ : ℤ) ≡ (r₀ : ℤ) + (p : ℤ) * u [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        rw [hr₁_cast]; exact Int.mod_modEq _ _
      have h2 : ((r₀ : ℤ) + (p : ℤ) * u) ^ 2 ≡ (a : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd] at hu_mod ⊢
        obtain ⟨k, hk⟩ := hu_mod
        refine ⟨k - u ^ 2, ?_⟩
        push_cast
        linear_combination hq + (p : ℤ) * hk
      exact (h1.pow 2).trans h2
    have hpr₁ : ¬ (p ∣ r₁) := by
      intro hdiv
      have hmod : r₁ ^ 2 ≡ a [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p two_ne_zero) hr₁_sq
      exact hpa ((Nat.ModEq.dvd_iff hmod dvd_rfl).mp (dvd_pow hdiv two_ne_zero))
    have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h0 ↦ hpr₁ (h0 ▸ dvd_zero p)
    let r₂ : ℕ := p ^ 2 - r₁
    have hr₂_lt : r₂ < p ^ 2 := by omega
    have hr₂_sq : r₂ ^ 2 % p ^ 2 = a % p ^ 2 := by
      change r₂ ^ 2 ≡ a [MOD p ^ 2]
      rw [← Int.natCast_modEq_iff]
      have h1 : (r₂ : ℤ) ≡ -(r₁ : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩
        have : (r₂ : ℤ) = ((p ^ 2 : ℕ) : ℤ) - (r₁ : ℤ) := by omega
        linarith
      have h2 : (r₁ : ℤ) ^ 2 ≡ (a : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by exact_mod_cast hr₁_sq
      have h3 : (-(r₁ : ℤ)) ^ 2 = (r₁ : ℤ) ^ 2 := by ring
      exact (h1.pow 2).trans (h3 ▸ h2)
    have hr₁_ne_r₂ : r₁ ≠ r₂ := by
      intro heq
      have h2r₁ : 2 * r₁ = p ^ 2 := by omega
      have h2p2 : 2 ∣ p ^ 2 := ⟨r₁, h2r₁.symm⟩
      exact hp_odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h2p2)).symm
    have hge2 : 2 ≤ (sqRootsModSq a p).card := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ sqRootsModSq a p := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₁_lt, hr₁_sq⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₂_lt, hr₂_sq⟩
      calc 2 = ({r₁, r₂} : Finset ℕ).card := (Finset.card_pair hr₁_ne_r₂).symm
        _ ≤ (sqRootsModSq a p).card := Finset.card_le_card hsub
    have hle2 : (sqRootsModSq a p).card ≤ 2 :=
      card_sq_modEq_prime_pow_le_two hp hp_odd (by norm_num) hpa
    have hcard : (sqRootsModSq a p).card = 2 := by omega
    rw [hcard]; norm_num
  · rw [hm1]; push_cast
    have hleg : legendreSym p (a : ℤ) = -1 := by
      rwa [← jacobiSym.legendreSym.to_jacobiSym] at hm1
    have hnsq : ¬ IsSquare ((a : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
    have hempty : sqRootsModSq a p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      have hr_mem := Finset.mem_filter.mp hr
      have hmod : r ^ 2 ≡ a [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p two_ne_zero) hr_mem.2
      refine hnsq ⟨(r : ZMod p), ?_⟩
      rw [Int.cast_natCast, ← sq, ← Nat.cast_pow]
      exact ((ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod).symm
    rw [hempty, Finset.card_empty]; norm_num

/-- Multiplicativity of `#(sqRootsModSq a t)` for coprime `t₁, t₂ ≥ 1`. -/
theorem card_sqRootsModSq_mul {a t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hcop : Nat.Coprime t₁ t₂) :
    (sqRootsModSq a (t₁ * t₂)).card = (sqRootsModSq a t₁).card * (sqRootsModSq a t₂).card := by
  rw [← Finset.card_product]
  have hcop2 : Nat.Coprime (t₁ ^ 2) (t₂ ^ 2) := hcop.pow 2 2
  have ht12_eq : (t₁ * t₂) ^ 2 = t₁ ^ 2 * t₂ ^ 2 := mul_pow t₁ t₂ 2
  refine Finset.card_bij (fun r _ ↦ (r % t₁ ^ 2, r % t₂ ^ 2)) ?_ ?_ ?_
  · intro r hr
    simp only [sqRootsModSq, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
    have hmod1 : r ^ 2 ≡ a [MOD t₁ ^ 2] :=
      Nat.ModEq.of_dvd (ht12_eq ▸ dvd_mul_right (t₁ ^ 2) (t₂ ^ 2)) hr.2
    have hmod2 : r ^ 2 ≡ a [MOD t₂ ^ 2] :=
      Nat.ModEq.of_dvd (ht12_eq ▸ dvd_mul_left (t₂ ^ 2) (t₁ ^ 2)) hr.2
    refine ⟨⟨Nat.mod_lt _ (pow_pos ht₁ 2), ?_⟩, ⟨Nat.mod_lt _ (pow_pos ht₂ 2), ?_⟩⟩
    · rw [← Nat.pow_mod]; exact hmod1
    · rw [← Nat.pow_mod]; exact hmod2
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hm1 : r₁ ≡ r₂ [MOD t₁ ^ 2] := congrArg Prod.fst heq
    have hm2 : r₁ ≡ r₂ [MOD t₂ ^ 2] := congrArg Prod.snd heq
    have hmul : r₁ ≡ r₂ [MOD (t₁ * t₂) ^ 2] :=
      ht12_eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨hm1, hm2⟩
    exact (Nat.mod_eq_of_lt h1).symm.trans (Eq.trans hmul (Nat.mod_eq_of_lt h2))
  · intro p hp
    simp only [sqRootsModSq, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    let cr := Nat.chineseRemainder hcop2 p.1 p.2
    have hlt : cr.val < (t₁ * t₂) ^ 2 := by
      rw [ht12_eq]
      exact Nat.chineseRemainder_lt_mul hcop2 p.1 p.2
        (pow_ne_zero 2 (by omega)) (pow_ne_zero 2 (by omega))
    have hmod1 : cr.val % t₁ ^ 2 = p.1 := Eq.trans cr.property.1 (Nat.mod_eq_of_lt hp.1.1)
    have hmod2 : cr.val % t₂ ^ 2 = p.2 := Eq.trans cr.property.2 (Nat.mod_eq_of_lt hp.2.1)
    refine ⟨cr.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩, Prod.ext hmod1 hmod2⟩
    change cr.val ^ 2 ≡ a [MOD (t₁ * t₂) ^ 2]
    rw [ht12_eq, ← Nat.modEq_and_modEq_iff_modEq_mul hcop2]
    exact ⟨(cr.property.1.pow 2).trans hp.1.2, (cr.property.2.pow 2).trans hp.2.2⟩

/-- Exact Jacobi-symbol expansion for odd squarefree `t` coprime to `a`:
`#(sqRootsModSq a t) = ∑ d ∈ t.divisors, jacobiSym a d`. -/
theorem card_sqRootsModSq_eq_sum_jacobi {a t : ℕ} (ht_odd : Odd t) (ht_sf : Squarefree t)
    (hcop : Nat.Coprime a t) :
    ((sqRootsModSq a t).card : ℝ) = ∑ d ∈ t.divisors, (jacobiSym (a : ℤ) d : ℝ) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht_sf.ne_zero
    rcases eq_or_lt_of_le ht1 with rfl | ht2
    · simp [sqRootsModSq, Nat.mod_one]
    let p := t.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpt : p ∣ t := Nat.minFac_dvd t
    let t' := t / p
    have ht_eq : t = p * t' := (Nat.mul_div_cancel' hpt).symm
    have hp_not_t' : ¬ (p ∣ t') := by
      intro hdiv
      have hpp : p * p ∣ t := by rw [ht_eq]; exact mul_dvd_mul_left p hdiv
      exact hp.not_isUnit (ht_sf p hpp)
    have hcop_pt' : Nat.Coprime p t' := hp.coprime_iff_not_dvd.mpr hp_not_t'
    have ht'_pos : 1 ≤ t' := Nat.div_pos (Nat.le_of_dvd ht1 hpt) hp.pos
    have ht'_lt : t' < t := Nat.div_lt_self ht1 hp.one_lt
    have ht'_odd : Odd t' := by
      rcases Nat.even_or_odd t' with hev | hodd
      · exfalso
        have : Even t := by rw [ht_eq]; exact hev.mul_left p
        exact (Nat.not_even_iff_odd.mpr ht_odd) this
      · exact hodd
    have hp_odd : p ≠ 2 := by
      intro hp2; rw [hp2] at hpt; rcases ht_odd with ⟨k, hk⟩; obtain ⟨m, hm⟩ := hpt; omega
    have ht'_sf : Squarefree t' := ht_sf.squarefree_of_dvd (ht_eq ▸ dvd_mul_left t' p)
    have hcop_at' : Nat.Coprime a t' := (ht_eq ▸ hcop).coprime_mul_left_right
    have hpa : ¬ (p ∣ a) := by
      intro hdiv
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv hpt)
    have hmul : ((sqRootsModSq a t).card : ℝ) =
        ((sqRootsModSq a p).card : ℝ) * ((sqRootsModSq a t').card : ℝ) := by
      rw [ht_eq]; exact_mod_cast card_sqRootsModSq_mul hp.one_le ht'_pos hcop_pt'
    rw [hmul, card_sqRootsModSq_prime hp hp_odd hpa, ih t' ht'_lt ht'_odd ht'_sf hcop_at']
    -- Expand `(1 + jacobiSym a p) * ∑ d ∣ t', jacobiSym a d = ∑ d ∣ (p * t'), jacobiSym a d`
    have hdiv_eq : t.divisors = t'.divisors ∪ t'.divisors.image (fun d ↦ p * d) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd, -⟩
        rw [ht_eq] at hd
        by_cases hpd : p ∣ d
        · right
          obtain ⟨e, rfl⟩ := hpd
          refine ⟨e, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, by omega⟩, rfl⟩
        · left
          exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, by omega⟩
      · rintro (⟨hd, -⟩ | ⟨e, ⟨he, -⟩, rfl⟩)
        · exact ⟨ht_eq ▸ dvd_mul_of_dvd_right hd p, by omega⟩
        · exact ⟨ht_eq ▸ mul_dvd_mul_left p he, by omega⟩
    have hdisj : Disjoint t'.divisors (t'.divisors.image (fun d ↦ p * d)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.mp hd2 with ⟨e, _, rfl⟩
      exact hp_not_t' (dvd_trans (dvd_mul_right p e) (Nat.dvd_of_mem_divisors hd1))
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h),
      add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_ne0 : d ≠ 0 := by
      have := Nat.mem_divisors.mp hd
      exact fun h0 ↦ this.2 (zero_dvd_iff.mp (h0 ▸ this.1))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero d := ⟨hd_ne0⟩
    rw [jacobiSym.mul_right]
    push_cast; rfl

/-- For ANY odd `t ≥ 1` (not necessarily squarefree) coprime to `a`,
`#(sqRootsModSq a t) ≤ t.divisors.card`. -/
theorem card_sqRootsModSq_le_divisors {a t : ℕ} (ht_odd : Odd t) (hcop : Nat.Coprime a t) :
    (sqRootsModSq a t).card ≤ t.divisors.card := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have ht1 : 1 ≤ t := by rcases ht_odd with ⟨k, rfl⟩; omega
    rcases eq_or_lt_of_le ht1 with rfl | ht2
    · simp [sqRootsModSq, Nat.mod_one]
    let p := t.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpt : p ∣ t := Nat.minFac_dvd t
    obtain ⟨e, m, hpm, hte⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : t ≠ 0) p hp.ne_one
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, one_mul] at hte
      exact hpm (hte ▸ hpt)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hte; omega
    have hcop_pem : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
    have hp_odd : p ≠ 2 := by
      intro hp2; rw [hp2] at hpt; rcases ht_odd with ⟨k, hk⟩; obtain ⟨q, hq⟩ := hpt; omega
    have hm_odd : Odd m := by
      rcases Nat.even_or_odd m with hev | hodd
      · exfalso; exact (Nat.not_even_iff_odd.mpr ht_odd) (hte ▸ hev.mul_left _)
      · exact hodd
    have hpa : ¬ (p ∣ a) := fun hdiv ↦
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv hpt)
    have hcop_am : Nat.Coprime a m := (hte ▸ hcop).coprime_mul_left_right
    have hm_lt : m < t := by
      have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      rw [hte]; nlinarith
    have hpe_card : (sqRootsModSq a (p ^ e)).card ≤ (p ^ e).divisors.card := by
      have h1 : (sqRootsModSq a (p ^ e)).card ≤ 2 := by
        simpa [sqRootsModSq, ← pow_mul] using
          card_sq_modEq_prime_pow_le_two hp hp_odd (by omega : 1 ≤ e * 2) hpa
      have h2 : (p ^ e).divisors.card = e + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      omega
    have hdiv_mul : (p ^ e * m).divisors.card = (p ^ e).divisors.card * m.divisors.card := by
      rw [← Finset.card_product]
      symm
      refine Finset.card_bij (fun (x : ℕ × ℕ) _ ↦ x.1 * x.2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢
        exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_product, Nat.mem_divisors] at hx hy
        have hcop_x1y2 : Nat.Coprime x.1 y.2 :=
          (hcop_pem.coprime_dvd_left hx.1.1).coprime_dvd_right hy.2.1
        have hcop_y1x2 : Nat.Coprime y.1 x.2 :=
          (hcop_pem.coprime_dvd_left hy.1.1).coprime_dvd_right hx.2.1
        have h1 : x.1 = y.1 := Nat.dvd_antisymm
          (hcop_x1y2.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩)
          (hcop_y1x2.dvd_of_dvd_mul_right ⟨y.2, hxy⟩)
        have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦ hx.1.2 (zero_dvd_iff.mp (h0 ▸ hx.1.1))
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hx1_pos (h1 ▸ hxy))
      · intro d hd
        simp only [Nat.mem_divisors] at hd
        refine ⟨(Nat.gcd d (p ^ e), Nat.gcd d m), ?_, ?_⟩
        · simp only [Finset.mem_product, Nat.mem_divisors]
          exact ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero e hp.ne_zero⟩,
            ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
        · rw [← Nat.Coprime.gcd_mul _ hcop_pem, Nat.gcd_eq_left hd.1]
    rw [hte, card_sqRootsModSq_mul (pow_pos hp.pos e) hm1 hcop_pem, hdiv_mul]
    exact Nat.mul_le_mul hpe_card (ih m hm_lt hm_odd hcop_am)

/-- Uniform prime-lift bound for squarefree `t` and odd prime `p ∤ a`
(holding whether `p ∣ t` or `p ∤ t`): `#(sqRootsModSq a (p * t)) ≤ 2 * #(sqRootsModSq a t)`. -/
theorem card_sqRootsModSq_mul_prime_le {a t p : ℕ} (ht_sf : Squarefree t)
    (hp : p.Prime) (hp_odd : p ≠ 2) (hpa : ¬ (p ∣ a)) :
    (sqRootsModSq a (p * t)).card ≤ 2 * (sqRootsModSq a t).card := by
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht_sf.ne_zero
  by_cases hpt : p ∣ t
  · let t' := t / p
    have ht_eq : t = p * t' := (Nat.mul_div_cancel' hpt).symm
    have hp_not_t' : ¬ (p ∣ t') := fun hdiv ↦
      hp.not_isUnit (ht_sf p (ht_eq ▸ mul_dvd_mul_left p hdiv))
    have hcop_pt' : Nat.Coprime p t' := hp.coprime_iff_not_dvd.mpr hp_not_t'
    have ht'1 : 1 ≤ t' := Nat.div_pos (Nat.le_of_dvd ht1 hpt) hp.pos
    have hpt_eq : p * t = p ^ 2 * t' := by rw [ht_eq]; ring
    rw [hpt_eq, card_sqRootsModSq_mul (pow_pos hp.pos 2) ht'1 (hcop_pt'.pow_left 2),
      ht_eq, card_sqRootsModSq_mul hp.one_le ht'1 hcop_pt']
    rcases (sqRootsModSq a p).eq_empty_or_nonempty with hEmp | hNE
    · have hEmp2 : sqRootsModSq a (p ^ 2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        have hr_mem := Finset.mem_filter.mp hr
        have hmod : (r % p ^ 2) ^ 2 % p ^ 2 = a % p ^ 2 := by
          rw [← Nat.pow_mod]
          exact Nat.ModEq.of_dvd (by rw [← pow_mul]; exact pow_dvd_pow p (by norm_num)) hr_mem.2
        have hmem : r % p ^ 2 ∈ sqRootsModSq a p :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos 2)), hmod⟩
        rw [hEmp] at hmem; exact Finset.notMem_empty _ hmem
      rw [hEmp, hEmp2, Finset.card_empty]; simp
    · have hge1 : 1 ≤ (sqRootsModSq a p).card := Finset.card_pos.mpr hNE
      have hle2 : (sqRootsModSq a (p ^ 2)).card ≤ 2 := by
        simpa [sqRootsModSq, ← pow_mul] using
          card_sq_modEq_prime_pow_le_two hp hp_odd (by norm_num : 1 ≤ 2 * 2) hpa
      have : (sqRootsModSq a (p ^ 2)).card ≤ 2 * (sqRootsModSq a p).card := by omega
      calc (sqRootsModSq a (p ^ 2)).card * (sqRootsModSq a t').card
          ≤ 2 * (sqRootsModSq a p).card * (sqRootsModSq a t').card :=
            Nat.mul_le_mul_right _ this
        _ = 2 * ((sqRootsModSq a p).card * (sqRootsModSq a t').card) := by ring
  · have hcop_pt : Nat.Coprime p t := hp.coprime_iff_not_dvd.mpr hpt
    rw [card_sqRootsModSq_mul hp.one_le ht1 hcop_pt]
    have hle2 : (sqRootsModSq a p).card ≤ 2 :=
      card_sq_modEq_prime_pow_le_two hp hp_odd (by norm_num) hpa
    exact Nat.mul_le_mul_right _ hle2

/-- Exact bounds on `#{m ∈ [1, M] | m % Q = r₀}` for `Q ≥ 1` and `r₀ < Q`:
`M / Q ≤ card ≤ M / Q + 1`. -/
theorem card_Icc_modEq_bounds {Q r₀ : ℕ} (hQ : 1 ≤ Q) (hr₀ : r₀ < Q) (M : ℕ) :
    M / Q ≤ ((Finset.Icc 1 M).filter (fun m ↦ m % Q = r₀)).card ∧
      ((Finset.Icc 1 M).filter (fun m ↦ m % Q = r₀)).card ≤ M / Q + 1 := by
  constructor
  · rcases eq_or_ne r₀ 0 with rfl | hr₀_pos
    · calc M / Q = (Finset.Icc 1 (M / Q)).card := by simp
        _ ≤ ((Finset.Icc 1 M).filter (fun m ↦ m % Q = 0)).card := by
          refine Finset.card_le_card_of_injOn (fun k ↦ k * Q) ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hk ⊢
            exact ⟨⟨Nat.mul_pos hk.1 hQ,
              (Nat.mul_le_mul_right Q hk.2).trans (Nat.div_mul_le_self M Q)⟩,
              Nat.mul_mod_left k Q⟩
          · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_right hQ heq
    · calc M / Q = (Finset.range (M / Q)).card := (Finset.card_range _).symm
        _ ≤ ((Finset.Icc 1 M).filter (fun m ↦ m % Q = r₀)).card := by
          refine Finset.card_le_card_of_injOn (fun k ↦ r₀ + k * Q) ?_ ?_
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            have hle : (k + 1) * Q ≤ M :=
              (Nat.mul_le_mul_right Q hk).trans (Nat.div_mul_le_self M Q)
            refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₀]
          · intro k₁ _ k₂ _ heq
            dsimp only at heq
            have : k₁ * Q = k₂ * Q := by omega
            exact Nat.eq_of_mul_eq_mul_right hQ this
  · calc ((Finset.Icc 1 M).filter (fun m ↦ m % Q = r₀)).card
        ≤ (Finset.range (M / Q + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m ↦ m / Q) ?_ ?_
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)))
          · intro m₁ hm₁ m₂ hm₂ hq
            dsimp only at hq
            simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
            have h1 := Nat.div_add_mod m₁ Q
            have h2 := Nat.div_add_mod m₂ Q
            rw [hq, hm₁.2, ← hm₂.2] at h1; omega
      _ = M / Q + 1 := Finset.card_range _

/-- Exact lower and upper bounds on `#{m ∈ [1, M] | q ∣ m ∧ m ^ 2 ≡ a (mod t ^ 2)}` for
`Nat.Coprime q t`. -/
theorem card_Icc_mul_sqRoots_bounds {a q t : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hcop : Nat.Coprime q t) (M : ℕ) :
    (sqRootsModSq a t).card * (M / (q * t ^ 2)) ≤
        ((Finset.Icc 1 M).filter (fun m ↦ q ∣ m ∧ m ^ 2 % t ^ 2 = a % t ^ 2)).card ∧
      ((Finset.Icc 1 M).filter (fun m ↦ q ∣ m ∧ m ^ 2 % t ^ 2 = a % t ^ 2)).card ≤
        (sqRootsModSq a t).card * (M / (q * t ^ 2) + 1) := by
  have hcop2 : Nat.Coprime q (t ^ 2) := hcop.pow_right 2
  set Q := q * t ^ 2
  have hQ : 1 ≤ Q := Nat.mul_pos hq (pow_pos ht 2)
  let lift : ℕ → ℕ := fun r ↦ (Nat.chineseRemainder hcop2 0 r).val
  have hlift_lt : ∀ r, lift r < Q := fun r ↦
    Nat.chineseRemainder_lt_mul hcop2 0 r (by omega) (pow_ne_zero 2 (by omega))
  have hlift_q : ∀ r, q ∣ lift r := fun r ↦ by
    have h := (Nat.chineseRemainder hcop2 0 r).property.1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h)
  have hlift_t : ∀ r, r < t ^ 2 → lift r % t ^ 2 = r := fun r hr ↦
    Eq.trans (Nat.chineseRemainder hcop2 0 r).property.2 (Nat.mod_eq_of_lt hr)
  have hlift_inj : Set.InjOn lift (sqRootsModSq a t : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
    rw [← hlift_t r₁ h1, ← hlift_t r₂ h2, heq]
  have heq_bi : (Finset.Icc 1 M).filter (fun m ↦ q ∣ m ∧ m ^ 2 % t ^ 2 = a % t ^ 2) =
      (sqRootsModSq a t).biUnion (fun r ↦ (Finset.Icc 1 M).filter (fun m ↦ m % Q = lift r)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, sqRootsModSq, Finset.mem_range]
    constructor
    · rintro ⟨hm, hqm, hsq⟩
      refine ⟨m % t ^ 2, ⟨Nat.mod_lt _ (pow_pos ht 2), by rw [← Nat.pow_mod]; exact hsq⟩, hm, ?_⟩
      have hm1 : m ≡ lift (m % t ^ 2) [MOD q] := by
        change m % q = lift (m % t ^ 2) % q
        rw [Nat.mod_eq_zero_of_dvd hqm, Nat.mod_eq_zero_of_dvd (hlift_q _)]
      have hm2 : m ≡ lift (m % t ^ 2) [MOD t ^ 2] := by
        change m % t ^ 2 = lift (m % t ^ 2) % t ^ 2
        rw [hlift_t _ (Nat.mod_lt _ (pow_pos ht 2))]
      have hmul : m ≡ lift (m % t ^ 2) [MOD Q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨hm1, hm2⟩
      exact Eq.trans hmul (Nat.mod_eq_of_lt (hlift_lt _))
    · rintro ⟨r, ⟨hrlt, hrsq⟩, hm, hmod⟩
      have hmeq : m ≡ lift r [MOD Q] := hmod.trans (Nat.mod_eq_of_lt (hlift_lt r)).symm
      have hm1 : m ≡ lift r [MOD q] := Nat.ModEq.of_dvd (dvd_mul_right q _) hmeq
      have hm2 : m ≡ lift r [MOD t ^ 2] := Nat.ModEq.of_dvd (dvd_mul_left (t ^ 2) q) hmeq
      refine ⟨hm, (Nat.ModEq.dvd_iff hm1 dvd_rfl).mpr (hlift_q r), ?_⟩
      have hm_mod : m % t ^ 2 = r := Eq.trans hm2 (hlift_t r hrlt)
      rw [Nat.pow_mod, hm_mod]; exact hrsq
  have hdisj : Set.PairwiseDisjoint (sqRootsModSq a t : Set ℕ)
      (fun r ↦ (Finset.Icc 1 M).filter (fun m ↦ m % Q = lift r)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    have e1 := (Finset.mem_filter.mp hm₁).2
    have e2 := (Finset.mem_filter.mp hm₂).2
    exact hne (hlift_inj hr₁ hr₂ (e1.symm.trans e2))
  rw [heq_bi, Finset.card_biUnion hdisj]
  constructor
  · calc (sqRootsModSq a t).card * (M / Q)
        = ∑ _r ∈ sqRootsModSq a t, (M / Q) := by simp
      _ ≤ ∑ r ∈ sqRootsModSq a t, ((Finset.Icc 1 M).filter (fun m ↦ m % Q = lift r)).card :=
          Finset.sum_le_sum fun r _ ↦ (card_Icc_modEq_bounds hQ (hlift_lt r) M).1
  · calc ∑ r ∈ sqRootsModSq a t, ((Finset.Icc 1 M).filter (fun m ↦ m % Q = lift r)).card
        ≤ ∑ _r ∈ sqRootsModSq a t, (M / Q + 1) :=
          Finset.sum_le_sum fun r _ ↦ (card_Icc_modEq_bounds hQ (hlift_lt r) M).2
      _ = (sqRootsModSq a t).card * (M / Q + 1) := by simp

/-- Raising the upper argument of `jacobiSym` to an odd power leaves it unchanged. -/
theorem jacobiSym_pow_odd (n d : ℕ) {g₀ : ℕ} (hg₀ : Odd g₀) :
    jacobiSym ((n ^ g₀ : ℕ) : ℤ) d = jacobiSym (n : ℤ) d := by
  rw [Nat.cast_pow, jacobiSym.pow_left]
  rcases hg₀ with ⟨k, rfl⟩
  rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h
  · rw [h, zero_pow (by omega)]
  · rw [h, one_pow]
  · rw [h, pow_succ, pow_mul]; norm_num

/-- Nonnegativity of `∑ d ∈ t.divisors, jacobiSym a d` for ANY `a` and ANY odd squarefree `t`
(even when `¬ Nat.Coprime a t`). -/
theorem sum_jacobiSym_divisors_nonneg (a : ℕ) {t : ℕ} (ht_odd : Odd t) (ht_sf : Squarefree t) :
    0 ≤ ∑ d ∈ t.divisors, (jacobiSym (a : ℤ) d : ℝ) := by
  let g := Nat.gcd a t
  let t' := t / g
  have hg_dvd : g ∣ t := Nat.gcd_dvd_right a t
  have ht_eq : g * t' = t := Nat.mul_div_cancel' hg_dvd
  have ht'_dvd : t' ∣ t := ht_eq ▸ dvd_mul_left t' g
  have ht'_sf : Squarefree t' := ht_sf.squarefree_of_dvd ht'_dvd
  have ht'_odd : Odd t' := by
    rcases Nat.even_or_odd t' with hev | hodd
    · exfalso; exact (Nat.not_even_iff_odd.mpr ht_odd) (ht_eq ▸ hev.mul_left g)
    · exact hodd
  have hcop_at' : Nat.Coprime a t' := by
    refine Nat.coprime_of_dvd fun p hp hpa hpt' ↦ ?_
    have hpg : p ∣ g := Nat.dvd_gcd hpa (dvd_trans hpt' ht'_dvd)
    exact hp.not_isUnit (ht_sf p (ht_eq ▸ mul_dvd_mul hpg hpt'))
  have hsum_eq : ∑ d ∈ t.divisors, (jacobiSym (a : ℤ) d : ℝ) =
      ∑ d ∈ t'.divisors, (jacobiSym (a : ℤ) d : ℝ) := by
    symm
    refine Finset.sum_subset (Nat.divisors_subset_of_dvd ht_sf.ne_zero ht'_dvd) fun d hd hnot ↦ ?_
    have hdt : d ∣ t := Nat.dvd_of_mem_divisors hd
    have hnot_cop : ¬ Nat.Coprime d g := by
      intro hcop_dg
      have hdt' : d ∣ t' := hcop_dg.dvd_of_dvd_mul_left (ht_eq.symm ▸ hdt)
      exact hnot (Nat.mem_divisors.mpr ⟨hdt', ht'_sf.ne_zero⟩)
    have hgcd_gt : 1 < Nat.gcd d g := by
      have hpos : 0 < Nat.gcd d g := Nat.gcd_pos_of_pos_right d
        (Nat.pos_of_ne_zero fun h0 ↦ ht_sf.ne_zero (by rw [← ht_eq, h0, zero_mul]))
      have hne1 : Nat.gcd d g ≠ 1 := hnot_cop
      omega
    have hgcd_ad : Int.gcd (a : ℤ) d ≠ 1 := by
      intro h1
      have hcop_ad : Nat.Coprime a d := by simpa [Int.gcd, Nat.Coprime] using h1
      have hdvd_ad : Nat.gcd d g ∣ Nat.gcd a d :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right d g) (Nat.gcd_dvd_left a t))
          (Nat.gcd_dvd_left d g)
      rw [hcop_ad.gcd_eq_one] at hdvd_ad
      have := Nat.le_of_dvd zero_lt_one hdvd_ad; omega
    have h0 : jacobiSym (a : ℤ) d = 0 := by
      by_contra hne
      exact hgcd_ad ((jacobiSym.eq_zero_iff.not.mp hne) |> fun h ↦ by
        by_contra h1; exact h ⟨Nat.ne_of_gt (Nat.pos_of_ne_zero (fun hd0 ↦
          ht_sf.ne_zero (zero_dvd_iff.mp (hd0 ▸ hdt)))), h1⟩)
    simp [h0]
  rw [hsum_eq, ← card_sqRootsModSq_eq_sum_jacobi ht'_odd ht'_sf hcop_at']
  positivity

/-! ### Part 3: Möbius Squarefree Indicator and Symmetric Pólya–Vinogradov Double Sum -/

/-- Möbius squarefree indicator: for `1 ≤ n ≤ N`,
`∑ a ∈ [1, N], (if a ^ 2 ∣ n then μ(a) else 0) = if Squarefree n then 1 else 0`. -/
theorem sum_moebius_sq_dvd_eq_ite {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∑ a ∈ Finset.Icc 1 N, (if a ^ 2 ∣ n then (μ a : ℝ) else 0) =
      if Squarefree n then (1 : ℝ) else 0 := by
  let P := (n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).prod id
  have hP_pos : 1 ≤ P := Finset.one_le_prod fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hP_le : P ≤ n := by
    have hsub : n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n) ⊆ n.primeFactors :=
      Finset.filter_subset _ _
    have hdvd : P ∣ n := dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd n)
    exact Nat.le_of_dvd hn1 hdvd
  have hprime_dvd_prod : ∀ {q : ℕ} {s : Finset ℕ}, q.Prime → q ∣ s.prod id → ∃ p ∈ s, q ∣ p := by
    intro q s hq
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h hq.not_dvd_one
    | @insert a s has ih =>
      intro h; rw [Finset.prod_insert has] at h
      rcases hq.dvd_mul.mp h with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨p, hp, hqp⟩ := ih hs; exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
  have hP_sf : Squarefree P := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hqP : q ∣ P := dvd_trans (dvd_mul_right q q) hqq
    have hq_mem : q ∈ n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n) := by
      obtain ⟨p, hp, hqp⟩ := hprime_dvd_prod hq hqP
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rwa [(Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp]
    have hprod_eq : P = q * ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).erase q).prod id := by
      dsimp only [P]; rw [← Finset.mul_prod_erase _ _ hq_mem]; rfl
    rw [hprod_eq] at hqq
    have hq_rest : q ∣ ((n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n)).erase q).prod id :=
      (Nat.mul_dvd_mul_iff_left hq.pos).mp hqq
    obtain ⟨p, hp, hqp⟩ := hprime_dvd_prod hq hq_rest
    have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hp_prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
    exact hp_ne ((Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp).symm
  have hdiv_sub : P.divisors ⊆ Finset.Icc 1 N := by
    intro a ha
    have ha' := Nat.mem_divisors.mp ha
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ ha'.2 (zero_dvd_iff.mp (h0 ▸ ha'.1))
    exact Finset.mem_Icc.mpr ⟨ha1, (Nat.le_of_dvd hP_pos ha'.1).trans (hP_le.trans hnN)⟩
  have hsq_iff : ∀ a : ℕ, Squarefree a → (a ^ 2 ∣ n ↔ a ∣ P) := by
    intro a ha_sf
    constructor
    · intro ha2n
      rw [← Nat.prod_primeFactors_of_squarefree ha_sf]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      have hp2n : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow_of_dvd hpa 2) ha2n
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp_prime, dvd_trans (dvd_pow_self p two_ne_zero) hp2n, by omega⟩, hp2n⟩
    · intro haP
      have ha_sub : a.primeFactors ⊆ n.primeFactors.filter (fun p ↦ p ^ 2 ∣ n) := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hpP : p ∣ P := dvd_trans (Nat.dvd_of_mem_primeFactors hp) haP
        obtain ⟨q, hq, hpq⟩ := hprime_dvd_prod hp_prime hpP
        have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        rwa [(Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq]
      rw [← Nat.prod_primeFactors_of_squarefree ha_sf, ← Finset.prod_pow]
      have hprod_sq_dvd : ∀ s : Finset ℕ,
          (∀ p ∈ s, p.Prime ∧ p ^ 2 ∣ n) → (∏ p ∈ s, p ^ 2) ∣ n := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s hps ih =>
          intro hs
          rw [Finset.prod_insert hps]
          have hp_pr := (hs p (Finset.mem_insert_self p s)).1
          have hp_dvd := (hs p (Finset.mem_insert_self p s)).2
          have hs_dvd := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ s, q ^ 2) := by
            refine Nat.Coprime.prod_right fun q hq ↦ ?_
            have hq_pr := (hs q (Finset.mem_insert_of_mem hq)).1
            have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
            exact ((Nat.coprime_primes hp_pr hq_pr).mpr hne).pow 2 2
          exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd
      exact hprod_sq_dvd a.primeFactors fun p hp ↦
        ⟨Nat.prime_of_mem_primeFactors hp, (Finset.mem_filter.mp (ha_sub hp)).2⟩
  have hsum_eq : ∑ a ∈ Finset.Icc 1 N, (if a ^ 2 ∣ n then (μ a : ℝ) else 0) =
      ∑ a ∈ P.divisors, (μ a : ℝ) := by
    rw [← Finset.sum_subset hdiv_sub]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_sf : Squarefree a := hP_sf.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hsq_iff a ha_sf).mpr (Nat.dvd_of_mem_divisors ha)) h]
    · intro a _ hnot
      by_cases ha_sf : Squarefree a
      · rw [ite_eq_right_iff.mpr fun h ↦
          absurd (Nat.mem_divisors.mpr ⟨(hsq_iff a ha_sf).mp h, by omega⟩) hnot]
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree ha_sf]
  rw [hsum_eq]
  have hzeta : (∑ a ∈ P.divisors, (μ a : ℤ)) = if P = 1 then 1 else 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ ↦ f P) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    exact h1
  have hzetaR : (∑ a ∈ P.divisors, (μ a : ℝ)) = if P = 1 then (1 : ℝ) else 0 := by
    have hcast :
        ((∑ a ∈ P.divisors, (μ a : ℤ) : ℤ) : ℝ) = ((if P = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) hzeta
    push_cast at hcast
    split_ifs at hcast ⊢ <;> simpa using hcast
  rw [hzetaR]
  have hP1_iff : P = 1 ↔ Squarefree n := by
    constructor
    · intro hP1
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hp_mem : p ∈ n.primeFactors.filter (fun q ↦ q ^ 2 ∣ n) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp, dvd_trans (dvd_mul_right p p) hpp, by omega⟩, by simpa [sq] using hpp⟩
      have hpP : p ∣ P := Finset.dvd_prod_of_mem id hp_mem
      rw [hP1] at hpP
      exact hp.not_dvd_one hpP
    · intro hsf
      have hempty : n.primeFactors.filter (fun q ↦ q ^ 2 ∣ n) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
        exact hp_prime.not_isUnit (hsf p (by simpa [sq] using hp'.2))
      dsimp only [P]; rw [hempty, Finset.prod_empty]
  by_cases hsf : Squarefree n
  · simp [hsf, hP1_iff.mpr hsf]
  · simp [hsf, show P ≠ 1 from fun h ↦ hsf (hP1_iff.mp h)]

/-- Elementary telescoping bound: `∑ a ∈ Ioc A B, 1 / a ^ 2 ≤ 1 / A` for `A ≥ 1`. -/
theorem sum_inv_sq_tail_le {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  induction B with
  | zero => simp
  | succ k ih =>
    by_cases hAk : A ≤ k
    · have hstep : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hlt_ind : ∀ m : ℕ, A ≤ m →
          ∑ a ∈ Finset.Ioc A m, (1 : ℝ) / ((a : ℝ) ^ 2) ≤ 1 / (A : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ j ihj =>
          rcases eq_or_lt_of_le hm with rfl | hAj
          · simp
          · have hst : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hst, Finset.sum_insert (by simp)]
            have h1 := ihj (by omega)
            have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
            have hterm : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤
                1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
              have hsub : (1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
                  1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
                field_simp; push_cast; ring
              rw [hsub]
              refine one_div_le_one_div_of_le (mul_pos hj_pos hj1_pos) ?_
              rw [sq]; gcongr; linarith
            linarith
      have h1 := hlt_ind (k + 1) (by omega)
      have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    · have : Finset.Ioc A (k + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; rw [Finset.mem_Ioc] at hx; omega
      rw [this, Finset.sum_empty]; positivity

/-- Elementary bound: `∑ d ∈ [1, N], 1 / √d ≤ 2 * √N`. -/
theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, Finset.sum_insert (by simp)]
    have hterm : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        have h2 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ))
        push_cast at h1 ⊢
        nlinarith
      rw [div_le_iff₀ hk1_pos]
      nlinarith
    linarith

end TauCeti.SoundararajanOrder
