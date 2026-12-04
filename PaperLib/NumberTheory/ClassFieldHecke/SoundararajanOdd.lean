module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.FundamentalDiscriminant

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Squarefree
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanDouble
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanWeight
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanSieve

/-!
# Soundararajan Lower Bound for `g = 2 * g₀` (`g₀ ≥ 3` Odd)

This module proves Case 2 of Soundararajan's theorem (2000, *J. London Math. Soc.* 61, 681–690):
for every odd integer `g₀ ≥ 3` and every `ε > 0`, the number of negative fundamental
discriminants `-Δ ∈ [-x, 0)` whose class group contains an element of exact order `2 * g₀` is
at least `c * x ^ (1 / 2 + 3 / (2 * g₀ + 2) - ε)` for all sufficiently large `x`.

The proof combines:
1. Off-diagonal nonvanishing and divisor pair bounds (`sq_mul_pow_odd_ne_of_ne_squarefree`,
   `card_pairs_mul_sub_eq_le_two_mul_divisors`, `card_diag_T_good_le`).
2. The bilinear weight and three-range prime-square sieve lower bounds from
   `SoundararajanWeight` and `SoundararajanSieve`.
3. Cauchy–Schwarz multiplicity elimination and the algebraic order-`2 * g₀` witness
   `exists_orderOf_eq_case2` from `SoundararajanOrder`.
-/

public section

open scoped BigOperators NumberField
open Filter Topology

namespace TauCeti.SoundararajanOrder

/-! ### Part 1: Off-Diagonal Nonvanishing and Divisor Pair Bound -/

private lemma sq_mul_pow_odd_ne_of_ne_squarefree {g₀ n₁ n₂ t₁ t₂ : ℕ}
    (hg₀_odd : Odd g₀) (hn₁_sf : Squarefree n₁) (hn₂_sf : Squarefree n₂)
    (hne : n₁ ≠ n₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    t₁ ^ 2 * n₂ ^ g₀ ≠ t₂ ^ 2 * n₁ ^ g₀ := by
  intro heq
  have hn₁0 : n₁ ≠ 0 := hn₁_sf.ne_zero
  have hn₂0 : n₂ ≠ 0 := hn₂_sf.ne_zero
  have hfac_ne : n₁.factorization ≠ n₂.factorization := fun h ↦
    hne (Nat.eq_of_factorization_eq hn₁0 hn₂0 (Finsupp.ext_iff.mp h))
  have hex : ∃ p : ℕ, n₁.factorization p ≠ n₂.factorization p := by
    by_contra hall; push Not at hall; exact hfac_ne (Finsupp.ext hall)
  obtain ⟨p, hp_ne⟩ := hex
  have hle1 : ∀ {n : ℕ}, Squarefree n → n.factorization p ≤ 1 := by
    intro n hsf
    by_contra hgt
    have hge2 : 2 ≤ n.factorization p := by omega
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors
        (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega))
    have hp2 : p ^ 2 ∣ n := dvd_trans (pow_dvd_pow p hge2) (Nat.ordProj_dvd n p)
    exact hp_prime.not_isUnit (hsf p (by simpa [sq] using hp2))
  have h1 := hle1 hn₁_sf
  have h2 := hle1 hn₂_sf
  have hf := congrArg (fun k : ℕ ↦ k.factorization p) heq
  rw [Nat.factorization_mul (pow_ne_zero 2 (by omega)) (pow_ne_zero g₀ hn₂0),
    Nat.factorization_mul (pow_ne_zero 2 (by omega)) (pow_ne_zero g₀ hn₁0),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hf
  rcases hg₀_odd with ⟨k, rfl⟩
  have h10 : n₁.factorization p = 0 ∨ n₁.factorization p = 1 := by omega
  have h20 : n₂.factorization p = 0 ∨ n₂.factorization p = 1 := by omega
  rcases h10 with h10 | h10 <;> rcases h20 with h20 | h20 <;>
    simp only [h10, h20, mul_zero, mul_one, add_zero] at hf hp_ne <;> omega

private lemma card_pairs_mul_sub_eq_le_two_mul_divisors {t₁ t₂ K : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hK : 1 ≤ K) {S : Finset (ℕ × ℕ)}
    (hS : ∀ x ∈ S, 1 ≤ x.1 ∧ 1 ≤ x.2 ∧
      (((t₁ * x.2 : ℕ) : ℤ) ^ 2 - ((t₂ * x.1 : ℕ) : ℤ) ^ 2).natAbs = K) :
    S.card ≤ 2 * K.divisors.card := by
  let f : ℕ × ℕ → ℕ × Bool := fun x ↦
    (t₁ * x.2 + t₂ * x.1, decide (t₂ * x.1 ≤ t₁ * x.2))
  have hmaps : ∀ x ∈ S, f x ∈ K.divisors ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    obtain ⟨h1, h2, hdiff⟩ := hS x hx
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, Finset.mem_univ _⟩
    have hfac : (((t₁ * x.2 : ℕ) : ℤ) ^ 2 - ((t₂ * x.1 : ℕ) : ℤ) ^ 2) =
        (((t₁ * x.2 : ℕ) : ℤ) - ((t₂ * x.1 : ℕ) : ℤ)) *
        (((t₁ * x.2 + t₂ * x.1 : ℕ) : ℤ)) := by push_cast; ring
    rw [hfac, Int.natAbs_mul, Int.natAbs_natCast] at hdiff
    exact ⟨(((t₁ * x.2 : ℕ) : ℤ) - ((t₂ * x.1 : ℕ) : ℤ)).natAbs,
      by rw [mul_comm, hdiff]⟩
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, hdx⟩ := hS x (Finset.mem_coe.mp hx)
    obtain ⟨hy1, hy2, hdy⟩ := hS y (Finset.mem_coe.mp hy)
    have hsum : t₁ * x.2 + t₂ * x.1 = t₁ * y.2 + t₂ * y.1 := congrArg Prod.fst hxy
    have hsgn : decide (t₂ * x.1 ≤ t₁ * x.2) = decide (t₂ * y.1 ≤ t₁ * y.2) :=
      congrArg Prod.snd hxy
    have hfac_eq : ∀ z : ℕ × ℕ,
        (((t₁ * z.2 : ℕ) : ℤ) ^ 2 - ((t₂ * z.1 : ℕ) : ℤ) ^ 2).natAbs =
        (((t₁ * z.2 : ℕ) : ℤ) - ((t₂ * z.1 : ℕ) : ℤ)).natAbs *
          (t₁ * z.2 + t₂ * z.1) := by
      intro z
      have h1 : (((t₁ * z.2 : ℕ) : ℤ) ^ 2 - ((t₂ * z.1 : ℕ) : ℤ) ^ 2) =
          (((t₁ * z.2 : ℕ) : ℤ) - ((t₂ * z.1 : ℕ) : ℤ)) *
          (((t₁ * z.2 + t₂ * z.1 : ℕ) : ℤ)) := by push_cast; ring
      rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
    have hupos : 0 < t₁ * x.2 + t₂ * x.1 := by nlinarith
    have habs_eq :
        (((t₁ * x.2 : ℕ) : ℤ) - ((t₂ * x.1 : ℕ) : ℤ)).natAbs =
        (((t₁ * y.2 : ℕ) : ℤ) - ((t₂ * y.1 : ℕ) : ℤ)).natAbs := by
      rw [hfac_eq x] at hdx; rw [hfac_eq y, ← hsum] at hdy
      exact Nat.eq_of_mul_eq_mul_right hupos (hdx.trans hdy.symm)
    have hdiff_eq :
        ((t₁ * x.2 : ℕ) : ℤ) - ((t₂ * x.1 : ℕ) : ℤ) =
        ((t₁ * y.2 : ℕ) : ℤ) - ((t₂ * y.1 : ℕ) : ℤ) := by
      by_cases hxle : t₂ * x.1 ≤ t₁ * x.2
      · have hyle : t₂ * y.1 ≤ t₁ * y.2 := by
          have : decide (t₂ * y.1 ≤ t₁ * y.2) = true := by simpa [hxle] using hsgn.symm
          exact of_decide_eq_true this
        omega
      · have hyle : ¬ (t₂ * y.1 ≤ t₁ * y.2) := by
          have : decide (t₂ * y.1 ≤ t₁ * y.2) = false := by simpa [hxle] using hsgn.symm
          exact of_decide_eq_false this
        omega
    have h2x2 : t₁ * x.2 = t₁ * y.2 := by omega
    have h2x1 : t₂ * x.1 = t₂ * y.1 := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ht₂ h2x1) (Nat.eq_of_mul_eq_mul_left ht₁ h2x2)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_product, mul_comm] using hcard

/-! ### Part 2: Coprimality and Diagonal Pair Upper Bound on `T_good` -/

private lemma coprime_m_n_of_squarefree_quot {g₀ n t m : ℕ}
    (hg₀2 : 2 ≤ g₀) (hcop_nt : Nat.Coprime n t)
    (ht2 : t ^ 2 ∣ n ^ g₀ - m ^ 2) (hsf : Squarefree ((n ^ g₀ - m ^ 2) / t ^ 2)) :
    Nat.Coprime m n := by
  refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ ?_
  have hp2_ng : p ^ 2 ∣ n ^ g₀ := dvd_trans (pow_dvd_pow p hg₀2) (pow_dvd_pow_of_dvd hpn g₀)
  have hp2_m2 : p ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hpm 2
  have hp2_sub : p ^ 2 ∣ n ^ g₀ - m ^ 2 := Nat.dvd_sub hp2_ng hp2_m2
  have hmul : t ^ 2 * ((n ^ g₀ - m ^ 2) / t ^ 2) = n ^ g₀ - m ^ 2 := Nat.mul_div_cancel' ht2
  rw [← hmul] at hp2_sub
  have hp_not_t : ¬ (p ∣ t) := fun hpt ↦
    hp.not_dvd_one (hcop_nt.gcd_eq_one ▸ Nat.dvd_gcd hpn hpt)
  have hcop_pt : Nat.Coprime (p ^ 2) (t ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr hp_not_t).pow_left 2).pow_right 2
  have hp2_d₀ : p ^ 2 ∣ (n ^ g₀ - m ^ 2) / t ^ 2 := hcop_pt.dvd_of_dvd_mul_left hp2_sub
  exact hp.not_isUnit (hsf p (by simpa [sq] using hp2_d₀))

private lemma card_diag_T_good_le
    {g₀ N T M : ℕ} {D : ℝ}
    (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀) (hT1 : 1 ≤ T) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hD_nn : 0 ≤ D)
    (hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ D)
    (hDdivK : ∀ K ∈ Finset.Icc 1 ((T + T / 8) ^ 2 * (2 * N) ^ g₀),
      (K.divisors.card : ℝ) ≤ D) :
    let N_set := (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1)
    let T_set := (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1)
    let T_good := ((N_set ×ˢ T_set) ×ˢ Finset.Icc 1 M).filter (fun x ↦
      Nat.Coprime x.1.1 x.1.2 ∧ 210 ∣ x.2 ∧ x.1.2 ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2 ∧
      Squarefree ((x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2))
    let φ : (ℕ × ℕ) × ℕ → ℕ := fun x ↦ (x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2
    (((T_good ×ˢ T_good).filter (fun p ↦ φ p.1 = φ p.2)).card : ℝ) ≤
      (T_good.card : ℝ) * D + ((N_set.card : ℝ) * (T_set.card : ℝ)) ^ 2 * (2 * D) := by
  intro N_set T_set T_good φ
  let Diag := (T_good ×ˢ T_good).filter (fun p ↦ φ p.1 = φ p.2)
  let D_same := Diag.filter (fun p ↦ p.1.1.1 = p.2.1.1)
  let D_diff := Diag.filter (fun p ↦ p.1.1.1 ≠ p.2.1.1)
  have hm_lt_ng : ∀ x ∈ T_good, x.2 ^ 2 < x.1.1 ^ g₀ := by
    intro x hx
    have hxP := (Finset.mem_filter.mp hx).1
    have hn_m := (Finset.mem_product.mp (Finset.mem_product.mp hxP).1).1
    have hm_m := (Finset.mem_product.mp hxP).2
    have hnN : N ≤ x.1.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_m).1).1
    have hmM : x.2 ≤ M := (Finset.mem_Icc.mp hm_m).2
    have h1 : x.2 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hmM 2
    have h2 : N ^ g₀ ≤ x.1.1 ^ g₀ := Nat.pow_le_pow_left hnN g₀
    have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
    omega
  have hsplit : (Diag.card : ℝ) ≤ (D_same.card : ℝ) + (D_diff.card : ℝ) := by
    have hsub : Diag ⊆ D_same ∪ D_diff := fun p hp ↦ by
      by_cases h : p.1.1.1 = p.2.1.1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Same-`n` diagonal pairs bounded by `T_good.card * D`
  have hsame : (D_same.card : ℝ) ≤ (T_good.card : ℝ) * D := by
    have hcov : D_same ⊆ T_good.biUnion (fun x ↦
        (T_good.filter (fun y ↦ y.1.1 = x.1.1 ∧ φ y = φ x)).image (fun y ↦ (x, y))) := by
      intro p hp
      simp only [D_same, Diag, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hx, hy⟩, hφ⟩, hne⟩
      exact Finset.mem_biUnion.mpr ⟨p.1, hx, Finset.mem_image.mpr
        ⟨p.2, Finset.mem_filter.mpr ⟨hy, hne.symm, hφ.symm⟩, rfl⟩⟩
    have h1 : (D_same.card : ℝ) ≤ ∑ x ∈ T_good,
        ((T_good.filter (fun y ↦ y.1.1 = x.1.1 ∧ φ y = φ x)).card : ℝ) := by
      have hnat : D_same.card ≤ ∑ x ∈ T_good,
          (T_good.filter (fun y ↦ y.1.1 = x.1.1 ∧ φ y = φ x)).card :=
        (Finset.card_le_card hcov).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
      exact_mod_cast hnat
    have hfib : ∀ x ∈ T_good,
        ((T_good.filter (fun y ↦ y.1.1 = x.1.1 ∧ φ y = φ x)).card : ℝ) ≤ D := by
      intro x hx
      have hx_f := Finset.mem_filter.mp hx
      have hn_m := (Finset.mem_product.mp (Finset.mem_product.mp hx_f.1).1).1
      have ht_m := (Finset.mem_product.mp (Finset.mem_product.mp hx_f.1).1).2
      have hn_f := Finset.mem_filter.mp hn_m
      have hnIcc := Finset.mem_Icc.mp hn_f.1
      have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht_m).1
      have hn_odd : Odd x.1.1 := Nat.odd_iff.mpr (Nat.ModEq.of_dvd (by norm_num : 2 ∣ 420)
        (hn_f.2.2.trans (by norm_num : 1 = 1 % 420)))
      have hd₀_pos : 1 ≤ φ x := by
        have hlt := hm_lt_ng x hx
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hx_f.2.2.2.1) (pow_pos (by omega) 2)
      let Sols := (Finset.Icc 1 M ×ˢ Finset.Icc 1 (T + T / 8)).filter
        (fun q ↦ Nat.Coprime q.1 x.1.1 ∧ q.1 ^ 2 + q.2 ^ 2 * φ x = x.1.1 ^ g₀)
      have hle_sols : (T_good.filter (fun y ↦ y.1.1 = x.1.1 ∧ φ y = φ x)).card ≤
          Sols.card := by
        refine Finset.card_le_card_of_injOn (fun y ↦ (y.2, y.1.2)) ?_ ?_
        · intro y hy
          have hy_f := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
          have hyG := Finset.mem_filter.mp hy_f.1
          have ht2_m := (Finset.mem_product.mp (Finset.mem_product.mp hyG.1).1).2
          have hm2_m := (Finset.mem_product.mp hyG.1).2
          have ht2Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht2_m).1
          have hlt2 := hm_lt_ng y hy_f.1
          have hcop_my : Nat.Coprime y.2 x.1.1 := by
            rw [← hy_f.2.1]
            exact coprime_m_n_of_squarefree_quot (by omega) hyG.2.1 hyG.2.2.2.1 hyG.2.2.2.2
          have heq : y.2 ^ 2 + y.1.2 ^ 2 * φ x = x.1.1 ^ g₀ := by
            rw [← hy_f.2.2, ← hy_f.2.1]
            have hmul : y.1.2 ^ 2 * φ y = y.1.1 ^ g₀ - y.2 ^ 2 := Nat.mul_div_cancel' hyG.2.2.2.1
            omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr
              ⟨hm2_m, Finset.mem_Icc.mpr ⟨hT1.trans ht2Icc.1, ht2Icc.2⟩⟩,
              hcop_my, heq⟩)
        · intro y₁ hy₁ y₂ hy₂ hpair
          dsimp only at hpair
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2.1
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2.1
          have hm_eq : y₁.2 = y₂.2 := (Prod.mk.inj hpair).1
          have ht_eq : y₁.1.2 = y₂.1.2 := (Prod.mk.inj hpair).2
          exact Prod.ext (Prod.ext (h1.trans h2.symm) ht_eq) hm_eq
      have hsols_le : Sols.card ≤ x.1.1.divisors.card :=
        card_sols_sq_add_mul_sq_le_divisors hn_odd hn_f.2.1 (by omega) hd₀_pos
          (by omega) M (T + T / 8)
      have hcast : ((T_good.filter (fun y ↦ y.1.1 = x.1.1 ∧ φ y = φ x)).card : ℝ) ≤
          (x.1.1.divisors.card : ℝ) := by exact_mod_cast hle_sols.trans hsols_le
      exact hcast.trans (hDdivN x.1.1 (Finset.mem_Icc.mpr ⟨by omega, hnIcc.2⟩))
    calc (D_same.card : ℝ)
        ≤ ∑ _x ∈ T_good, D := h1.trans (Finset.sum_le_sum hfib)
      _ = (T_good.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Different-`n` diagonal pairs bounded by `(N_set.card * T_set.card)^2 * (2 * D)`
  have hdiff : (D_diff.card : ℝ) ≤ ((N_set.card : ℝ) * (T_set.card : ℝ)) ^ 2 * (2 * D) := by
    let Base := (N_set ×ˢ T_set) ×ˢ (N_set ×ˢ T_set)
    have hcov : D_diff ⊆ Base.biUnion (fun q ↦
        D_diff.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)) := by
      intro p hp
      simp only [D_diff, Diag, T_good, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_biUnion.mpr ⟨(p.1.1, p.2.1),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr hp.1.1.1.1.1,
          Finset.mem_product.mpr hp.1.1.2.1.1⟩,
        Finset.mem_filter.mpr ⟨by
          simp only [D_diff, Diag, T_good, Finset.mem_filter, Finset.mem_product]; exact hp,
          rfl, rfl⟩⟩
    have h1 : (D_diff.card : ℝ) ≤ ∑ q ∈ Base,
        ((D_diff.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hfib : ∀ q ∈ Base,
        ((D_diff.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)).card : ℝ) ≤ 2 * D := by
      intro q hq
      let Fib := D_diff.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)
      change (Fib.card : ℝ) ≤ 2 * D
      by_cases hne : q.1.1 = q.2.1
      · have hempty : Fib = ∅ := by
          ext p; simp only [Fib, D_diff, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hneq⟩, h1, h2⟩
          exact hneq (by rw [h1, h2, hne])
        rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · have hq1 := Finset.mem_product.mp (Finset.mem_product.mp hq).1
        have hq2 := Finset.mem_product.mp (Finset.mem_product.mp hq).2
        have hn1_f := Finset.mem_filter.mp hq1.1
        have ht1_f := Finset.mem_filter.mp hq1.2
        have hn2_f := Finset.mem_filter.mp hq2.1
        have ht2_f := Finset.mem_filter.mp hq2.2
        have hn1I := Finset.mem_Icc.mp hn1_f.1
        have ht1I := Finset.mem_Icc.mp ht1_f.1
        have hn2I := Finset.mem_Icc.mp hn2_f.1
        have ht2I := Finset.mem_Icc.mp ht2_f.1
        let n₁ := q.1.1; let t₁ := q.1.2; let n₂ := q.2.1; let t₂ := q.2.2
        let K : ℕ :=
          (((t₁ ^ 2 * n₂ ^ g₀ : ℕ) : ℤ) - ((t₂ ^ 2 * n₁ ^ g₀ : ℕ) : ℤ)).natAbs
        have hK_pos : 1 ≤ K := by
          have hne_mul := sq_mul_pow_odd_ne_of_ne_squarefree hg₀_odd hn1_f.2.1 hn2_f.2.1 hne
            (by omega : 1 ≤ t₁) (by omega : 1 ≤ t₂)
          have hneZ : ((t₁ ^ 2 * n₂ ^ g₀ : ℕ) : ℤ) -
              ((t₂ ^ 2 * n₁ ^ g₀ : ℕ) : ℤ) ≠ 0 := by
            intro hz; apply hne_mul; exact_mod_cast sub_eq_zero.mp hz
          exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hneZ)
        have hK_le : K ≤ (T + T / 8) ^ 2 * (2 * N) ^ g₀ := by
          have hA : t₁ ^ 2 * n₂ ^ g₀ ≤ (T + T / 8) ^ 2 * (2 * N) ^ g₀ :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ht1I.2 2) (Nat.pow_le_pow_left hn2I.2 g₀)
          have hB : t₂ ^ 2 * n₁ ^ g₀ ≤ (T + T / 8) ^ 2 * (2 * N) ^ g₀ :=
            Nat.mul_le_mul (Nat.pow_le_pow_left ht2I.2 2) (Nat.pow_le_pow_left hn1I.2 g₀)
          dsimp only [K]; omega
        let S := Fib.image (fun p ↦ (p.1.2, p.2.2))
        have hFib_eq : Fib.card = S.card := by
          symm
          refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hpair ↦ ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
          have hm1_eq : p₁.1.2 = p₂.1.2 := (Prod.mk.inj hpair).1
          have hm2_eq : p₁.2.2 = p₂.2.2 := (Prod.mk.inj hpair).2
          exact Prod.ext
            (Prod.ext (h1.1.trans h2.1.symm) hm1_eq)
            (Prod.ext (h1.2.trans h2.2.symm) hm2_eq)
        have hS_prop : ∀ z ∈ S, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧
            (((t₁ * z.2 : ℕ) : ℤ) ^ 2 - ((t₂ * z.1 : ℕ) : ℤ) ^ 2).natAbs = K := by
          intro z hz
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
          have hp_f := Finset.mem_filter.mp hp
          have hpD := Finset.mem_filter.mp (Finset.mem_filter.mp hp_f.1).1
          have hxG := (Finset.mem_product.mp hpD.1).1
          have hyG := (Finset.mem_product.mp hpD.1).2
          have hφ := hpD.2
          have hm1I := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxG).1).2
          have hm2I := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hyG).1).2
          have hdvd1 := (Finset.mem_filter.mp hxG).2.2.2.1
          have hdvd2 := (Finset.mem_filter.mp hyG).2.2.2.1
          have hlt1 := hm_lt_ng p.1 hxG
          have hlt2 := hm_lt_ng p.2 hyG
          have heq1 : p.1.2 ^ 2 + p.1.1.2 ^ 2 * φ p.1 = p.1.1.1 ^ g₀ := by
            have hmul : p.1.1.2 ^ 2 * φ p.1 = p.1.1.1 ^ g₀ - p.1.2 ^ 2 :=
              Nat.mul_div_cancel' hdvd1
            omega
          have heq2 : p.2.2 ^ 2 + p.2.1.2 ^ 2 * φ p.2 = p.2.1.1 ^ g₀ := by
            have hmul : p.2.1.2 ^ 2 * φ p.2 = p.2.1.1 ^ g₀ - p.2.2 ^ 2 :=
              Nat.mul_div_cancel' hdvd2
            omega
          have hp11 : p.1.1.1 = n₁ := congrArg Prod.fst hp_f.2.1
          have hp12 : p.1.1.2 = t₁ := congrArg Prod.snd hp_f.2.1
          have hp21 : p.2.1.1 = n₂ := congrArg Prod.fst hp_f.2.2
          have hp22 : p.2.1.2 = t₂ := congrArg Prod.snd hp_f.2.2
          rw [hp11, hp12] at heq1; rw [hp21, hp22, ← hφ] at heq2
          have heq1Z : (p.1.2 : ℤ) ^ 2 + (t₁ : ℤ) ^ 2 * (φ p.1 : ℤ) =
              (n₁ : ℤ) ^ g₀ := by exact_mod_cast heq1
          have heq2Z : (p.2.2 : ℤ) ^ 2 + (t₂ : ℤ) ^ 2 * (φ p.1 : ℤ) =
              (n₂ : ℤ) ^ g₀ := by exact_mod_cast heq2
          have hdiffZ : (((t₁ * p.2.2 : ℕ) : ℤ) ^ 2 - ((t₂ * p.1.2 : ℕ) : ℤ) ^ 2) =
              ((t₁ ^ 2 * n₂ ^ g₀ : ℕ) : ℤ) - ((t₂ ^ 2 * n₁ ^ g₀ : ℕ) : ℤ) := by
            push_cast
            linear_combination (t₁ : ℤ) ^ 2 * heq2Z - (t₂ : ℤ) ^ 2 * heq1Z
          refine ⟨hm1I.1, hm2I.1, ?_⟩
          rw [hdiffZ]
        have hSle := card_pairs_mul_sub_eq_le_two_mul_divisors
          (by omega : 1 ≤ t₁) (by omega : 1 ≤ t₂) hK_pos hS_prop
        have hcast : (Fib.card : ℝ) ≤ 2 * (K.divisors.card : ℝ) := by
          rw [hFib_eq]; exact_mod_cast hSle
        have hKD : (K.divisors.card : ℝ) ≤ D :=
          hDdivK K (Finset.mem_Icc.mpr ⟨hK_pos, hK_le⟩)
        linarith
    calc (D_diff.card : ℝ)
        ≤ ∑ _q ∈ Base, (2 * D) := h1.trans (Finset.sum_le_sum hfib)
      _ = (Base.card : ℝ) * (2 * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N_set.card : ℝ) * (T_set.card : ℝ)) ^ 2 * (2 * D) := by
          dsimp only [Base]; rw [Finset.card_product, Finset.card_product]
          push_cast; ring
  linarith

/-! ### Part 3: Asymptotic Helper Lemmas and Case 2 Main Theorem -/

private lemma eventually_const_mul_rpow_le {C c a b : ℝ} (hc : 0 < c) (hab : a < b) :
    ∀ᶠ X : ℝ in atTop, C * X ^ a ≤ c * X ^ b := by
  have ht : Tendsto (fun X : ℝ ↦ (|C| / c) * X ^ (-(b - a))) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).const_mul (|C| / c)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually (Iio_mem_nhds zero_lt_one)]
    with X hX1 hlt
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hpow_pos : 0 < X ^ b := Real.rpow_pos_of_pos hXpos b
  have hsub : X ^ a / X ^ b = X ^ (-(b - a)) := by
    rw [← Real.rpow_sub hXpos]; congr 1; ring
  have h1 : |C| * X ^ a ≤ c * X ^ b := by
    have h2 : (|C| / c) * (X ^ a / X ^ b) < 1 := by rwa [hsub]
    have h3 : |C| * X ^ a / (c * X ^ b) < 1 := by
      have : |C| * X ^ a / (c * X ^ b) = (|C| / c) * (X ^ a / X ^ b) := by ring
      rwa [this]
    exact ((div_lt_one (mul_pos hc hpow_pos)).mp h3).le
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hXpos.le a)).trans h1

private lemma eventually_const_le_rpow {C a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, C ≤ X ^ a := by
  simpa [Real.rpow_zero, mul_one, one_mul] using
    (eventually_const_mul_rpow_le (C := C) (c := 1) (a := 0) (b := a) zero_lt_one ha)

private def oddNSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc N (2 * N)).filter (fun n ↦ Squarefree n ∧ n % 420 = 1)

private def oddTSet (T : ℕ) : Finset ℕ :=
  (Finset.Icc T (T + T / 8)).filter (fun t ↦ Squarefree t ∧ t % 210 = 1)

private def oddTGood (g₀ N T M : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((oddNSet N ×ˢ oddTSet T) ×ˢ Finset.Icc 1 M).filter (fun x ↦
    Nat.Coprime x.1.1 x.1.2 ∧ 210 ∣ x.2 ∧ x.1.2 ^ 2 ∣ x.1.1 ^ g₀ - x.2 ^ 2 ∧
    Squarefree ((x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2))

private def oddPhi (g₀ : ℕ) (x : (ℕ × ℕ) × ℕ) : ℕ :=
  (x.1.1 ^ g₀ - x.2 ^ 2) / x.1.2 ^ 2

private noncomputable def oddW (g₀ N T : ℕ) : ℝ :=
  ∑ n ∈ oddNSet N, ∑ t ∈ oddTSet T,
    if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0

private noncomputable def oddPV (N T A₀ : ℕ) (D : ℝ) : ℝ :=
  3 * (A₀ : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Real.sqrt ((2 * N : ℕ) : ℝ) *
    (1 + Real.log ((2 * N : ℕ) : ℝ)) +
    2 * ((2 * N : ℕ) : ℝ) * ((T + T / 8 : ℕ) : ℝ) * D / (A₀ : ℝ)

private lemma odd_PV_and_W_bounds
    {g₀ N T A₀ S₀ : ℕ} {X α₁ α₂ α γ δ C_div cA_lo cPV cNT_lo : ℝ}
    (hg₀_odd : Odd g₀) (hN5 : 5 ≤ N) (hT16 : 16 ≤ T)
    (hA₀1 : 1 ≤ A₀) (hS₀10 : 10 ≤ S₀)
    (hX_pos : 0 < X) (hX1 : 1 ≤ X) (hα₁_lt_one : α₁ < 1) (hα_eq : α = α₁ + α₂)
    (hC_div_pos : 0 < C_div) (hcA_lo_pos : 0 < cA_lo)
    (hcPV_eq : cPV = 12 * C_div / cA_lo + 12)
    (hN_le : (N : ℝ) ≤ (1 / 2) * X ^ α₁) (h2N_le : ((2 * N : ℕ) : ℝ) ≤ X ^ α₁)
    (hT_le : (T : ℝ) ≤ 2 * X ^ α₂) (hT2_le : ((T + T / 8 : ℕ) : ℝ) ≤ 4 * X ^ α₂)
    (hA₀_le : (A₀ : ℝ) ≤ X ^ (α₁ / 4))
    (hA₀_ge : cA_lo * X ^ (α₁ / 4) ≤ (A₀ : ℝ))
    (hS₀_le : (S₀ : ℝ) ≤ X ^ γ) (hS₀_ge : (1 / 2) * X ^ γ ≤ (S₀ : ℝ))
    (hXγ1 : (1 : ℝ) ≤ X ^ γ)
    (hlog : 1 + Real.log X ≤ X ^ δ)
    (hNset_ub : ((oddNSet N).card : ℝ) ≤ X ^ α₁)
    (hTset_ub : ((oddTSet T).card : ℝ) ≤ 4 * X ^ α₂)
    (hNT_lb : cNT_lo * X ^ α ≤ ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ))
    (hNS_ratio : (N : ℝ) / 420 + (S₀ : ℝ) ≤ (21 / 17 : ℝ) * ((oddNSet N).card : ℝ))
    (hTS_ratio : ((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ) ≤
      (21 / 17 : ℝ) * ((oddTSet T).card : ℝ))
    (hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ C_div * X ^ δ)
    (h13 : 2 * cPV * X ^ (α - α₁ / 4 + δ + γ) ≤ (1 / 24) * cNT_lo * X ^ α)
    (h14 : 8 * C_div * X ^ (α + δ - γ) ≤ (1 / 24) * cNT_lo * X ^ α) :
    0 ≤ oddPV N T A₀ (C_div * X ^ δ) ∧
      oddPV N T A₀ (C_div * X ^ δ) ≤ cPV * X ^ (α - α₁ / 4 + δ) ∧
      (3 / 4 : ℝ) * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) ≤ oddW g₀ N T ∧
      oddW g₀ N T ≤ 4 * C_div * X ^ (α + δ) := by
  let D : ℝ := C_div * X ^ δ
  have hD_nn : 0 ≤ D := by positivity
  have hlog_nn : 0 ≤ 1 + Real.log ((2 * N : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    linarith only [Real.log_nonneg this]
  have hPV_nn : 0 ≤ oddPV N T A₀ D := by unfold oddPV; positivity
  have hPV_le : oddPV N T A₀ D ≤ cPV * X ^ (α - α₁ / 4 + δ) := by
    have hsqrtN : Real.sqrt ((2 * N : ℕ) : ℝ) ≤ X ^ (α₁ / 2) := by
      rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast (X ^ (α₁ / 2)) 2,
        ← Real.rpow_mul hX_pos.le]
      simpa [show (α₁ / 2) * (2 : ℕ) = α₁ by push_cast; ring] using h2N_le
    have hlogN : 1 + Real.log ((2 * N : ℕ) : ℝ) ≤ X ^ δ := by
      have h2N_le_X : ((2 * N : ℕ) : ℝ) ≤ X := h2N_le.trans
        (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hα₁_lt_one.le)
      have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
      linarith only [Real.log_le_log h2N_pos h2N_le_X, hlog]
    have hterm1 : 3 * (A₀ : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Real.sqrt ((2 * N : ℕ) : ℝ) *
        (1 + Real.log ((2 * N : ℕ) : ℝ)) ≤ 12 * X ^ (α - α₁ / 4 + δ) := by
      calc 3 * (A₀ : ℝ) * ((T + T / 8 : ℕ) : ℝ) * Real.sqrt ((2 * N : ℕ) : ℝ) *
              (1 + Real.log ((2 * N : ℕ) : ℝ))
          ≤ 3 * X ^ (α₁ / 4) * (4 * X ^ α₂) * X ^ (α₁ / 2) * X ^ δ := by gcongr
        _ = 12 * (X ^ (α₁ / 4) * X ^ α₂ * X ^ (α₁ / 2) * X ^ δ) := by ring
        _ = 12 * X ^ (α - α₁ / 4 + δ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              congr 2; linarith only [hα_eq]
    have hterm2 : 2 * ((2 * N : ℕ) : ℝ) * ((T + T / 8 : ℕ) : ℝ) * D / (A₀ : ℝ) ≤
        (12 * C_div / cA_lo) * X ^ (α - α₁ / 4 + δ) := by
      calc 2 * ((2 * N : ℕ) : ℝ) * ((T + T / 8 : ℕ) : ℝ) * D / (A₀ : ℝ)
          ≤ 2 * X ^ α₁ * (4 * X ^ α₂) * (C_div * X ^ δ) / (cA_lo * X ^ (α₁ / 4)) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hA₀_ge
              gcongr
        _ = (8 * C_div / cA_lo) * (X ^ α₁ * X ^ α₂ * X ^ δ / X ^ (α₁ / 4)) := by ring
        _ = (8 * C_div / cA_lo) * X ^ (α - α₁ / 4 + δ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]
              congr 2; linarith only [hα_eq]
        _ ≤ (12 * C_div / cA_lo) * X ^ (α - α₁ / 4 + δ) := by
              gcongr; linarith only [div_nonneg hC_div_pos.le hcA_lo_pos.le]
    unfold oddPV; rw [hcPV_eq]; linarith only [hterm1, hterm2]
  have hW_lo : (3 / 4 : ℝ) * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) ≤
      oddW g₀ N T := by
    have hW_raw := card_W_lower_bound (g₀ := g₀) (N := N) (T := T) (A₀ := A₀) (S₀ := S₀)
      (Dmax := D) hg₀_odd (by omega) (by omega) hA₀1 hS₀10 hD_nn hDdivT
    have hsub1 : ((N : ℝ) / 420 + (S₀ : ℝ)) *
        (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ)) / 10 ≤
        (1 / 6 : ℝ) * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) := by
      have hmul := mul_le_mul hNS_ratio hTS_ratio (by positivity) (by positivity)
      have hnn : (0 : ℝ) ≤ ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) := by positivity
      nlinarith only [hmul, hnn]
    have hsub2 : (1 + (S₀ : ℝ)) * oddPV N T A₀ D ≤
        (1 / 24 : ℝ) * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) := by
      have hS1 : 1 + (S₀ : ℝ) ≤ 2 * X ^ γ := by linarith only [hS₀_le, hXγ1]
      have h1 : (1 + (S₀ : ℝ)) * oddPV N T A₀ D ≤
          2 * cPV * X ^ (α - α₁ / 4 + δ + γ) := by
        calc (1 + (S₀ : ℝ)) * oddPV N T A₀ D
            ≤ (2 * X ^ γ) * (cPV * X ^ (α - α₁ / 4 + δ)) :=
                mul_le_mul hS1 hPV_le hPV_nn (by positivity)
          _ = 2 * cPV * (X ^ (α - α₁ / 4 + δ) * X ^ γ) := by ring
          _ = 2 * cPV * X ^ (α - α₁ / 4 + δ + γ) := by rw [← Real.rpow_add hX_pos]
      exact h1.trans (h13.trans (by linarith only [hNT_lb]))
    have hsub3 : 4 * (N : ℝ) * (T : ℝ) * D / (S₀ : ℝ) ≤
        (1 / 24 : ℝ) * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) := by
      have h1 : 4 * (N : ℝ) * (T : ℝ) * D / (S₀ : ℝ) ≤
          8 * C_div * X ^ (α + δ - γ) := by
        calc 4 * (N : ℝ) * (T : ℝ) * D / (S₀ : ℝ)
            ≤ 4 * ((1 / 2) * X ^ α₁) * (2 * X ^ α₂) * (C_div * X ^ δ) /
                ((1 / 2) * X ^ γ) := by
                refine div_le_div₀ (by positivity) ?_ (by positivity) hS₀_ge
                gcongr
          _ = 8 * C_div * (X ^ α₁ * X ^ α₂ * X ^ δ / X ^ γ) := by ring
          _ = 8 * C_div * X ^ (α + δ - γ) := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
                  ← Real.rpow_sub hX_pos, hα_eq]
      exact h1.trans (h14.trans (by linarith only [hNT_lb]))
    change (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) -
      ((N : ℝ) / 420 + (S₀ : ℝ)) * (((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ)) / 10 -
      (1 + (S₀ : ℝ)) * oddPV N T A₀ D -
      4 * (N : ℝ) * (T : ℝ) * D / (S₀ : ℝ)) ≤ oddW g₀ N T at hW_raw
    linarith only [hW_raw, hsub1, hsub2, hsub3]
  have hW_ub : oddW g₀ N T ≤ 4 * C_div * X ^ (α + δ) := by
    have hW_le_NTD : oddW g₀ N T ≤ ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D := by
      have hterm : ∀ n ∈ oddNSet N, ∀ t ∈ oddTSet T,
          (if Nat.Coprime n t then ((sqRootsModSq (n ^ g₀) t).card : ℝ) else 0) ≤ D := by
        intro n _ t ht
        by_cases hcop : Nat.Coprime n t
        · rw [ite_eq_left hcop]
          have ht_f := Finset.mem_filter.mp ht
          have htI := Finset.mem_Icc.mp ht_f.1
          have ht_odd : Odd t := Nat.odd_iff.mpr (Nat.ModEq.of_dvd (by norm_num : 2 ∣ 210)
            (ht_f.2.2.trans (by norm_num : 1 = 1 % 210)))
          have h1 := card_sqRootsModSq_le_divisors ht_odd (hcop.pow_left g₀)
          exact (Nat.cast_le.mpr h1).trans (hDdivT t (Finset.mem_Icc.mpr ⟨by omega, htI.2⟩))
        · rw [ite_eq_right hcop]; exact hD_nn
      calc oddW g₀ N T ≤ ∑ _n ∈ oddNSet N, ∑ _t ∈ oddTSet T, D :=
            Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun t ht ↦ hterm n hn t ht
        _ = ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    calc oddW g₀ N T ≤ ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D := hW_le_NTD
      _ ≤ X ^ α₁ * (4 * X ^ α₂) * (C_div * X ^ δ) := by gcongr
      _ = 4 * C_div * (X ^ α₁ * X ^ α₂ * X ^ δ) := by ring
      _ = 4 * C_div * X ^ (α + δ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, hα_eq]
  exact ⟨hPV_nn, hPV_le, hW_lo, hW_ub⟩

private lemma odd_T_good_card_lower
    {g₀ N T M A₀ S₀ Y : ℕ}
    {X α₁ α₂ α γ δ C_div cM_lo cM_hi cMT_lo cMT_hi cNT_lo cPV : ℝ}
    (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀) (hN5 : 5 ≤ N) (hT16 : 16 ≤ T) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hA₀1 : 1 ≤ A₀) (hS₀10 : 10 ≤ S₀)
    (hS₀_le_Y : S₀ ≤ Y)
    (hX_pos : 0 < X) (hX1 : 1 ≤ X) (hα_eq : α = α₁ + α₂) (hγα : γ ≤ α)
    (hg₀_id : (g₀ : ℝ) * α₁ - 2 * α₂ = 1)
    (hC_div_pos : 0 < C_div) (hcM_lo_pos : 0 < cM_lo) (hcM_hi_pos : 0 < cM_hi)
    (hcMT_hi_pos : 0 < cMT_hi) (hcNT_lo_pos : 0 < cNT_lo)
    (hT_ge : X ^ α₂ ≤ (T : ℝ))
    (h2N_pow_le : ((2 * N : ℕ) : ℝ) ^ g₀ ≤ X ^ ((g₀ : ℝ) * α₁))
    (hS₀_le : (S₀ : ℝ) ≤ X ^ γ) (hS₀_ge : (1 / 2) * X ^ γ ≤ (S₀ : ℝ))
    (hXγ1 : (1 : ℝ) ≤ X ^ γ)
    (hY_le : (Y : ℝ) ≤ cM_hi * X ^ (α - γ))
    (hY_ge : (cM_lo / 8) * X ^ (α - γ) ≤ (Y : ℝ))
    (hMT_ge : cMT_lo * X ^ α ≤ (M : ℝ) / (210 * (T : ℝ) ^ 2))
    (hMT_le : (M : ℝ) / (210 * (T : ℝ) ^ 2) ≤ cMT_hi * X ^ α)
    (hNset_ub : ((oddNSet N).card : ℝ) ≤ X ^ α₁)
    (hTset_ub : ((oddTSet T).card : ℝ) ≤ 4 * X ^ α₂)
    (hNT_lb : cNT_lo * X ^ α ≤ ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ))
    (hNS_ratio : (N : ℝ) / 420 + (S₀ : ℝ) ≤ (21 / 17 : ℝ) * ((oddNSet N).card : ℝ))
    (hPV_nn : 0 ≤ oddPV N T A₀ (C_div * X ^ δ))
    (hPV_le : oddPV N T A₀ (C_div * X ^ δ) ≤ cPV * X ^ (α - α₁ / 4 + δ))
    (hW_lo : (3 / 4 : ℝ) * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) ≤
      oddW g₀ N T)
    (hW_ub : oddW g₀ N T ≤ 4 * C_div * X ^ (α + δ))
    (hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ C_div * X ^ δ)
    (hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ C_div * X ^ δ)
    (hDdivU : ∀ u ∈ Finset.Icc 1 ((2 * N) ^ g₀), (u.divisors.card : ℝ) ≤ C_div * X ^ δ)
    (h15 : 16 * C_div * X ^ (α + γ + δ) ≤ (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α))
    (h16 : cMT_hi * cPV * X ^ (2 * α - α₁ / 4 + δ + γ) ≤
      (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α))
    (h17 : 8 * C_div ^ 2 * (cMT_hi + 1) * X ^ (2 * α + 2 * δ - γ) ≤
      (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α))
    (h18 : 16 * C_div * (cMT_hi + cM_hi) * X ^ (2 * α + δ - γ) ≤
      (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α))
    (h19 : (64 / cM_lo ^ 2) * C_div ^ 2 * X ^ (α₁ + 1 - 2 * α + 2 * γ + 2 * δ) ≤
      (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α)) :
    ((1 / 8) * cMT_lo * cNT_lo) * X ^ (2 * α) ≤ ((oddTGood g₀ N T M).card : ℝ) := by
  let D : ℝ := C_div * X ^ δ
  let MT : ℝ := (M : ℝ) / (210 * (T : ℝ) ^ 2)
  have hD_nn : 0 ≤ D := by positivity
  have hMT_nn : 0 ≤ MT := by positivity
  have hraw := card_T_good_lower_bound (g₀ := g₀) (N := N) (T := T) (M := M)
    (A₀ := A₀) (S₀ := S₀) (Y := Y) (Dmax := D) (D_Ng := D)
    hg₀3 hg₀_odd (by omega) (by omega) hM1 hM_sq hA₀1 hS₀10 hS₀_le_Y
    hD_nn hD_nn hDdivT hDdivN hDdivU
  have hMT_NT_ge : cMT_lo * cNT_lo * X ^ (2 * α) ≤
      MT * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) := by
    calc cMT_lo * cNT_lo * X ^ (2 * α)
        = (cMT_lo * X ^ α) * (cNT_lo * X ^ α) := by
            rw [show (2 : ℝ) * α = α + α by ring, Real.rpow_add hX_pos]; ring
      _ ≤ MT * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) :=
            mul_le_mul hMT_ge hNT_lb (by positivity) (by positivity)
  have hmain_pos : (1 / 4 : ℝ) * (MT * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ))) ≤
      ((64 : ℝ) / 81 - (1 : ℝ) / 5) * MT * oddW g₀ N T -
      MT * (((N : ℝ) / 420 + (S₀ : ℝ)) * ((oddTSet T).card : ℝ) / 10) := by
    have h1 : (239 / 540 : ℝ) * (MT * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ))) ≤
        ((64 : ℝ) / 81 - (1 : ℝ) / 5) * MT * oddW g₀ N T := by
      have hm := mul_le_mul_of_nonneg_left hW_lo
        (by positivity : 0 ≤ ((64 : ℝ) / 81 - (1 : ℝ) / 5) * MT)
      linarith only [hm]
    have h2 : MT * (((N : ℝ) / 420 + (S₀ : ℝ)) * ((oddTSet T).card : ℝ) / 10) ≤
        (21 / 170 : ℝ) * (MT * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ))) := by
      have h3 := mul_le_mul_of_nonneg_right hNS_ratio (Nat.cast_nonneg (oddTSet T).card)
      have h4 := mul_le_mul_of_nonneg_left h3 hMT_nn
      linarith only [h4]
    have hnn : 0 ≤ MT * (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) :=
      mul_nonneg hMT_nn
        (mul_nonneg (Nat.cast_nonneg (oddNSet N).card) (Nat.cast_nonneg (oddTSet T).card))
    linarith only [h1, h2, hnn]
  have hMTS : MT / (S₀ : ℝ) ≤ 2 * cMT_hi * X ^ (α - γ) := by
    calc MT / (S₀ : ℝ)
        ≤ (cMT_hi * X ^ α) / ((1 / 2) * X ^ γ) :=
          div_le_div₀ (by positivity) hMT_le (by positivity) hS₀_ge
      _ = 2 * cMT_hi * (X ^ α / X ^ γ) := by ring
      _ = 2 * cMT_hi * X ^ (α - γ) := by rw [← Real.rpow_sub hX_pos]
  have herr1 : (1 + 3 * (S₀ : ℝ)) * oddW g₀ N T ≤
      (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α) := by
    have hS1 : 1 + 3 * (S₀ : ℝ) ≤ 4 * X ^ γ := by linarith only [hS₀_le, hXγ1]
    have hW_nn : 0 ≤ oddW g₀ N T := by
      unfold oddW
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have h1 : (1 + 3 * (S₀ : ℝ)) * oddW g₀ N T ≤ 16 * C_div * X ^ (α + γ + δ) := by
      calc (1 + 3 * (S₀ : ℝ)) * oddW g₀ N T
          ≤ (4 * X ^ γ) * (4 * C_div * X ^ (α + δ)) :=
            mul_le_mul hS1 hW_ub hW_nn (by positivity)
        _ = 16 * C_div * (X ^ (α + δ) * X ^ γ) := by ring
        _ = 16 * C_div * X ^ (α + γ + δ) := by rw [← Real.rpow_add hX_pos]; congr 2; ring
    exact h1.trans h15
  have herr2 : MT * ((S₀ : ℝ) * oddPV N T A₀ D) ≤
      (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α) := by
    have h1 : MT * ((S₀ : ℝ) * oddPV N T A₀ D) ≤
        cMT_hi * cPV * X ^ (2 * α - α₁ / 4 + δ + γ) := by
      calc MT * ((S₀ : ℝ) * oddPV N T A₀ D)
          ≤ (cMT_hi * X ^ α) * (X ^ γ * (cPV * X ^ (α - α₁ / 4 + δ))) :=
              mul_le_mul hMT_le (mul_le_mul hS₀_le hPV_le hPV_nn (by positivity))
                (by positivity) (by positivity)
        _ = cMT_hi * cPV * (X ^ α * X ^ (α - α₁ / 4 + δ) * X ^ γ) := by ring
        _ = cMT_hi * cPV * X ^ (2 * α - α₁ / 4 + δ + γ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 2; ring
    exact h1.trans h16
  have herr3 : ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D ^ 2 *
      (MT / (S₀ : ℝ) + 1) ≤ (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α) := by
    have h1le : (1 : ℝ) ≤ X ^ (α - γ) := Real.one_le_rpow hX1 (by linarith only [hγα])
    have h1 : ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D ^ 2 *
        (MT / (S₀ : ℝ) + 1) ≤
        8 * C_div ^ 2 * (cMT_hi + 1) * X ^ (2 * α + 2 * δ - γ) := by
      calc ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D ^ 2 * (MT / (S₀ : ℝ) + 1)
          ≤ X ^ α₁ * (4 * X ^ α₂) * (C_div * X ^ δ) ^ 2 *
              (2 * (cMT_hi + 1) * X ^ (α - γ)) := by
                have hsum : MT / (S₀ : ℝ) + 1 ≤ 2 * (cMT_hi + 1) * X ^ (α - γ) := by
                  linarith only [hMTS, h1le]
                gcongr
        _ = 8 * C_div ^ 2 * (cMT_hi + 1) *
              (X ^ α₁ * X ^ α₂ * (X ^ δ) ^ 2 * X ^ (α - γ)) := by ring
        _ = 8 * C_div ^ 2 * (cMT_hi + 1) * X ^ (2 * α + 2 * δ - γ) := by
              rw [← Real.rpow_natCast (X ^ δ) 2, ← Real.rpow_mul hX_pos.le,
                ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              congr 2; push_cast; linarith only [hα_eq]
    exact h1.trans h17
  have herr4 : 2 * ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D *
      (MT / (S₀ : ℝ) + (Y : ℝ)) ≤ (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α) := by
    have h1 : 2 * ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D *
        (MT / (S₀ : ℝ) + (Y : ℝ)) ≤
        16 * C_div * (cMT_hi + cM_hi) * X ^ (2 * α + δ - γ) := by
      calc 2 * ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D *
              (MT / (S₀ : ℝ) + (Y : ℝ))
          ≤ 2 * X ^ α₁ * (4 * X ^ α₂) * (C_div * X ^ δ) *
              (2 * (cMT_hi + cM_hi) * X ^ (α - γ)) := by
                have hsum : MT / (S₀ : ℝ) + (Y : ℝ) ≤
                    2 * (cMT_hi + cM_hi) * X ^ (α - γ) := by
                  have hpos : 0 < cM_hi * X ^ (α - γ) :=
                    mul_pos hcM_hi_pos (Real.rpow_pos_of_pos hX_pos (α - γ))
                  linarith only [hMTS, hY_le, hpos]
                gcongr
        _ = 16 * C_div * (cMT_hi + cM_hi) *
              (X ^ α₁ * X ^ α₂ * X ^ δ * X ^ (α - γ)) := by ring
        _ = 16 * C_div * (cMT_hi + cM_hi) * X ^ (2 * α + δ - γ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              congr 2; linarith only [hα_eq]
    exact h1.trans h18
  have herr5 : ((oddNSet N).card : ℝ) *
      (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) *
      D * D ≤ (1 / 40) * cMT_lo * cNT_lo * X ^ (2 * α) := by
    have hYT_ge : (cM_lo / 8) * X ^ (α + α₂ - γ) ≤ (Y : ℝ) * (T : ℝ) := by
      calc (cM_lo / 8) * X ^ (α + α₂ - γ)
          = ((cM_lo / 8) * X ^ (α - γ)) * X ^ α₂ := by
              rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; ring
        _ ≤ (Y : ℝ) * (T : ℝ) := mul_le_mul hY_ge hT_ge (by positivity) (by positivity)
    have hYTsq : (cM_lo / 8) ^ 2 * X ^ (2 * (α + α₂ - γ)) ≤ ((Y : ℝ) * (T : ℝ)) ^ 2 := by
      calc (cM_lo / 8) ^ 2 * X ^ (2 * (α + α₂ - γ))
          = ((cM_lo / 8) * X ^ (α + α₂ - γ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (X ^ _) 2, ← Real.rpow_mul hX_pos.le]
              congr 2; push_cast; ring
        _ ≤ ((Y : ℝ) * (T : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hYT_ge 2
    have hquot : ((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2 ≤
        (64 / cM_lo ^ 2) * X ^ (1 - 2 * α + 2 * γ) := by
      calc ((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2
          ≤ X ^ ((g₀ : ℝ) * α₁) / ((cM_lo / 8) ^ 2 * X ^ (2 * (α + α₂ - γ))) :=
            div_le_div₀ (by positivity) h2N_pow_le (by positivity) hYTsq
        _ = (64 / cM_lo ^ 2) * (X ^ ((g₀ : ℝ) * α₁) / X ^ (2 * (α + α₂ - γ))) := by ring
        _ = (64 / cM_lo ^ 2) * X ^ (1 - 2 * α + 2 * γ) := by
            rw [← Real.rpow_sub hX_pos]; congr 2; linarith only [hg₀_id]
    have h1 : ((oddNSet N).card : ℝ) *
        (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) *
        D * D ≤ (64 / cM_lo ^ 2) * C_div ^ 2 * X ^ (α₁ + 1 - 2 * α + 2 * γ + 2 * δ) := by
      calc ((oddNSet N).card : ℝ) *
              (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) * D * D
          ≤ X ^ α₁ * ((64 / cM_lo ^ 2) * X ^ (1 - 2 * α + 2 * γ)) *
              (C_div * X ^ δ) * (C_div * X ^ δ) := by gcongr
        _ = (64 / cM_lo ^ 2) * C_div ^ 2 *
              (X ^ α₁ * X ^ (1 - 2 * α + 2 * γ) * X ^ δ * X ^ δ) := by ring
        _ = (64 / cM_lo ^ 2) * C_div ^ 2 * X ^ (α₁ + 1 - 2 * α + 2 * γ + 2 * δ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              congr 2; ring
    exact h1.trans h19
  change ((64 : ℝ) / 81 - (1 : ℝ) / 5) * MT * oddW g₀ N T -
    (1 + 3 * (S₀ : ℝ)) * oddW g₀ N T -
    MT * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((oddTSet T).card : ℝ)) / 10 +
      (S₀ : ℝ) * oddPV N T A₀ D) -
    ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D ^ 2 * (MT / (S₀ : ℝ) + 1) -
    2 * ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) * D * (MT / (S₀ : ℝ) + (Y : ℝ)) -
    ((oddNSet N).card : ℝ) * (((2 * N : ℕ) : ℝ) ^ g₀ / ((Y : ℝ) * (T : ℝ)) ^ 2) *
      D * D ≤ ((oddTGood g₀ N T M).card : ℝ) at hraw
  have hdist : MT * ((((N : ℝ) / 420 + (S₀ : ℝ)) * ((oddTSet T).card : ℝ)) / 10 +
      (S₀ : ℝ) * oddPV N T A₀ D) =
      MT * (((N : ℝ) / 420 + (S₀ : ℝ)) * ((oddTSet T).card : ℝ) / 10) +
      MT * ((S₀ : ℝ) * oddPV N T A₀ D) := by ring
  linarith only [hraw, hdist, hmain_pos, hMT_NT_ge, herr1, herr2, herr3, herr4, herr5]

private lemma odd_image_card_lower
    {g₀ N T M : ℕ} {X α₁ α₂ α δ C_div cG : ℝ}
    (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀) (hT16 : 16 ≤ T) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hX_pos : 0 < X) (hα_eq : α = α₁ + α₂)
    (hC_div_pos : 0 < C_div) (hcG_pos : 0 < cG)
    (hNset_ub : ((oddNSet N).card : ℝ) ≤ X ^ α₁)
    (hTset_ub : ((oddTSet T).card : ℝ) ≤ 4 * X ^ α₂)
    (hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ C_div * X ^ δ)
    (hDdivK : ∀ K ∈ Finset.Icc 1 ((T + T / 8) ^ 2 * (2 * N) ^ g₀),
      (K.divisors.card : ℝ) ≤ C_div * X ^ δ)
    (hTgood_lb : cG * X ^ (2 * α) ≤ ((oddTGood g₀ N T M).card : ℝ)) :
    min (cG / (2 * C_div)) (cG ^ 2 / (64 * C_div)) * X ^ (2 * α - δ) ≤
      (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) := by
  let D : ℝ := C_div * X ^ δ
  have hD_pos : 0 < D := by positivity
  have hcs := sq_card_le_card_image_mul_card_diag (oddTGood g₀ N T M) (oddPhi g₀)
  have hdiag_le := card_diag_T_good_le (g₀ := g₀) (N := N) (T := T) (M := M) (D := D)
    hg₀3 hg₀_odd (by omega) hM1 hM_sq hD_pos.le hDdivN hDdivK
  change ((((oddTGood g₀ N T M ×ˢ oddTGood g₀ N T M).filter
      (fun p ↦ oddPhi g₀ p.1 = oddPhi g₀ p.2)).card : ℝ)) ≤
      ((oddTGood g₀ N T M).card : ℝ) * D +
        (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) ^ 2 * (2 * D) at hdiag_le
  let Off : ℝ := (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) ^ 2 * (2 * D)
  have hOff_le : Off ≤ 32 * C_div * X ^ (2 * α + δ) := by
    calc Off = (((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ)) ^ 2 * (2 * D) := rfl
      _ ≤ (X ^ α₁ * (4 * X ^ α₂)) ^ 2 * (2 * (C_div * X ^ δ)) := by gcongr
      _ = 32 * C_div * ((X ^ α₁ * X ^ α₂) ^ 2 * X ^ δ) := by ring
      _ = 32 * C_div * X ^ (2 * α + δ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_natCast (X ^ _) 2,
              ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
            congr 2; push_cast; linarith
  have hTgood_pos : 0 < ((oddTGood g₀ N T M).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hTgood_lb
  rcases le_or_gt Off (((oddTGood g₀ N T M).card : ℝ) * D) with hdom | hdom
  · have hD2 : (((oddTGood g₀ N T M ×ˢ oddTGood g₀ N T M).filter
        (fun p ↦ oddPhi g₀ p.1 = oddPhi g₀ p.2)).card : ℝ) ≤
        2 * ((oddTGood g₀ N T M).card : ℝ) * D := by linarith
    have hmul : ((oddTGood g₀ N T M).card : ℝ) ^ 2 ≤
        (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) *
          (2 * ((oddTGood g₀ N T M).card : ℝ) * D) :=
      hcs.trans (mul_le_mul_of_nonneg_left hD2 (Nat.cast_nonneg _))
    have hquot : ((oddTGood g₀ N T M).card : ℝ) / (2 * D) ≤
        (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have : ((oddTGood g₀ N T M).card : ℝ) * ((oddTGood g₀ N T M).card : ℝ) ≤
          ((((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) * (2 * D)) *
            ((oddTGood g₀ N T M).card : ℝ) := by
        linarith [sq ((oddTGood g₀ N T M).card : ℝ)]
      exact le_of_mul_le_mul_right this hTgood_pos
    calc min (cG / (2 * C_div)) (cG ^ 2 / (64 * C_div)) * X ^ (2 * α - δ)
        ≤ (cG / (2 * C_div)) * X ^ (2 * α - δ) := by gcongr; exact min_le_left _ _
      _ = (cG * X ^ (2 * α)) / (2 * D) := by rw [Real.rpow_sub hX_pos]; dsimp only [D]; ring
      _ ≤ ((oddTGood g₀ N T M).card : ℝ) / (2 * D) := by gcongr
      _ ≤ (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) := hquot
  · have hD2 : (((oddTGood g₀ N T M ×ˢ oddTGood g₀ N T M).filter
        (fun p ↦ oddPhi g₀ p.1 = oddPhi g₀ p.2)).card : ℝ) ≤
        64 * C_div * X ^ (2 * α + δ) := by linarith
    have hmul : ((oddTGood g₀ N T M).card : ℝ) ^ 2 ≤
        (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) *
          (64 * C_div * X ^ (2 * α + δ)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hD2 (Nat.cast_nonneg _))
    have hquot : ((oddTGood g₀ N T M).card : ℝ) ^ 2 / (64 * C_div * X ^ (2 * α + δ)) ≤
        (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hmul
    calc min (cG / (2 * C_div)) (cG ^ 2 / (64 * C_div)) * X ^ (2 * α - δ)
        ≤ (cG ^ 2 / (64 * C_div)) * X ^ (2 * α - δ) := by gcongr; exact min_le_right _ _
      _ = (cG * X ^ (2 * α)) ^ 2 / (64 * C_div * X ^ (2 * α + δ)) := by
            rw [mul_pow, ← Real.rpow_natCast (X ^ _) 2, ← Real.rpow_mul hX_pos.le]
            have hdiv_rpow : X ^ (2 * α * (2 : ℕ)) / X ^ (2 * α + δ) = X ^ (2 * α - δ) := by
              rw [← Real.rpow_sub hX_pos]; congr 1; push_cast; ring
            rw [← hdiv_rpow]; ring
      _ ≤ ((oddTGood g₀ N T M).card : ℝ) ^ 2 / (64 * C_div * X ^ (2 * α + δ)) := by gcongr
      _ ≤ (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) := hquot

private lemma odd_image_card_le_target
    {g₀ N T M : ℕ} {X α₁ α₂ c_d : ℝ}
    (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀) (hN5 : 5 ≤ N) (hM1 : 1 ≤ M)
    (hM_sq : 4 * M ^ 2 ≤ N ^ g₀) (hX_pos : 0 < X) (hX1 : 1 ≤ X)
    (hα₁_eq : α₁ = 3 / (2 * ((g₀ : ℝ) + 1)))
    (hg₀_id : (g₀ : ℝ) * α₁ - 2 * α₂ = 1)
    (hc_d_eq : c_d = (3 / 4) * (1 / 4 : ℝ) ^ g₀ / ((9 / 4 : ℝ) ^ 2)) (hc_d_pos : 0 < c_d)
    (hX_cd : 12 / c_d ≤ X) (h8 : 1 * X ^ ((1 : ℝ) / 2) ≤ (c_d / 2) * X ^ (1 : ℝ))
    (hN_ge : (1 / 4) * X ^ α₁ ≤ (N : ℝ)) (h2N_le : ((2 * N : ℕ) : ℝ) ≤ X ^ α₁)
    (hT_ge : X ^ α₂ ≤ (T : ℝ)) (hT_le : (T : ℝ) ≤ 2 * X ^ α₂) :
    ((oddTGood g₀ N T M).image (oddPhi g₀)).card ≤
      ({Δ : ℕ | (Δ : ℝ) ≤ 4 * X ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
        ∃ hΔ : Δ ≠ 0,
        let _ : NeZero Δ := ⟨hΔ⟩
        ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)),
          orderOf u = 2 * g₀}).ncard := by
  let Target := {Δ : ℕ | (Δ : ℝ) ≤ 4 * X ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
    ∃ hΔ : Δ ≠ 0,
    let _ : NeZero Δ := ⟨hΔ⟩
    ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)),
      orderOf u = 2 * g₀}
  have hTarget_fin : Target.Finite :=
    (Finset.Icc 0 ⌊4 * X⌋₊).finite_toSet.subset fun Δ hΔ ↦
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor hΔ.1⟩)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun d₀ ↦ 4 * d₀) (fun d₀ hd₀ ↦ ?_)
    (fun a _ b _ h ↦ by dsimp only at h; omega) hTarget_fin
  obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd₀)
  have hx_f := Finset.mem_filter.mp hxG
  have hn_m := (Finset.mem_product.mp (Finset.mem_product.mp hx_f.1).1).1
  have ht_m := (Finset.mem_product.mp (Finset.mem_product.mp hx_f.1).1).2
  have hm_m := (Finset.mem_product.mp hx_f.1).2
  have hn_f := Finset.mem_filter.mp hn_m
  have ht_f := Finset.mem_filter.mp ht_m
  have hnI := Finset.mem_Icc.mp hn_f.1
  have htI := Finset.mem_Icc.mp ht_f.1
  have hmI := Finset.mem_Icc.mp hm_m
  have hm_lt : x.2 ^ 2 < x.1.1 ^ g₀ := by
    have h1 : x.2 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hmI.2 2
    have h2 : N ^ g₀ ≤ x.1.1 ^ g₀ := Nat.pow_le_pow_left hnI.1 g₀
    have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
    omega
  have heq : x.2 ^ 2 + x.1.2 ^ 2 * oddPhi g₀ x = x.1.1 ^ g₀ := by
    have hmul : x.1.2 ^ 2 * oddPhi g₀ x = x.1.1 ^ g₀ - x.2 ^ 2 :=
      Nat.mul_div_cancel' hx_f.2.2.2.1
    omega
  have hcop_mn : Nat.Coprime x.2 x.1.1 :=
    coprime_m_n_of_squarefree_quot (by omega) hx_f.2.1 hx_f.2.2.2.1 hx_f.2.2.2.2
  have hn4 : x.1.1 % 4 = 1 :=
    Nat.ModEq.of_dvd (by norm_num : 4 ∣ 420) (hn_f.2.2.trans (by norm_num : 1 = 1 % 420))
  have hm_even : Even x.2 :=
    even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 210) hx_f.2.2.1)
  have hφ_le_X : (oddPhi g₀ x : ℝ) ≤ X := by
    have h1 : (x.1.2 : ℝ) ^ 2 * (oddPhi g₀ x : ℝ) ≤ (x.1.1 : ℝ) ^ g₀ := by
      have : x.1.2 ^ 2 * oddPhi g₀ x ≤ x.1.1 ^ g₀ := by omega
      exact_mod_cast this
    have ht_ge : X ^ α₂ ≤ (x.1.2 : ℝ) := hT_ge.trans (by exact_mod_cast htI.1)
    have hn_le : (x.1.1 : ℝ) ≤ X ^ α₁ := (Nat.cast_le.mpr hnI.2).trans h2N_le
    have hnum : (x.1.1 : ℝ) ^ g₀ ≤ X ^ ((g₀ : ℝ) * α₁) := by
      calc (x.1.1 : ℝ) ^ g₀
          ≤ (X ^ α₁) ^ g₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le g₀
        _ = X ^ ((g₀ : ℝ) * α₁) := by
              rw [← Real.rpow_natCast (X ^ α₁), ← Real.rpow_mul hX_pos.le]; congr 1; ring
    have hden : X ^ (2 * α₂) ≤ (x.1.2 : ℝ) ^ 2 := by
      calc X ^ (2 * α₂)
          = (X ^ α₂) ^ 2 := by
              rw [← Real.rpow_natCast (X ^ α₂) 2, ← Real.rpow_mul hX_pos.le]
              congr 1; push_cast; ring
        _ ≤ (x.1.2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge 2
    have hxt_pos : (0 : ℝ) < (x.1.2 : ℝ) := by exact_mod_cast (by omega : 0 < x.1.2)
    have hφ_div : (oddPhi g₀ x : ℝ) ≤ (x.1.1 : ℝ) ^ g₀ / (x.1.2 : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [h1])
    calc (oddPhi g₀ x : ℝ)
        ≤ (x.1.1 : ℝ) ^ g₀ / (x.1.2 : ℝ) ^ 2 := hφ_div
      _ ≤ X ^ ((g₀ : ℝ) * α₁) / X ^ (2 * α₂) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = X := by rw [← Real.rpow_sub hX_pos, hg₀_id, Real.rpow_one]
  have hφ_ge : c_d * X ≤ (oddPhi g₀ x : ℝ) := by
    have hsub : (3 / 4 : ℝ) * (N : ℝ) ^ g₀ ≤ ((x.1.1 ^ g₀ - x.2 ^ 2 : ℕ) : ℝ) := by
      have hm2 : 4 * x.2 ^ 2 ≤ N ^ g₀ := (Nat.mul_le_mul_left 4
        (Nat.pow_le_pow_left hmI.2 2)).trans hM_sq
      have hnN : N ^ g₀ ≤ x.1.1 ^ g₀ := Nat.pow_le_pow_left hnI.1 g₀
      have hnat : 3 * N ^ g₀ ≤ 4 * (x.1.1 ^ g₀ - x.2 ^ 2) := by omega
      have hR : 3 * (N : ℝ) ^ g₀ ≤ 4 * ((x.1.1 ^ g₀ - x.2 ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith only [hR]
    have hNpow : (1 / 4 : ℝ) ^ g₀ * X ^ ((g₀ : ℝ) * α₁) ≤ (N : ℝ) ^ g₀ := by
      calc (1 / 4 : ℝ) ^ g₀ * X ^ ((g₀ : ℝ) * α₁)
          = ((1 / 4) * X ^ α₁) ^ g₀ := by
              rw [mul_pow, ← Real.rpow_natCast (X ^ α₁), ← Real.rpow_mul hX_pos.le]
              congr 2; ring
        _ ≤ (N : ℝ) ^ g₀ := pow_le_pow_left₀ (by positivity) hN_ge g₀
    have ht_ub : (x.1.2 : ℝ) ≤ (9 / 4 : ℝ) * X ^ α₂ := by
      have h1 : (x.1.2 : ℝ) ≤ (9 / 8 : ℝ) * (T : ℝ) := by
        have hnat : 8 * (T + T / 8) ≤ 9 * T := by omega
        have hR : 8 * (x.1.2 : ℝ) ≤ 9 * (T : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left 8 htI.2).trans hnat
        linarith only [hR]
      linarith only [h1, hT_le]
    have ht2_ub : (x.1.2 : ℝ) ^ 2 ≤ (9 / 4 : ℝ) ^ 2 * X ^ (2 * α₂) := by
      calc (x.1.2 : ℝ) ^ 2
          ≤ ((9 / 4 : ℝ) * X ^ α₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht_ub 2
        _ = (9 / 4 : ℝ) ^ 2 * X ^ (2 * α₂) := by
              rw [mul_pow, ← Real.rpow_natCast (X ^ α₂) 2, ← Real.rpow_mul hX_pos.le]
              congr 2; push_cast; ring
    have hxt_pos : (0 : ℝ) < (x.1.2 : ℝ) := by exact_mod_cast (by omega : 0 < x.1.2)
    have hmul_eq : (x.1.2 : ℝ) ^ 2 * (oddPhi g₀ x : ℝ) =
        ((x.1.1 ^ g₀ - x.2 ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hx_f.2.2.2.1
    have hdiv_ge : ((x.1.1 ^ g₀ - x.2 ^ 2 : ℕ) : ℝ) / (x.1.2 : ℝ) ^ 2 =
        (oddPhi g₀ x : ℝ) := by
      rw [← hmul_eq, mul_div_cancel_left₀ _ (by positivity)]
    rw [← hdiv_ge]
    have hX_div : X ^ ((g₀ : ℝ) * α₁) / X ^ (2 * α₂) = X := by
      rw [← Real.rpow_sub hX_pos, hg₀_id, Real.rpow_one]
    calc c_d * X
        = ((3 / 4) * ((1 / 4 : ℝ) ^ g₀ * X ^ ((g₀ : ℝ) * α₁))) /
            ((9 / 4 : ℝ) ^ 2 * X ^ (2 * α₂)) := by
            conv_lhs => rw [hc_d_eq, ← hX_div]
            ring
      _ ≤ ((x.1.1 ^ g₀ - x.2 ^ 2 : ℕ) : ℝ) / (x.1.2 : ℝ) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith only [hsub, hNpow]) (by positivity) ht2_ub
  have hφ5 : 5 ≤ oddPhi g₀ x := by
    have h12 : (12 : ℝ) ≤ c_d * X := by
      have h := (div_le_iff₀ hc_d_pos).mp hX_cd; linarith only [h]
    have : (5 : ℝ) ≤ (oddPhi g₀ x : ℝ) := by linarith only [h12, hφ_ge]
    exact_mod_cast this
  have hnd₀ : x.1.1 ^ (g₀ / 3) < oddPhi g₀ x := by
    have hg1_pos : (0 : ℝ) < (g₀ : ℝ) + 1 := by
      have : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast (by omega : 0 < g₀)
      linarith only [this]
    have hle_exp : ((g₀ / 3 : ℕ) : ℝ) * α₁ ≤ 1 / 2 := by
      have hg3 : ((g₀ / 3 : ℕ) : ℝ) ≤ (g₀ : ℝ) / 3 := by
        have : 3 * (g₀ / 3) ≤ g₀ := by omega
        have hR : 3 * ((g₀ / 3 : ℕ) : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast this
        linarith only [hR]
      rw [hα₁_eq]
      calc ((g₀ / 3 : ℕ) : ℝ) * (3 / (2 * ((g₀ : ℝ) + 1)))
          ≤ ((g₀ : ℝ) / 3) * (3 / (2 * ((g₀ : ℝ) + 1))) := by gcongr
        _ = (g₀ : ℝ) / (2 * ((g₀ : ℝ) + 1)) := by field_simp
        _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hg1_pos]
    have hpow_le : ((x.1.1 ^ (g₀ / 3) : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
      have hn_le : (x.1.1 : ℝ) ≤ X ^ α₁ := (Nat.cast_le.mpr hnI.2).trans h2N_le
      calc ((x.1.1 ^ (g₀ / 3) : ℕ) : ℝ)
          = (x.1.1 : ℝ) ^ (g₀ / 3) := by push_cast; rfl
        _ ≤ (X ^ α₁) ^ (g₀ / 3) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le _
        _ = X ^ (((g₀ / 3 : ℕ) : ℝ) * α₁) := by
              rw [← Real.rpow_natCast (X ^ α₁), ← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hle_exp
    have hXhalf_lt : X ^ ((1 : ℝ) / 2) < c_d * X := by
      have h1 : X ^ ((1 : ℝ) / 2) ≤ (c_d / 2) * X := by simpa [Real.rpow_one] using h8
      have hpos : 0 < c_d * X := mul_pos hc_d_pos hX_pos
      linarith only [h1, hpos]
    exact_mod_cast lt_of_le_of_lt hpow_le (lt_of_lt_of_le hXhalf_lt hφ_ge)
  obtain ⟨hfund, hΔ, hu⟩ := exists_orderOf_eq_case2 hg₀3 hg₀_odd (by omega) hn4 hm_even
    hcop_mn (by omega) hx_f.2.2.2.2 hφ5 hnd₀ heq
  exact ⟨by push_cast; linarith only [hφ_le_X], hfund, hΔ, hu⟩

private lemma odd_div_and_set_bounds
    {g₀ N T S₀ : ℕ} {X α₁ α₂ α γ δ δ_div C_div : ℝ}
    (hN5 : 5 ≤ N) (hT16 : 16 ≤ T) (hX16 : 16 ≤ X)
    (hα₁_pos : 0 < α₁) (hα₁_lt_one : α₁ < 1)
    (hα₂_pos : 0 < α₂) (hα₂_lt_q : α₂ < 1 / 4)
    (hα_eq : α = α₁ + α₂) (hg₀_id : (g₀ : ℝ) * α₁ - 2 * α₂ = 1)
    (hC_div_pos : 0 < C_div) (hδ_div_pos : 0 < δ_div) (h3δ_div_le : 3 * δ_div ≤ δ)
    (hdiv_raw : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ_div)
    (hN_le : (N : ℝ) ≤ (1 / 2) * X ^ α₁) (hN_ge : (1 / 4) * X ^ α₁ ≤ (N : ℝ))
    (h2N_le : ((2 * N : ℕ) : ℝ) ≤ X ^ α₁)
    (hT2_le : ((T + T / 8 : ℕ) : ℝ) ≤ 4 * X ^ α₂)
    (hT8_ge : (1 / 16) * X ^ α₂ ≤ ((T / 8 : ℕ) : ℝ))
    (hS₀_le : (S₀ : ℝ) ≤ X ^ γ)
    (h1 : 20 ≤ X ^ α₁) (h9 : 1 * X ^ (α₁ / 2) ≤ 1 / (160 * 420 : ℝ) * X ^ α₁)
    (h10 : 1 * X ^ (α₂ / 2) ≤ 1 / (80 * 210 * 16 : ℝ) * X ^ α₂)
    (h11 : 1 * X ^ γ ≤ 1 / (80 * 420 : ℝ) * X ^ α₁)
    (h12 : 1 * X ^ γ ≤ 1 / (80 * 210 * 16 : ℝ) * X ^ α₂) :
    ((2 * N : ℕ) : ℝ) ^ g₀ ≤ X ^ ((g₀ : ℝ) * α₁) ∧
    (∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ C_div * X ^ δ) ∧
    (∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ C_div * X ^ δ) ∧
    (∀ u ∈ Finset.Icc 1 ((2 * N) ^ g₀), (u.divisors.card : ℝ) ≤ C_div * X ^ δ) ∧
    (∀ K ∈ Finset.Icc 1 ((T + T / 8) ^ 2 * (2 * N) ^ g₀),
      (K.divisors.card : ℝ) ≤ C_div * X ^ δ) ∧
    ((oddNSet N).card : ℝ) ≤ X ^ α₁ ∧
    ((oddTSet T).card : ℝ) ≤ 4 * X ^ α₂ ∧
    ((1 / 4000 : ℝ) * (1 / 8000)) * X ^ α ≤
      ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) ∧
    (N : ℝ) / 420 + (S₀ : ℝ) ≤ (21 / 17 : ℝ) * ((oddNSet N).card : ℝ) ∧
    ((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ) ≤ (21 / 17 : ℝ) * ((oddTSet T).card : ℝ) := by
  have hX_pos : 0 < X := by linarith only [hX16]
  have hX1 : 1 ≤ X := by linarith only [hX16]
  have hX2_ge : 16 * X ≤ X ^ 2 := by nlinarith only [hX16]
  have hX3_ge : 16 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX16, hX2_ge]
  have hdiv_all : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ X ^ 3 →
      (k.divisors.card : ℝ) ≤ C_div * X ^ δ := by
    intro k hk1 hkX
    calc (k.divisors.card : ℝ)
        ≤ C_div * (k : ℝ) ^ δ_div := hdiv_raw k hk1
      _ ≤ C_div * (X ^ 3) ^ δ_div := by gcongr
      _ = C_div * X ^ (3 * δ_div) := by
            rw [← Real.rpow_natCast X 3, ← Real.rpow_mul hX_pos.le]; push_cast; ring_nf
      _ ≤ C_div * X ^ δ := by gcongr
  have h2N_pow_le : ((2 * N : ℕ) : ℝ) ^ g₀ ≤ X ^ ((g₀ : ℝ) * α₁) := by
    calc ((2 * N : ℕ) : ℝ) ^ g₀
        ≤ (X ^ α₁) ^ g₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) h2N_le g₀
      _ = X ^ ((g₀ : ℝ) * α₁) := by
            rw [← Real.rpow_natCast (X ^ α₁), ← Real.rpow_mul hX_pos.le]; congr 1; ring
  have hg₀α₁_le : (g₀ : ℝ) * α₁ ≤ 2 := by linarith only [hg₀_id, hα₂_lt_q]
  have hDdivT : ∀ t ∈ Finset.Icc 1 (T + T / 8), (t.divisors.card : ℝ) ≤ C_div * X ^ δ := by
    intro t ht
    have htI := Finset.mem_Icc.mp ht
    refine hdiv_all t htI.1 ?_
    have htR : (t : ℝ) ≤ 4 * X ^ α₂ := (Nat.cast_le.mpr htI.2).trans hT2_le
    have hXα₂ : X ^ α₂ ≤ X := by
      have h1' : α₂ ≤ 1 := by linarith only [hα₂_lt_q]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 h1'
    linarith only [htR, hXα₂, hX2_ge, hX3_ge, hX16]
  have hDdivN : ∀ n ∈ Finset.Icc 1 (2 * N), (n.divisors.card : ℝ) ≤ C_div * X ^ δ := by
    intro n hn
    have hnI := Finset.mem_Icc.mp hn
    refine hdiv_all n hnI.1 ?_
    have hnR : (n : ℝ) ≤ X ^ α₁ := (Nat.cast_le.mpr hnI.2).trans h2N_le
    have hXα₁ : X ^ α₁ ≤ X := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 hα₁_lt_one.le
    linarith only [hnR, hXα₁, hX2_ge, hX3_ge, hX16]
  have hDdivU : ∀ u ∈ Finset.Icc 1 ((2 * N) ^ g₀),
      (u.divisors.card : ℝ) ≤ C_div * X ^ δ := by
    intro u hu
    have huI := Finset.mem_Icc.mp hu
    refine hdiv_all u huI.1 ?_
    have huR : (u : ℝ) ≤ X ^ ((g₀ : ℝ) * α₁) := by
      have h1' : (u : ℝ) ≤ (((2 * N) ^ g₀ : ℕ) : ℝ) := by exact_mod_cast huI.2
      rw [Nat.cast_pow] at h1'; exact h1'.trans h2N_pow_le
    have hX2 : X ^ ((g₀ : ℝ) * α₁) ≤ X ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast X 3]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith only [hg₀α₁_le])
    exact huR.trans hX2
  have hDdivK : ∀ K ∈ Finset.Icc 1 ((T + T / 8) ^ 2 * (2 * N) ^ g₀),
      (K.divisors.card : ℝ) ≤ C_div * X ^ δ := by
    intro K hK
    have hKI := Finset.mem_Icc.mp hK
    refine hdiv_all K hKI.1 ?_
    have hKR : (K : ℝ) ≤ ((T + T / 8 : ℕ) : ℝ) ^ 2 * ((2 * N : ℕ) : ℝ) ^ g₀ := by
      exact_mod_cast hKI.2
    have hTsq : ((T + T / 8 : ℕ) : ℝ) ^ 2 ≤ 16 * X ^ (2 * α₂) := by
      calc ((T + T / 8 : ℕ) : ℝ) ^ 2
          ≤ (4 * X ^ α₂) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT2_le 2
        _ = 16 * (X ^ α₂) ^ 2 := by ring
        _ = 16 * X ^ (2 * α₂) := by
              rw [← Real.rpow_natCast (X ^ α₂) 2, ← Real.rpow_mul hX_pos.le]
              congr 2; push_cast; ring
    have hprod : ((T + T / 8 : ℕ) : ℝ) ^ 2 * ((2 * N : ℕ) : ℝ) ^ g₀ ≤
        16 * X ^ (2 * α₂ + (g₀ : ℝ) * α₁) := by
      calc ((T + T / 8 : ℕ) : ℝ) ^ 2 * ((2 * N : ℕ) : ℝ) ^ g₀
          ≤ (16 * X ^ (2 * α₂)) * X ^ ((g₀ : ℝ) * α₁) :=
            mul_le_mul hTsq h2N_pow_le (by positivity) (by positivity)
        _ = 16 * X ^ (2 * α₂ + (g₀ : ℝ) * α₁) := by
              rw [mul_assoc, ← Real.rpow_add hX_pos]
    have hX2 : X ^ (2 * α₂ + (g₀ : ℝ) * α₁) ≤ X ^ 2 := by
      rw [← Real.rpow_natCast X 2]
      refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
      norm_num; linarith only [hg₀_id, hα₂_lt_q]
    linarith only [hKR, hprod, hX2, hX3_ge]
  have hNset_ub : ((oddNSet N).card : ℝ) ≤ X ^ α₁ := by
    have h1' : (oddNSet N).card ≤ (Finset.Icc N (2 * N)).card := Finset.card_filter_le _ _
    have h2' : (Finset.Icc N (2 * N)).card = N + 1 := by rw [Nat.card_Icc]; omega
    have h3' : ((oddNSet N).card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (h2' ▸ h1')
    linarith only [h3', hN_le, h1]
  have hTset_ub : ((oddTSet T).card : ℝ) ≤ 4 * X ^ α₂ := by
    have h1' : (oddTSet T).card ≤ (Finset.Icc T (T + T / 8)).card := Finset.card_filter_le _ _
    have h2' : (Finset.Icc T (T + T / 8)).card ≤ T + T / 8 := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr (h1'.trans h2')).trans hT2_le
  have hNset_lb_raw : (85 / 100 : ℝ) * ((N : ℝ) / 420) ≤ ((oddNSet N).card : ℝ) := by
    have hlow := card_squarefree_Icc_modEq_lower (L := N) (R := 2 * N) (by omega) (Or.inl rfl)
    rw [show 2 * N - N = N by omega] at hlow
    have hsqrt : Real.sqrt ((2 * N : ℕ) : ℝ) ≤ X ^ (α₁ / 2) := by
      rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast (X ^ (α₁ / 2)) 2,
        ← Real.rpow_mul hX_pos.le]
      simpa [show (α₁ / 2) * (2 : ℕ) = α₁ by push_cast; ring] using h2N_le
    have hsqrt_le : Real.sqrt ((2 * N : ℕ) : ℝ) ≤ (1 / (160 * 420)) * X ^ α₁ := by
      linarith only [hsqrt, h9]
    have h1_le : (1 : ℝ) ≤ (1 / (160 * 420)) * X ^ α₁ := by
      have hXα1 : (1 : ℝ) ≤ X ^ (α₁ / 2) := Real.one_le_rpow hX1 (by positivity)
      linarith only [hXα1, h9]
    push_cast at hlow hsqrt_le; unfold oddNSet; linarith only [hlow, hsqrt_le, h1_le, hN_ge]
  have hTset_lb_raw : (85 / 100 : ℝ) * (((T / 8 : ℕ) : ℝ) / 210) ≤
      ((oddTSet T).card : ℝ) := by
    have hlow := card_squarefree_Icc_modEq_lower (L := T) (R := T + T / 8)
      (by omega) (Or.inr rfl)
    rw [show T + T / 8 - T = T / 8 by omega] at hlow
    have hsqrt : Real.sqrt ((T + T / 8 : ℕ) : ℝ) ≤ 2 * X ^ (α₂ / 2) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc ((T + T / 8 : ℕ) : ℝ) ≤ 4 * X ^ α₂ := hT2_le
        _ = (2 * X ^ (α₂ / 2)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (X ^ (α₂ / 2)) 2, ← Real.rpow_mul hX_pos.le,
                show (α₂ / 2) * (2 : ℕ) = α₂ by push_cast; ring]; ring
    have hsqrt_le : Real.sqrt ((T + T / 8 : ℕ) : ℝ) ≤
        (2 / (80 * 210 * 16)) * X ^ α₂ := by linarith only [hsqrt, h10]
    have h1_le : (1 : ℝ) ≤ (1 / (80 * 210 * 16)) * X ^ α₂ := by
      have hXα2 : (1 : ℝ) ≤ X ^ (α₂ / 2) := Real.one_le_rpow hX1 (by positivity)
      linarith only [hXα2, h10]
    push_cast at hlow hsqrt_le; unfold oddTSet; linarith only [hlow, hsqrt_le, h1_le, hT8_ge]
  have hNset_lb : (1 / 4000 : ℝ) * X ^ α₁ ≤ ((oddNSet N).card : ℝ) := by
    linarith only [hNset_lb_raw, hN_ge]
  have hTset_lb : (1 / 8000 : ℝ) * X ^ α₂ ≤ ((oddTSet T).card : ℝ) := by
    linarith only [hTset_lb_raw, hT8_ge]
  have hNT_lb : ((1 / 4000 : ℝ) * (1 / 8000)) * X ^ α ≤
      ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) := by
    calc ((1 / 4000 : ℝ) * (1 / 8000)) * X ^ α
        = ((1 / 4000) * X ^ α₁) * ((1 / 8000) * X ^ α₂) := by
            rw [hα_eq, Real.rpow_add hX_pos]; ring
      _ ≤ ((oddNSet N).card : ℝ) * ((oddTSet T).card : ℝ) :=
            mul_le_mul hNset_lb hTset_lb (by positivity) (by positivity)
  have hNS_ratio : (N : ℝ) / 420 + (S₀ : ℝ) ≤
      (21 / 17 : ℝ) * ((oddNSet N).card : ℝ) := by
    have hS_le : (S₀ : ℝ) ≤ (1 / 20) * ((N : ℝ) / 420) := by
      linarith only [hS₀_le, h11, hN_ge]
    linarith only [hS_le, hNset_lb_raw]
  have hTS_ratio : ((T / 8 : ℕ) : ℝ) / 210 + (S₀ : ℝ) ≤
      (21 / 17 : ℝ) * ((oddTSet T).card : ℝ) := by
    have hS_le : (S₀ : ℝ) ≤ (1 / 20) * (((T / 8 : ℕ) : ℝ) / 210) := by
      linarith only [hS₀_le, h12, hT8_ge]
    linarith only [hS_le, hTset_lb_raw]
  exact ⟨h2N_pow_le, hDdivT, hDdivN, hDdivU, hDdivK, hNset_ub, hTset_ub, hNT_lb,
    hNS_ratio, hTS_ratio⟩

/-- **Soundararajan lower bound, Case 2 (`g = 2 * g₀`, `g₀ ≥ 3` odd)**:
for every odd `g₀ ≥ 3` and every `ε > 0`, there exist `c > 0` and `B ≥ 1` such that for all
`x ≥ B`, `c * x ^ (1 / 2 + 3 / (2 * g₀ + 2) - ε) ≤ N_{2 * g₀}^{ord}(x)`. -/
theorem soundararajan_case_twice_odd {g₀ : ℕ} (hg₀3 : 3 ≤ g₀) (hg₀_odd : Odd g₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
      c * x ^ ((1 : ℝ) / 2 + 3 / ((2 * (g₀ : ℝ)) + 2) - ε) ≤
        ({Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
          ∃ hΔ : Δ ≠ 0,
          let _ : NeZero Δ := ⟨hΔ⟩
          ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)),
            orderOf u = 2 * g₀}.ncard : ℝ) := by
  classical
  have hg₀_pos : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast (by omega : 0 < g₀)
  have hg₀3R : (3 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀3
  have hg1_pos : (0 : ℝ) < (g₀ : ℝ) + 1 := by linarith only [hg₀_pos]
  let α₁ : ℝ := 3 / (2 * ((g₀ : ℝ) + 1))
  let α₂ : ℝ := ((g₀ : ℝ) - 2) / (4 * ((g₀ : ℝ) + 1))
  let α : ℝ := α₁ + α₂
  have hα_eq : α = α₁ + α₂ := rfl
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₂_pos : 0 < α₂ := div_pos (by linarith only [hg₀3R]) (by positivity)
  have hα_pos : 0 < α := add_pos hα₁_pos hα₂_pos
  have hα₁_lt_one : α₁ < 1 := by
    dsimp only [α₁]; rw [div_lt_one (by positivity)]; linarith only [hg₀3R]
  have hα₂_lt_quarter : α₂ < 1 / 4 := by
    dsimp only [α₂]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hg₀3R]
  have h2α_eq : 2 * α = (1 : ℝ) / 2 + 3 / ((2 * (g₀ : ℝ)) + 2) := by
    dsimp only [α, α₁, α₂]; field_simp; ring
  have hg₀_id : (g₀ : ℝ) * α₁ - 2 * α₂ = 1 := by
    dsimp only [α₁, α₂]; field_simp; ring
  have hMT_id : ((g₀ : ℝ) / 2) * α₁ - 2 * α₂ = α := by
    dsimp only [α, α₁, α₂]; field_simp; ring
  have hB3_id : 4 * α - α₁ - 1 = α₁ := by
    dsimp only [α, α₁, α₂]; field_simp; ring
  let β : ℝ := min α₁ α₂
  have hβ_pos : 0 < β := lt_min hα₁_pos hα₂_pos
  have hβ_le_α₁ : β ≤ α₁ := min_le_left _ _
  have hβ_le_α₂ : β ≤ α₂ := min_le_right _ _
  let γ : ℝ := β / 20
  have hγ_eq : γ = β / 20 := rfl
  let δ : ℝ := min (β / 100) (ε / 10)
  have hγ_pos : 0 < γ := by positivity
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_β : δ ≤ β / 100 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / 10 := min_le_right _ _
  let δ_div : ℝ := δ / (2 * (g₀ : ℝ) + 4)
  have hδ_div_pos : 0 < δ_div := div_pos hδ_pos (by linarith only [hg₀_pos])
  have h3δ_div_le : 3 * δ_div ≤ δ := by
    dsimp only [δ_div]
    rw [mul_div_assoc',
      div_le_iff₀ (by linarith only [hg₀_pos] : (0 : ℝ) < 2 * (g₀ : ℝ) + 4)]
    nlinarith only [hδ_pos, hg₀_pos]
  obtain ⟨C_div, hC_div_pos, hdiv_raw⟩ := nat_divisors_card_le_rpow hδ_div_pos
  let cM_lo : ℝ := (1 / 4) * (1 / 4) ^ ((g₀ : ℝ) / 2)
  let cM_hi : ℝ := (1 / 2) * (1 / 2) ^ ((g₀ : ℝ) / 2)
  let cMT_lo : ℝ := cM_lo / 840
  let cMT_hi : ℝ := cM_hi / 210
  let cNT_lo : ℝ := (1 / 4000) * (1 / 8000)
  let cG : ℝ := (1 / 8) * cMT_lo * cNT_lo
  let c_img : ℝ := min (cG / (2 * C_div)) (cG ^ 2 / (64 * C_div))
  let c : ℝ := c_img * (1 / 4 : ℝ) ^ (2 * α - δ)
  have hcM_lo_pos : 0 < cM_lo := by positivity
  have hcM_hi_pos : 0 < cM_hi := by positivity
  have hcMT_lo_pos : 0 < cMT_lo := by positivity
  have hcMT_hi_pos : 0 < cMT_hi := by positivity
  have hcNT_lo_pos : 0 < cNT_lo := by positivity
  have hcG_pos : 0 < cG := by positivity
  have hc_img_pos : 0 < c_img := lt_min (by positivity) (by positivity)
  have hc_pos : 0 < c := by positivity
  let cA_lo : ℝ := (1 / 2) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 4)
  let cPV : ℝ := 12 * C_div / cA_lo + 12
  let c_d : ℝ := (3 / 4) * (1 / 4 : ℝ) ^ g₀ / ((9 / 4 : ℝ) ^ 2)
  have hcA_lo_pos : 0 < cA_lo := by positivity
  have hcPV_pos : 0 < cPV := by positivity
  have hc_d_pos : 0 < c_d := by positivity
  have hev_X : ∀ᶠ X : ℝ in atTop,
      c_img * X ^ (2 * α - δ) ≤
        ({Δ : ℕ | (Δ : ℝ) ≤ 4 * X ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
          ∃ hΔ : Δ ≠ 0,
          let _ : NeZero Δ := ⟨hΔ⟩
          ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)),
            orderOf u = 2 * g₀}.ncard : ℝ) := by
    have hlog_ev : ∀ᶠ X : ℝ in atTop, 1 + Real.log X ≤ X ^ δ := by
      have ht := (isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        eventually_const_le_rpow (C := 2) hδ_pos,
        ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hX1 h2 hlt
      have hXp : 0 < X ^ δ := Real.rpow_pos_of_pos (by linarith only [hX1]) δ
      have hlog : Real.log X ≤ (1 / 2) * X ^ δ := by
        have := (div_lt_iff₀ hXp).mp hlt; linarith only [this]
      linarith only [h2, hlog]
    have hE1 := eventually_const_le_rpow (C := 20) hα₁_pos
    have hE2 := eventually_const_le_rpow (C := 20000) hα₂_pos
    have hE3 := eventually_const_le_rpow (C := 11) hγ_pos
    have hE4 := eventually_const_le_rpow (C := 1 / cM_lo)
      (by positivity : 0 < ((g₀ : ℝ) / 2) * α₁)
    have hE5 := eventually_const_le_rpow (C := 2 / cA_lo) (by positivity : 0 < α₁ / 4)
    have hE6 := eventually_const_le_rpow (C := 8 / cM_lo)
      (by linarith only [hα_eq, hβ_le_α₁, hα₂_pos, hγ_eq, hβ_pos] : 0 < α - γ)
    have hE7 := eventually_const_mul_rpow_le (C := 1) (c := cM_lo / 8) (a := γ) (b := α - γ)
      (by positivity) (by linarith only [hα_eq, hβ_le_α₁, hα₂_pos, hγ_eq, hβ_pos])
    have hE8 := eventually_const_mul_rpow_le (C := 1) (c := c_d / 2) (a := 1 / 2) (b := 1)
      (by positivity) (by norm_num)
    have hE9 := eventually_const_mul_rpow_le (C := 1) (c := 1 / (160 * 420 : ℝ))
      (a := α₁ / 2) (b := α₁) (by positivity) (by linarith only [hα₁_pos])
    have hE10 := eventually_const_mul_rpow_le (C := 1) (c := 1 / (80 * 210 * 16 : ℝ))
      (a := α₂ / 2) (b := α₂) (by positivity) (by linarith only [hα₂_pos])
    have hE11 := eventually_const_mul_rpow_le (C := 1) (c := 1 / (80 * 420 : ℝ))
      (a := γ) (b := α₁) (by positivity) (by linarith only [hγ_eq, hβ_le_α₁, hβ_pos])
    have hE12 := eventually_const_mul_rpow_le (C := 1) (c := 1 / (80 * 210 * 16 : ℝ))
      (a := γ) (b := α₂) (by positivity) (by linarith only [hγ_eq, hβ_le_α₂, hβ_pos])
    have hE13 := eventually_const_mul_rpow_le
      (C := 2 * cPV) (c := (1 / 24) * cNT_lo)
      (a := α - α₁ / 4 + δ + γ) (b := α) (by positivity)
      (by linarith only [hγ_eq, hδ_le_β, hβ_le_α₁, hβ_pos])
    have hE14 := eventually_const_mul_rpow_le
      (C := 8 * C_div) (c := (1 / 24) * cNT_lo)
      (a := α + δ - γ) (b := α) (by positivity) (by linarith only [hγ_eq, hδ_le_β, hβ_pos])
    have hE15 := eventually_const_mul_rpow_le
      (C := 16 * C_div) (c := (1 / 40) * cMT_lo * cNT_lo)
      (a := α + γ + δ) (b := 2 * α) (by positivity)
      (by linarith only [hα_eq, hγ_eq, hδ_le_β, hβ_le_α₁, hα₂_pos, hβ_pos])
    have hE16 := eventually_const_mul_rpow_le
      (C := cMT_hi * cPV) (c := (1 / 40) * cMT_lo * cNT_lo)
      (a := 2 * α - α₁ / 4 + δ + γ) (b := 2 * α) (by positivity)
      (by linarith only [hγ_eq, hδ_le_β, hβ_le_α₁, hβ_pos])
    have hE17 := eventually_const_mul_rpow_le
      (C := 8 * C_div ^ 2 * (cMT_hi + 1)) (c := (1 / 40) * cMT_lo * cNT_lo)
      (a := 2 * α + 2 * δ - γ) (b := 2 * α) (by positivity)
      (by linarith only [hγ_eq, hδ_le_β, hβ_pos])
    have hE18 := eventually_const_mul_rpow_le
      (C := 16 * C_div * (cMT_hi + cM_hi)) (c := (1 / 40) * cMT_lo * cNT_lo)
      (a := 2 * α + δ - γ) (b := 2 * α) (by positivity)
      (by linarith only [hγ_eq, hδ_le_β, hβ_pos])
    have hE19 := eventually_const_mul_rpow_le
      (C := (64 / cM_lo ^ 2) * C_div ^ 2) (c := (1 / 40) * cMT_lo * cNT_lo)
      (a := α₁ + 1 - 2 * α + 2 * γ + 2 * δ) (b := 2 * α) (by positivity)
      (by linarith only [hB3_id, hγ_eq, hδ_le_β, hβ_le_α₁, hβ_pos])
    filter_upwards [eventually_ge_atTop (max 16 (12 / c_d)), hlog_ev,
      hE1, hE2, hE3, hE4, hE5, hE6, hE7, hE8, hE9, hE10, hE11, hE12,
      hE13, hE14, hE15, hE16, hE17, hE18, hE19] with
      X hX_big hlog h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
    have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX_big
    have hX_cd : 12 / c_d ≤ X := le_trans (le_max_right _ _) hX_big
    have hX_pos : 0 < X := by linarith only [hX16]
    have hX1 : 1 ≤ X := by linarith only [hX16]
    let N : ℕ := ⌊(1 / 2 : ℝ) * X ^ α₁⌋₊
    let T : ℕ := ⌈X ^ α₂⌉₊
    let M : ℕ := ⌊(1 / 2 : ℝ) * (N : ℝ) ^ ((g₀ : ℝ) / 2)⌋₊
    let A₀ : ℕ := ⌊((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌋₊
    let S₀ : ℕ := ⌊X ^ γ⌋₊
    let Y : ℕ := ⌊(M : ℝ) / ((T : ℝ) ^ 2 * X ^ γ)⌋₊
    have hN_le : (N : ℝ) ≤ (1 / 2) * X ^ α₁ := Nat.floor_le (by positivity)
    have hN_ge : (1 / 4) * X ^ α₁ ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one ((1 / 2 : ℝ) * X ^ α₁); linarith only [this, h1]
    have hN5 : 5 ≤ N := by
      have : (5 : ℝ) ≤ (N : ℝ) := by linarith only [hN_ge, h1]
      exact_mod_cast this
    have h2N_le : ((2 * N : ℕ) : ℝ) ≤ X ^ α₁ := by push_cast; linarith only [hN_le]
    have h2N_ge : (1 / 2) * X ^ α₁ ≤ ((2 * N : ℕ) : ℝ) := by
      push_cast; linarith only [hN_ge]
    have hT_ge : X ^ α₂ ≤ (T : ℝ) := Nat.le_ceil _
    have hT_le : (T : ℝ) ≤ 2 * X ^ α₂ := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ X ^ α₂)
      linarith only [this, h2]
    have hT16 : 16 ≤ T := by
      have : (16 : ℝ) ≤ (T : ℝ) := by linarith only [hT_ge, h2]
      exact_mod_cast this
    have hT2_le : ((T + T / 8 : ℕ) : ℝ) ≤ 4 * X ^ α₂ := by
      have : T + T / 8 ≤ 2 * T := by omega
      have hR : ((T + T / 8 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast this
      linarith only [hR, hT_le]
    have hT8_ge : (1 / 16) * X ^ α₂ ≤ ((T / 8 : ℕ) : ℝ) := by
      have hdiv : T < (T / 8 + 1) * 8 := by omega
      have hR : (T : ℝ) < (((T / 8 : ℕ) : ℝ) + 1) * 8 := by exact_mod_cast hdiv
      linarith only [hR, hT_ge, h2]
    have hM_le_N : (M : ℝ) ≤ (1 / 2) * (N : ℝ) ^ ((g₀ : ℝ) / 2) :=
      Nat.floor_le (by positivity)
    have hM_sq : 4 * M ^ 2 ≤ N ^ g₀ := by
      have hR : 4 * (M : ℝ) ^ 2 ≤ (N : ℝ) ^ g₀ := by
        have h1' := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_N 2
        have h2' : ((N : ℝ) ^ ((g₀ : ℝ) / 2)) ^ 2 = (N : ℝ) ^ g₀ := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N),
            ← Real.rpow_natCast (N : ℝ)]
          congr 1; push_cast; ring
        have h3' : ((1 / 2 : ℝ) * (N : ℝ) ^ ((g₀ : ℝ) / 2)) ^ 2 =
            (1 / 4) * ((N : ℝ) ^ ((g₀ : ℝ) / 2)) ^ 2 := by ring
        linarith only [h1', h2', h3']
      exact_mod_cast hR
    have hN_pow_ge : (1 / 4 : ℝ) ^ ((g₀ : ℝ) / 2) * X ^ (((g₀ : ℝ) / 2) * α₁) ≤
        (N : ℝ) ^ ((g₀ : ℝ) / 2) := by
      calc (1 / 4 : ℝ) ^ ((g₀ : ℝ) / 2) * X ^ (((g₀ : ℝ) / 2) * α₁)
          = ((1 / 4 : ℝ) * X ^ α₁) ^ ((g₀ : ℝ) / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX_pos.le]
              congr 2; ring
        _ ≤ (N : ℝ) ^ ((g₀ : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hN_ge (by positivity)
    have hN_pow_le : (N : ℝ) ^ ((g₀ : ℝ) / 2) ≤
        (1 / 2 : ℝ) ^ ((g₀ : ℝ) / 2) * X ^ (((g₀ : ℝ) / 2) * α₁) := by
      calc (N : ℝ) ^ ((g₀ : ℝ) / 2)
          ≤ ((1 / 2 : ℝ) * X ^ α₁) ^ ((g₀ : ℝ) / 2) :=
              Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity)
        _ = (1 / 2 : ℝ) ^ ((g₀ : ℝ) / 2) * X ^ (((g₀ : ℝ) / 2) * α₁) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX_pos.le]
              congr 2; ring
    have hcM_lo_eq : cM_lo = (1 / 4) * (1 / 4 : ℝ) ^ ((g₀ : ℝ) / 2) := rfl
    have hcM_hi_eq : cM_hi = (1 / 2) * (1 / 2 : ℝ) ^ ((g₀ : ℝ) / 2) := rfl
    have hM_le : (M : ℝ) ≤ cM_hi * X ^ (((g₀ : ℝ) / 2) * α₁) := by
      rw [hcM_hi_eq]; linarith only [hM_le_N, hN_pow_le]
    have hM_ge : cM_lo * X ^ (((g₀ : ℝ) / 2) * α₁) ≤ (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * (N : ℝ) ^ ((g₀ : ℝ) / 2))
      have h1' : 1 ≤ cM_lo * X ^ (((g₀ : ℝ) / 2) * α₁) := by
        have := mul_le_mul_of_nonneg_left h4 hcM_lo_pos.le
        rwa [mul_one_div_cancel hcM_lo_pos.ne'] at this
      rw [hcM_lo_eq] at h1' ⊢; linarith only [hlt, h1', hN_pow_ge]
    have hM1 : 1 ≤ M := by
      have h1' : (1 : ℝ) ≤ (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left h4 hcM_lo_pos.le
        rw [mul_one_div_cancel hcM_lo_pos.ne'] at this; linarith only [this, hM_ge]
      exact_mod_cast h1'
    have hX_pow_MT : X ^ (((g₀ : ℝ) / 2) * α₁) / (X ^ α₂) ^ 2 = X ^ α := by
      rw [← Real.rpow_natCast (X ^ α₂), ← Real.rpow_mul hX_pos.le, ← Real.rpow_sub hX_pos]
      congr 1; push_cast; linarith only [hMT_id]
    have hMT_ge : cMT_lo * X ^ α ≤ (M : ℝ) / (210 * (T : ℝ) ^ 2) := by
      have hTsq : (T : ℝ) ^ 2 ≤ 4 * (X ^ α₂) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le 2
        linarith only [this]
      calc cMT_lo * X ^ α
          = (cM_lo * X ^ (((g₀ : ℝ) / 2) * α₁)) / (210 * (4 * (X ^ α₂) ^ 2)) := by
              rw [← hX_pow_MT]; dsimp only [cMT_lo]; ring
        _ ≤ (M : ℝ) / (210 * (T : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) hM_ge (by positivity) (by linarith only [hTsq])
    have hMT_le : (M : ℝ) / (210 * (T : ℝ) ^ 2) ≤ cMT_hi * X ^ α := by
      have hTsq : (X ^ α₂) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hT_ge 2
      calc (M : ℝ) / (210 * (T : ℝ) ^ 2)
          ≤ (cM_hi * X ^ (((g₀ : ℝ) / 2) * α₁)) / (210 * (X ^ α₂) ^ 2) :=
              div_le_div₀ (by positivity) hM_le (by positivity) (by linarith only [hTsq])
        _ = cMT_hi * X ^ α := by rw [← hX_pow_MT]; dsimp only [cMT_hi]; ring
    have hA₀_le : (A₀ : ℝ) ≤ X ^ (α₁ / 4) := by
      have h1' : (A₀ : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
        Nat.floor_le (by positivity)
      refine h1'.trans ?_
      calc ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (X ^ α₁) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h2N_le (by norm_num)
        _ = X ^ (α₁ / 4) := by rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
    have hcA_lo_eq : cA_lo = (1 / 2) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) := rfl
    have hA₀_ge : cA_lo * X ^ (α₁ / 4) ≤ (A₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4))
      have h1' : ((1 / 2 : ℝ) ^ ((1 : ℝ) / 4)) * X ^ (α₁ / 4) ≤
          ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        calc ((1 / 2 : ℝ) ^ ((1 : ℝ) / 4)) * X ^ (α₁ / 4)
            = ((1 / 2 : ℝ) * X ^ α₁) ^ ((1 : ℝ) / 4) := by
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX_pos.le]
                congr 2; ring
          _ ≤ ((2 * N : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity) h2N_ge (by norm_num)
      have h2' : 2 ≤ cA_lo * X ^ (α₁ / 4) := by
        have := mul_le_mul_of_nonneg_left h5 hcA_lo_pos.le
        rwa [mul_div_cancel₀ _ hcA_lo_pos.ne'] at this
      rw [hcA_lo_eq] at h2' ⊢; linarith only [hlt, h1', h2']
    have hA₀1 : 1 ≤ A₀ := by
      have h1' : (1 : ℝ) ≤ (A₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_left h5 hcA_lo_pos.le
        rw [mul_div_cancel₀ _ hcA_lo_pos.ne'] at this; linarith only [this, hA₀_ge]
      exact_mod_cast h1'
    have hS₀_le : (S₀ : ℝ) ≤ X ^ γ := Nat.floor_le (by positivity)
    have hS₀_ge : (1 / 2) * X ^ γ ≤ (S₀ : ℝ) := by
      have := Nat.lt_floor_add_one (X ^ γ); linarith only [this, h3]
    have hS₀10 : 10 ≤ S₀ := by
      have : (10 : ℝ) ≤ (S₀ : ℝ) := by
        have := Nat.lt_floor_add_one (X ^ γ); linarith only [this, h3]
      exact_mod_cast this
    have hY_arg_ge : (cM_lo / 4) * X ^ (α - γ) ≤ (M : ℝ) / ((T : ℝ) ^ 2 * X ^ γ) := by
      have h1' : (M : ℝ) / ((T : ℝ) ^ 2 * X ^ γ) =
          210 * ((M : ℝ) / (210 * (T : ℝ) ^ 2)) / X ^ γ := by ring
      rw [h1', Real.rpow_sub hX_pos]
      calc (cM_lo / 4) * (X ^ α / X ^ γ)
          = 210 * (cMT_lo * X ^ α) / X ^ γ := by dsimp only [cMT_lo]; ring
        _ ≤ 210 * ((M : ℝ) / (210 * (T : ℝ) ^ 2)) / X ^ γ := by gcongr
    have hY_arg_le : (M : ℝ) / ((T : ℝ) ^ 2 * X ^ γ) ≤ cM_hi * X ^ (α - γ) := by
      have h1' : (M : ℝ) / ((T : ℝ) ^ 2 * X ^ γ) =
          210 * ((M : ℝ) / (210 * (T : ℝ) ^ 2)) / X ^ γ := by ring
      rw [h1', Real.rpow_sub hX_pos]
      calc 210 * ((M : ℝ) / (210 * (T : ℝ) ^ 2)) / X ^ γ
          ≤ 210 * (cMT_hi * X ^ α) / X ^ γ := by gcongr
        _ = cM_hi * (X ^ α / X ^ γ) := by dsimp only [cMT_hi]; ring
    have hY_le : (Y : ℝ) ≤ cM_hi * X ^ (α - γ) :=
      (Nat.floor_le (by positivity)).trans hY_arg_le
    have hY_ge : (cM_lo / 8) * X ^ (α - γ) ≤ (Y : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((M : ℝ) / ((T : ℝ) ^ 2 * X ^ γ))
      have h1' : 1 ≤ (cM_lo / 8) * X ^ (α - γ) := by
        have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ cM_lo / 8)
        rwa [show (cM_lo / 8) * (8 / cM_lo) = 1 by field_simp] at this
      linarith only [hlt, h1', hY_arg_ge]
    have hS₀_le_Y : S₀ ≤ Y := by
      have : (S₀ : ℝ) ≤ (Y : ℝ) := by linarith only [hS₀_le, h7, hY_ge]
      exact_mod_cast this
    obtain ⟨h2N_pow_le, hDdivT, hDdivN, hDdivU, hDdivK, hNset_ub, hTset_ub, hNT_lb,
      hNS_ratio, hTS_ratio⟩ :=
      odd_div_and_set_bounds hN5 hT16 hX16 hα₁_pos hα₁_lt_one hα₂_pos hα₂_lt_quarter
        hα_eq hg₀_id hC_div_pos hδ_div_pos h3δ_div_le hdiv_raw hN_le hN_ge h2N_le
        hT2_le hT8_ge hS₀_le h1 h9 h10 h11 h12
    obtain ⟨hPV_nn, hPV_le, hW_lo, hW_ub⟩ := odd_PV_and_W_bounds (g₀ := g₀) hg₀_odd hN5
      hT16 hA₀1 hS₀10 hX_pos hX1 hα₁_lt_one hα_eq hC_div_pos hcA_lo_pos rfl
      hN_le h2N_le hT_le hT2_le hA₀_le hA₀_ge hS₀_le hS₀_ge (by linarith only [h3]) hlog
      hNset_ub hTset_ub hNT_lb hNS_ratio hTS_ratio hDdivT h13 h14
    have hTgood_lb : cG * X ^ (2 * α) ≤ ((oddTGood g₀ N T M).card : ℝ) :=
      odd_T_good_card_lower hg₀3 hg₀_odd hN5 hT16 hM1 hM_sq hA₀1 hS₀10 hS₀_le_Y
        hX_pos hX1 hα_eq (by linarith only [hα_eq, hγ_eq, hβ_le_α₁, hα₂_pos, hβ_pos])
        hg₀_id hC_div_pos hcM_lo_pos hcM_hi_pos hcMT_hi_pos hcNT_lo_pos
        hT_ge h2N_pow_le hS₀_le hS₀_ge (by linarith only [h3]) hY_le hY_ge hMT_ge hMT_le
        hNset_ub hTset_ub hNT_lb hNS_ratio hPV_nn hPV_le hW_lo hW_ub
        hDdivT hDdivN hDdivU h15 h16 h17 h18 h19
    have himg_lb : c_img * X ^ (2 * α - δ) ≤
        (((oddTGood g₀ N T M).image (oddPhi g₀)).card : ℝ) :=
      odd_image_card_lower hg₀3 hg₀_odd hT16 hM1 hM_sq hX_pos hα_eq hC_div_pos hcG_pos
        hNset_ub hTset_ub hDdivN hDdivK hTgood_lb
    have hcard_le_target := odd_image_card_le_target (M := M) hg₀3 hg₀_odd hN5 hM1
      hM_sq hX_pos hX1 rfl hg₀_id rfl hc_d_pos hX_cd h8 hN_ge h2N_le hT_ge hT_le
    exact himg_lb.trans (by exact_mod_cast hcard_le_target)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev_X
  refine ⟨c, hc_pos, max (4 * X₀) 4,
    le_trans (by norm_num) (le_max_right _ _), fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  have hX : X₀ ≤ x / 4 := by linarith only [hx, le_max_left (4 * X₀) 4]
  have hbound := hX₀ (x / 4) hX
  rw [show 4 * (x / 4) = x by ring] at hbound
  refine le_trans ?_ hbound
  have h1 : x ^ (2 * α - ε) ≤ x ^ (2 * α - δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4]) (by linarith only [hδ_le_ε, hε])
  calc c * x ^ ((1 : ℝ) / 2 + 3 / ((2 * (g₀ : ℝ)) + 2) - ε)
      = c * x ^ (2 * α - ε) := by rw [h2α_eq]
    _ ≤ c * x ^ (2 * α - δ) := mul_le_mul_of_nonneg_left h1 hc_pos.le
    _ = c_img * (x / 4) ^ (2 * α - δ) := by
          dsimp only [c]
          rw [show x / 4 = (1 / 4 : ℝ) * x by ring,
            Real.mul_rpow (by positivity) (by linarith only [hx4])]
          ring

end TauCeti.SoundararajanOrder
