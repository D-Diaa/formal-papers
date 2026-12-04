module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.FundamentalDiscriminant

import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Soundararajan Lower Bound for Orders Divisible by Four

Pure-proof under standard Lean axioms of Soundararajan (2000) Case 1 (`4 ∣ g`, `g ≥ 4`): for every
`ε > 0`,
`c x^(1/2 + 2/g - ε) ≤ N_g^{ord}(x)` for all sufficiently large `x`.
-/

public section

open Finset Filter Set
open scoped BigOperators NumberField

namespace TauCeti.SoundararajanOrder

/-! ### Part 3: Case 1 (`4 ∣ g`, `g ≥ 4`) -/

/-- For an odd prime `p` and `a` with `p ∤ a`, `r ^ 2 ≡ a (mod p ^ 2)` has at most `2` solutions
in `0 ≤ r < p ^ 2`. -/
theorem card_sq_modEq_prime_sq_le_two {p a : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hpa : ¬ (p ∣ a)) :
    ((Finset.range (p ^ 2)).filter (fun r ↦ r ^ 2 % p ^ 2 = a % p ^ 2)).card ≤ 2 := by
  set S := (Finset.range (p ^ 2)).filter (fun r ↦ r ^ 2 % p ^ 2 = a % p ^ 2)
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨r₀, hr₀⟩
  · rw [hEmpty, Finset.card_empty]; omega
  · have hr₀_mem := Finset.mem_filter.mp hr₀
    have hr₀_lt : r₀ < p ^ 2 := Finset.mem_range.mp hr₀_mem.1
    have hpr₀ : ¬ (p ∣ r₀) := by
      intro hdiv
      have h1 : p ∣ r₀ ^ 2 := dvd_pow hdiv two_ne_zero
      have h2 : p ∣ a := by
        have hmod : r₀ ^ 2 ≡ a [MOD p] :=
          Nat.ModEq.of_dvd (dvd_pow_self p two_ne_zero) hr₀_mem.2
        exact (Nat.ModEq.dvd_iff hmod dvd_rfl).mp h1
      exact hpa h2
    have hsub : S ⊆ {r₀, (p ^ 2 - r₀) % p ^ 2} := by
      intro r hr
      have hr_mem := Finset.mem_filter.mp hr
      have hr_lt : r < p ^ 2 := Finset.mem_range.mp hr_mem.1
      have hmod : (r : ℤ) ^ 2 ≡ (r₀ : ℤ) ^ 2 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
        have : r ^ 2 ≡ r₀ ^ 2 [MOD p ^ 2] := hr_mem.2.trans hr₀_mem.2.symm
        exact_mod_cast this
      rw [Int.modEq_iff_dvd, Nat.cast_pow] at hmod
      have hfac : ((p : ℤ) ^ 2) ∣ ((r₀ : ℤ) - (r : ℤ)) * ((r₀ : ℤ) + (r : ℤ)) := by
        convert hmod using 1; ring
      have hnot_both :
          ¬ ((p : ℤ) ∣ (r₀ : ℤ) - (r : ℤ)) ∨ ¬ ((p : ℤ) ∣ (r₀ : ℤ) + (r : ℤ)) := by
        by_contra h
        push Not at h
        have h2r₀ : (p : ℤ) ∣ 2 * (r₀ : ℤ) := by
          convert dvd_add h.1 h.2 using 1; ring
        have h2r₀N : p ∣ 2 * r₀ := by exact_mod_cast h2r₀
        rcases hp.dvd_mul.mp h2r₀N with hp2 | hpr
        · exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
        · exact hpr₀ hpr
      have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcases :
          ((p : ℤ) ^ 2) ∣ (r₀ : ℤ) - (r : ℤ) ∨ ((p : ℤ) ^ 2) ∣ (r₀ : ℤ) + (r : ℤ) := by
        rcases hnot_both with h1 | h2
        · right
          have hcop : IsCoprime ((p : ℤ) ^ 2) ((r₀ : ℤ) - (r : ℤ)) :=
            (hp_primeZ.coprime_iff_not_dvd.mpr h1).pow_left
          exact hcop.dvd_of_dvd_mul_left hfac
        · left
          have hcop : IsCoprime ((p : ℤ) ^ 2) ((r₀ : ℤ) + (r : ℤ)) :=
            (hp_primeZ.coprime_iff_not_dvd.mpr h2).pow_left
          exact hcop.dvd_of_dvd_mul_right hfac
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with hd1 | hd2
      · left
        obtain ⟨k, hk⟩ := hd1
        have hk0 : k = 0 := by
          have : -((p ^ 2 : ℕ) : ℤ) < (r₀ : ℤ) - (r : ℤ) ∧
              (r₀ : ℤ) - (r : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by omega
          push_cast at this; nlinarith
        rw [hk0, mul_zero] at hk; omega
      · right
        obtain ⟨k, hk⟩ := hd2
        have hpos : 0 < (r₀ : ℤ) + (r : ℤ) := by
          have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 ↦ hpr₀ (h0 ▸ dvd_zero p)
          omega
        have hlt : (r₀ : ℤ) + (r : ℤ) < 2 * ((p ^ 2 : ℕ) : ℤ) := by omega
        have hk1 : k = 1 := by push_cast at hlt; nlinarith
        rw [hk1, mul_one] at hk
        have hkN : p ^ 2 = r₀ + r := by exact_mod_cast hk.symm
        have heq : r = p ^ 2 - r₀ := by omega
        have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 ↦ hpr₀ (h0 ▸ dvd_zero p)
        rw [heq, Nat.mod_eq_of_lt (by omega)]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- Number of `m ∈ [1, M]` with `m ^ 2 ≡ a (mod p ^ 2)` is at most `2 * M / p ^ 2 + 2`. -/
private lemma card_Icc_sq_modEq_prime_sq_le {p a M : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hpa : ¬ (p ∣ a)) :
    (((Finset.Icc 1 M).filter (fun m ↦ m ^ 2 % p ^ 2 = a % p ^ 2)).card : ℝ) ≤
      2 * (M : ℝ) / ((p : ℝ) ^ 2) + 2 := by
  set R := (Finset.range (p ^ 2)).filter (fun r ↦ r ^ 2 % p ^ 2 = a % p ^ 2)
  set S := (Finset.Icc 1 M).filter (fun m ↦ m ^ 2 % p ^ 2 = a % p ^ 2)
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hbi : S ⊆ R.biUnion (fun r ↦ (Finset.Icc 1 M).filter (fun m ↦ m % p ^ 2 = r)) := by
    intro m hm
    simp only [S, R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at hm ⊢
    refine ⟨m % p ^ 2, ⟨Nat.mod_lt m hp2_pos, ?_⟩, hm.1, rfl⟩
    rw [← Nat.pow_mod, hm.2]
  have hfiber : ∀ r : ℕ,
      ((Finset.Icc 1 M).filter (fun m ↦ m % p ^ 2 = r)).card ≤ M / p ^ 2 + 1 := by
    intro r
    calc ((Finset.Icc 1 M).filter (fun m ↦ m % p ^ 2 = r)).card
        ≤ (Finset.range (M / p ^ 2 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m ↦ m / p ^ 2) ?_ ?_
          · intro m hm
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)))
          · intro m₁ hm₁ m₂ hm₂ hq
            dsimp only at hq
            simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
            have h1 := Nat.div_add_mod m₁ (p ^ 2)
            have h2 := Nat.div_add_mod m₂ (p ^ 2)
            rw [hq, hm₁.2, ← hm₂.2] at h1
            omega
      _ = M / p ^ 2 + 1 := Finset.card_range _
  have hcard : S.card ≤ 2 * (M / p ^ 2 + 1) := by
    calc S.card
        ≤ (R.biUnion (fun r ↦ (Finset.Icc 1 M).filter (fun m ↦ m % p ^ 2 = r))).card :=
          Finset.card_le_card hbi
      _ ≤ ∑ r ∈ R, ((Finset.Icc 1 M).filter (fun m ↦ m % p ^ 2 = r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, (M / p ^ 2 + 1) := Finset.sum_le_sum fun r _ ↦ hfiber r
      _ = R.card * (M / p ^ 2 + 1) := by simp
      _ ≤ 2 * (M / p ^ 2 + 1) :=
          Nat.mul_le_mul_right _ (card_sq_modEq_prime_sq_le_two hp hp_odd hpa)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hdivR : ((M / p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self M (p ^ 2)
  have hcast : (S.card : ℝ) ≤ 2 * (((M / p ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hcard
  calc (S.card : ℝ)
      ≤ 2 * (((M / p ^ 2 : ℕ) : ℝ) + 1) := hcast
    _ ≤ 2 * ((M : ℝ) / ((p : ℝ) ^ 2) + 1) := by linarith
    _ = 2 * (M : ℝ) / ((p : ℝ) ^ 2) + 2 := by ring

/-- Elementary telescoping bound: `∑_{5 ≤ p ≤ Y, p prime} 1 / p ^ 2 ≤ 1 / 6`. -/
private lemma sum_inv_prime_sq_five_le (Y : ℕ) :
    ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime),
      (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 6 := by
  have hteles : ∀ J : ℕ, 1 ≤ J →
      ∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / 6 - 1 / (2 * ((2 * J + 1 : ℕ) : ℝ)) := by
    intro J hJ
    induction J with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp; norm_num
      · have hk1 : 1 ≤ k := by omega
        have hstep : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hstep, Finset.sum_insert (by simp)]
        have hih := ih hk1
        have hterm : (1 : ℝ) / (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) - 1 / (2 * ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
          have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
          have hb : (0 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by positivity
          have hdiff : ((2 * (k + 1) + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 2 := by
            push_cast; ring
          have hsub : 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) -
              1 / (2 * ((2 * (k + 1) + 1 : ℕ) : ℝ)) =
              1 / (((2 * k + 1 : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
            field_simp; linarith
          rw [hsub]
          have hle : ((2 * k + 1 : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤
              ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 := by
            rw [sq]; gcongr; linarith
          exact one_div_le_one_div_of_le (mul_pos ha hb) hle
        linarith
  let J : ℕ := max 1 (Y / 2 + 1)
  have hsub : (Finset.Icc 5 Y).filter (fun p ↦ p.Prime) ⊆
      (Finset.Icc 2 J).image (fun j : ℕ ↦ 2 * j + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hp ⊢
    have hp_odd : p % 2 = 1 := by
      rcases hp.2.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    refine ⟨p / 2,
      ⟨by omega, le_trans (by omega : p / 2 ≤ Y / 2 + 1) (le_max_right _ _)⟩, by omega⟩
  calc ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime), (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ (Finset.Icc 2 J).image (fun j : ℕ ↦ 2 * j + 1),
          (1 : ℝ) / ((p : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ ≤ 1 / 6 - 1 / (2 * ((2 * J + 1 : ℕ) : ℝ)) := hteles J (le_max_left _ _)
    _ ≤ 1 / 6 := by
        have : 0 ≤ 1 / (2 * ((2 * J + 1 : ℕ) : ℝ)) := by positivity
        linarith

/-- For fixed odd prime `ℓ`, even `h ≥ 2`, and `k ≥ 1`, at most `12` values
`m ∈ [1, ℓ ^ (h / 2)]` with `ℓ ∤ m` satisfy `m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h` for some prime
`p ≠ ℓ`. -/
private lemma card_large_prime_bad_m_le_twelve {ℓ h k : ℕ} (hℓ : ℓ.Prime)
    (hℓ_odd : Odd ℓ) (hh2 : 2 ≤ h) (hh_even : Even h) (hk1 : 1 ≤ k) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ ℓ ^ (h / 2) ∧ ¬ (ℓ ∣ m) ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧ m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h) :
    S.card ≤ 12 := by
  classical
  set M := ℓ ^ (h / 2)
  have hM2 : M ^ 2 = ℓ ^ h := by
    dsimp only [M]; rw [← pow_mul]; congr 1; rcases hh_even with ⟨t, rfl⟩; omega
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨m₀, hm₀⟩
  · rw [hEmpty, Finset.card_empty]; omega
  · obtain ⟨hm₀_1, hm₀_M, hℓ_not_m₀, p₀, hp₀, hp₀_ne, hm₀_eq⟩ := hS m₀ hm₀
    have hm₀_Icc : 1 ≤ m₀ ∧ m₀ ≤ M := ⟨hm₀_1, hm₀_M⟩
    have hℓ_not_p₀ : ¬ (ℓ ∣ p₀) := fun hdiv ↦
      hp₀_ne ((Nat.prime_dvd_prime_iff_eq hℓ hp₀).mp hdiv).symm
    have hp₀_lt : p₀ < 2 * M := by
      have : p₀ ^ 2 < (2 * M) ^ 2 := by
        have : p₀ ^ 2 ≤ k * p₀ ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        nlinarith [hM2]
      nlinarith
    have hℓ_primeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    -- Define the 6 buckets indexed by `(s, j)`
    let B : Finset (ℤ × ℤ) := {(-1, -1), (-1, 0), (-1, 1), (1, 1), (1, 2), (1, 3)}
    let bucket (sj : ℤ × ℤ) : Finset ℕ := S.filter fun m ↦
      ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧ m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h ∧
        (m : ℤ) * (p₀ : ℤ) + sj.1 * (m₀ : ℤ) * (p : ℤ) = sj.2 * (ℓ : ℤ) ^ h
    have hcover : S ⊆ B.biUnion bucket := by
      intro m hm
      obtain ⟨hm_1, hm_M, hℓ_not_m, p, hp, hp_ne, hm_eq⟩ := hS m hm
      have hm_Icc : 1 ≤ m ∧ m ≤ M := ⟨hm_1, hm_M⟩
      have hℓ_not_p : ¬ (ℓ ∣ p) := fun hdiv ↦
        hp_ne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hdiv).symm
      have hp_lt : p < 2 * M := by
        have : p ^ 2 ≤ k * p ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        nlinarith [hM2]
      have hprod_dvd : ((ℓ : ℤ) ^ h) ∣
          ((m : ℤ) * (p₀ : ℤ) - (m₀ : ℤ) * (p : ℤ)) *
            ((m : ℤ) * (p₀ : ℤ) + (m₀ : ℤ) * (p : ℤ)) := by
        refine ⟨2 * ((p₀ : ℤ) ^ 2 - (p : ℤ) ^ 2), ?_⟩
        have heq1 : (m : ℤ) ^ 2 + (k : ℤ) * (p : ℤ) ^ 2 = 2 * (ℓ : ℤ) ^ h := by
          exact_mod_cast hm_eq
        have heq0 : (m₀ : ℤ) ^ 2 + (k : ℤ) * (p₀ : ℤ) ^ 2 = 2 * (ℓ : ℤ) ^ h := by
          exact_mod_cast hm₀_eq
        linear_combination (p₀ : ℤ) ^ 2 * heq1 - (p : ℤ) ^ 2 * heq0
      have hnot_both : ¬ ((ℓ : ℤ) ∣ (m : ℤ) * (p₀ : ℤ) - (m₀ : ℤ) * (p : ℤ)) ∨
          ¬ ((ℓ : ℤ) ∣ (m : ℤ) * (p₀ : ℤ) + (m₀ : ℤ) * (p : ℤ)) := by
        by_contra h
        push Not at h
        have h2mp₀ : (ℓ : ℤ) ∣ 2 * (m : ℤ) * (p₀ : ℤ) := by
          convert dvd_add h.1 h.2 using 1; ring
        have h2mp₀N : ℓ ∣ 2 * m * p₀ := by exact_mod_cast h2mp₀
        rcases hℓ.dvd_mul.mp h2mp₀N with h2m | hp0
        · rcases hℓ.dvd_mul.mp h2m with h2 | hmdiv
          · rcases hℓ_odd with ⟨t, ht⟩
            have := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2; omega
          · exact hℓ_not_m hmdiv
        · exact hℓ_not_p₀ hp0
      have hcases : ((ℓ : ℤ) ^ h) ∣ (m : ℤ) * (p₀ : ℤ) - (m₀ : ℤ) * (p : ℤ) ∨
          ((ℓ : ℤ) ^ h) ∣ (m : ℤ) * (p₀ : ℤ) + (m₀ : ℤ) * (p : ℤ) := by
        rcases hnot_both with h1 | h2
        · right
          exact ((hℓ_primeZ.coprime_iff_not_dvd.mpr h1).pow_left).dvd_of_dvd_mul_left hprod_dvd
        · left
          exact ((hℓ_primeZ.coprime_iff_not_dvd.mpr h2).pow_left).dvd_of_dvd_mul_right hprod_dvd
      have hmp₀_lt : m * p₀ < 2 * ℓ ^ h := by
        calc m * p₀ < M * (2 * M) := Nat.mul_lt_mul_of_le_of_lt hm_Icc.2 hp₀_lt (by omega)
          _ = 2 * ℓ ^ h := by rw [← hM2]; ring
      have hm₀p_lt : m₀ * p < 2 * ℓ ^ h := by
        calc m₀ * p < M * (2 * M) := Nat.mul_lt_mul_of_le_of_lt hm₀_Icc.2 hp_lt (by omega)
          _ = 2 * ℓ ^ h := by rw [← hM2]; ring
      have hmp₀Z : (m : ℤ) * (p₀ : ℤ) < 2 * (ℓ : ℤ) ^ h := by exact_mod_cast hmp₀_lt
      have hm₀pZ : (m₀ : ℤ) * (p : ℤ) < 2 * (ℓ : ℤ) ^ h := by exact_mod_cast hm₀p_lt
      have hmp₀_pos : (0 : ℤ) < (m : ℤ) * (p₀ : ℤ) := by
        exact_mod_cast Nat.mul_pos hm_Icc.1 hp₀.pos
      have hm₀p_pos : (0 : ℤ) < (m₀ : ℤ) * (p : ℤ) := by
        exact_mod_cast Nat.mul_pos hm₀_Icc.1 hp.pos
      have hℓh_pos : (0 : ℤ) < (ℓ : ℤ) ^ h := pow_pos (by exact_mod_cast hℓ.pos) h
      rw [Finset.mem_biUnion]
      rcases hcases with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hj_range : j = -1 ∨ j = 0 ∨ j = 1 := by
          have hlo : -2 * (ℓ : ℤ) ^ h < (ℓ : ℤ) ^ h * j := by linarith
          have hhi : (ℓ : ℤ) ^ h * j < 2 * (ℓ : ℤ) ^ h := by linarith
          have h1 : -2 < j := by nlinarith
          have h2 : j < 2 := by nlinarith
          omega
        refine ⟨(-1, j), ?_, Finset.mem_filter.mpr ⟨hm, p, hp, hp_ne, hm_eq, ?_⟩⟩
        · rcases hj_range with rfl | rfl | rfl <;> simp [B]
        · dsimp only; linarith
      · have hj_range : j = 1 ∨ j = 2 ∨ j = 3 := by
          have hlo : 0 < (ℓ : ℤ) ^ h * j := by linarith
          have hhi : (ℓ : ℤ) ^ h * j < 4 * (ℓ : ℤ) ^ h := by linarith
          have h1 : 0 < j := by nlinarith
          have h2 : j < 4 := by nlinarith
          omega
        refine ⟨(1, j), ?_, Finset.mem_filter.mpr ⟨hm, p, hp, hp_ne, hm_eq, ?_⟩⟩
        · rcases hj_range with rfl | rfl | rfl <;> simp [B]
        · dsimp only; linarith
    -- Each bucket has cardinality ≤ 2 because `p` satisfies a fixed nondegenerate quadratic
    -- and uniquely determines `m` via `m * p₀ + s * m₀ * p = j * ℓ ^ h`.
    have hbucket_le : ∀ sj ∈ B, (bucket sj).card ≤ 2 := by
      intro sj hsj
      by_contra hgt
      have h3 : 3 ≤ (bucket sj).card := by omega
      obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, h12, h13, h23⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (bucket sj).card)
      obtain ⟨_, p₁, _, _, heq₁, hlin₁⟩ := Finset.mem_filter.mp hm₁
      obtain ⟨_, p₂, _, _, heq₂, hlin₂⟩ := Finset.mem_filter.mp hm₂
      obtain ⟨_, p₃, _, _, heq₃, hlin₃⟩ := Finset.mem_filter.mp hm₃
      have hs2 : sj.1 ^ 2 = 1 := by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hsj
        rcases hsj with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hquad : ∀ (m p : ℕ), m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h →
          (m : ℤ) * (p₀ : ℤ) + sj.1 * (m₀ : ℤ) * (p : ℤ) = sj.2 * (ℓ : ℤ) ^ h →
          ((m₀ : ℤ) ^ 2 + (k : ℤ) * (p₀ : ℤ) ^ 2) * (p : ℤ) ^ 2 -
            2 * sj.1 * sj.2 * (ℓ : ℤ) ^ h * (m₀ : ℤ) * (p : ℤ) +
            ((sj.2 * (ℓ : ℤ) ^ h) ^ 2 - 2 * (ℓ : ℤ) ^ h * (p₀ : ℤ) ^ 2) = 0 := by
        intro m p hm_eq hlin
        have hmZ : (m : ℤ) ^ 2 + (k : ℤ) * (p : ℤ) ^ 2 = 2 * (ℓ : ℤ) ^ h := by
          exact_mod_cast hm_eq
        have hmp :
            (m : ℤ) * (p₀ : ℤ) = sj.2 * (ℓ : ℤ) ^ h - sj.1 * (m₀ : ℤ) * (p : ℤ) := by
          linarith
        have hsq : ((m : ℤ) * (p₀ : ℤ)) ^ 2 =
            (sj.2 * (ℓ : ℤ) ^ h - sj.1 * (m₀ : ℤ) * (p : ℤ)) ^ 2 := congrArg (· ^ 2) hmp
        linear_combination (p₀ : ℤ) ^ 2 * hmZ - hsq - (m₀ : ℤ) ^ 2 * (p : ℤ) ^ 2 * hs2
      have hq1 := hquad m₁ p₁ heq₁ hlin₁
      have hq2 := hquad m₂ p₂ heq₂ hlin₂
      have hq3 := hquad m₃ p₃ heq₃ hlin₃
      have hA_pos : (0 : ℤ) < (m₀ : ℤ) ^ 2 + (k : ℤ) * (p₀ : ℤ) ^ 2 := by
        have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk1
        have hp₀Z : (0 : ℤ) < (p₀ : ℤ) := by exact_mod_cast hp₀.pos
        positivity
      have hp_inj : ∀ {m a p b : ℕ},
          (m : ℤ) * (p₀ : ℤ) + sj.1 * (m₀ : ℤ) * (p : ℤ) = sj.2 * (ℓ : ℤ) ^ h →
          (a : ℤ) * (p₀ : ℤ) + sj.1 * (m₀ : ℤ) * (b : ℤ) = sj.2 * (ℓ : ℤ) ^ h →
          p = b → m = a := by
        intro m a p b hl1 hl2 hpb
        subst hpb
        have : ((m : ℤ) - (a : ℤ)) * (p₀ : ℤ) = 0 := by linarith
        have hp₀_ne0 : (p₀ : ℤ) ≠ 0 := by exact_mod_cast hp₀.pos.ne'
        have := mul_eq_zero.mp this
        omega
      have hp12 : (p₁ : ℤ) ≠ (p₂ : ℤ) :=
        fun h ↦ h12 (hp_inj hlin₁ hlin₂ (by exact_mod_cast h))
      have hp13 : (p₁ : ℤ) ≠ (p₃ : ℤ) :=
        fun h ↦ h13 (hp_inj hlin₁ hlin₃ (by exact_mod_cast h))
      have hp23 : (p₂ : ℤ) ≠ (p₃ : ℤ) :=
        fun h ↦ h23 (hp_inj hlin₂ hlin₃ (by exact_mod_cast h))
      set A : ℤ := (m₀ : ℤ) ^ 2 + (k : ℤ) * (p₀ : ℤ) ^ 2
      set Bcoeff : ℤ := -(2 * sj.1 * sj.2 * (ℓ : ℤ) ^ h * (m₀ : ℤ))
      have hsum12 : A * ((p₁ : ℤ) + (p₂ : ℤ)) + Bcoeff = 0 := by
        have hdiff :
            ((p₁ : ℤ) - (p₂ : ℤ)) * (A * ((p₁ : ℤ) + (p₂ : ℤ)) + Bcoeff) = 0 := by
          dsimp only [A, Bcoeff]; linear_combination hq1 - hq2
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hp12)
      have hsum13 : A * ((p₁ : ℤ) + (p₃ : ℤ)) + Bcoeff = 0 := by
        have hdiff :
            ((p₁ : ℤ) - (p₃ : ℤ)) * (A * ((p₁ : ℤ) + (p₃ : ℤ)) + Bcoeff) = 0 := by
          dsimp only [A, Bcoeff]; linear_combination hq1 - hq3
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hp13)
      have : A * ((p₂ : ℤ) - (p₃ : ℤ)) = 0 := by linarith
      exact hp23 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA_pos.ne'))
    calc S.card ≤ (B.biUnion bucket).card := Finset.card_le_card hcover
      _ ≤ ∑ sj ∈ B, (bucket sj).card := Finset.card_biUnion_le
      _ ≤ ∑ _sj ∈ B, 2 := Finset.sum_le_sum hbucket_le
      _ = B.card * 2 := by simp
      _ ≤ 6 * 2 := by
        refine Nat.mul_le_mul_right 2 ?_
        have hB : B.card ≤ 6 := by decide
        exact hB
      _ = 12 := by norm_num

/-- **Per-prime squarefree count for Case 1 (`4 ∣ g`)**: for any even `h ≥ 2` and any prime
`ℓ ≥ 300 ^ 3`, at least `(1 / 20) * ℓ ^ (h / 2)` odd integers `m ∈ [1, ℓ ^ (h / 2)]` with
`ℓ ∤ m` make `d = 2 * ℓ ^ h - m ^ 2` squarefree. -/
private lemma card_case1_good_m_ge {ℓ h : ℕ} (hℓ : ℓ.Prime) (hℓ_big : 300 ^ 3 ≤ ℓ)
    (hh2 : 2 ≤ h) (hh_even : Even h) :
    ((1 : ℝ) / 20) * ((ℓ ^ (h / 2) : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (ℓ ^ (h / 2))).filter
        (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧ Squarefree (2 * ℓ ^ h - m ^ 2))).card : ℝ) := by
  classical
  set M := ℓ ^ (h / 2)
  have hℓ_odd : Odd ℓ := hℓ.odd_of_ne_two (by omega)
  have hM2 : M ^ 2 = ℓ ^ h := by
    dsimp only [M]; rw [← pow_mul]; congr 1; rcases hh_even with ⟨t, rfl⟩; omega
  have hM_ge : 300 ^ 3 ≤ M := le_trans hℓ_big (Nat.le_self_pow (by omega : h / 2 ≠ 0) ℓ)
  have hM_pos : 0 < M := by omega
  -- `Y = ⌊M ^ (2/3)⌋₊`
  let Y : ℕ := ⌊(M : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hY_le : (Y : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hY_gt : (M : ℝ) ^ ((2 : ℝ) / 3) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM23_le : (M : ℝ) ^ ((2 : ℝ) / 3) ≤ (M : ℝ) / 300 := by
    have hM3 : (300 : ℝ) ^ 3 ≤ (M : ℝ) := by exact_mod_cast hM_ge
    have h13 : (300 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow (by positivity) hM3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this
    have hmul : (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) = (M : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [le_div_iff₀ (by norm_num)]
    calc (M : ℝ) ^ ((2 : ℝ) / 3) * 300
        ≤ (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
      _ = (M : ℝ) := hmul
  -- Partition `AllOdd = {m ∈ [1, M] | Odd m}` into `Good`, `Multℓ`, `SmallBad`, `LargeBad`.
  set AllOdd := (Finset.Icc 1 M).filter (fun m ↦ Odd m)
  set Good := (Finset.Icc 1 M).filter
    (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧ Squarefree (2 * ℓ ^ h - m ^ 2))
  set Multℓ := (Finset.Icc 1 M).filter (fun m ↦ ℓ ∣ m)
  set SmallBad := ((Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ)).biUnion
    (fun p ↦ (Finset.Icc 1 M).filter (fun m ↦ m ^ 2 % p ^ 2 = (2 * ℓ ^ h) % p ^ 2))
  let Kmax : ℕ := ⌊2 * (M : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  set LargeBad := (Finset.Icc 1 Kmax).biUnion (fun k ↦
    (Finset.Icc 1 M).filter
      (fun m ↦ ¬ (ℓ ∣ m) ∧ ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧
        m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h))
  have hcover : AllOdd ⊆ Good ∪ Multℓ ∪ SmallBad ∪ LargeBad := by
    intro m hm
    simp only [AllOdd, Finset.mem_filter, Finset.mem_Icc] at hm
    by_cases hℓm : ℓ ∣ m
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hℓm⟩)))
    by_cases hsf : Squarefree (2 * ℓ ^ h - m ^ 2)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hm.2, hℓm, hsf⟩)))
    -- Not squarefree: pick prime `p` with `p ^ 2 ∣ d = 2 * ℓ ^ h - m ^ 2`.
    set d := 2 * ℓ ^ h - m ^ 2
    have hℓh_pos : 0 < ℓ ^ h := pow_pos hℓ.pos h
    have hm2_le : m ^ 2 ≤ ℓ ^ h := by
      calc m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm.1.2 2
        _ = ℓ ^ h := hM2
    have hd_eq : m ^ 2 + d = 2 * ℓ ^ h := by omega
    have hd_pos : 0 < d := by omega
    have hex_p : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ d := by
      rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hpp⟩ := hsf
      exact ⟨p, hp, by simpa [sq] using hpp⟩
    obtain ⟨p, hp, hp2d⟩ := hex_p
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2d : 2 ∣ d := dvd_trans (dvd_pow_self 2 two_ne_zero) hp2d
      obtain ⟨j, rfl⟩ := hm.2
      obtain ⟨t, ht⟩ := h2d
      have hodd_sq : (2 * j + 1) ^ 2 % 2 = 1 := by ring_nf; omega
      omega
    have hp_ne3 : p ≠ 3 := by
      rintro rfl
      have h3d : 3 ∣ d := dvd_trans (dvd_pow_self 3 two_ne_zero) hp2d
      have h3ℓ : ¬ (3 ∣ ℓ) := fun h3 ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).mp h3; omega
      have hM_mod3 : M % 3 = 1 ∨ M % 3 = 2 := by
        have h3M : ¬ (3 ∣ M) := fun h3 ↦ h3ℓ (Nat.prime_three.dvd_of_dvd_pow h3)
        omega
      have hℓh_mod3 : ℓ ^ h % 3 = 1 := by
        rw [← hM2]
        rcases hM_mod3 with h1 | h2
        · have : M ^ 2 % 3 = (M % 3) ^ 2 % 3 := Nat.pow_mod M 2 3
          rw [h1] at this; exact this
        · have : M ^ 2 % 3 = (M % 3) ^ 2 % 3 := Nat.pow_mod M 2 3
          rw [h2] at this; exact this
      have hm2_mod3 : m ^ 2 % 3 = 0 ∨ m ^ 2 % 3 = 1 := by
        have : m ^ 2 % 3 = (m % 3) ^ 2 % 3 := Nat.pow_mod m 2 3
        have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hmod with h0 | h0 | h0 <;> rw [h0] at this <;> omega
      obtain ⟨t, ht⟩ := h3d
      omega
    have hp_neℓ : p ≠ ℓ := by
      intro hpeq
      rw [hpeq] at hp2d
      have hℓd : ℓ ∣ d := dvd_trans (dvd_pow_self ℓ two_ne_zero) hp2d
      have hℓm2 : ℓ ∣ m ^ 2 := by
        have h1 : ℓ ∣ 2 * ℓ ^ h := dvd_mul_of_dvd_right (dvd_pow_self ℓ (by omega)) 2
        have : m ^ 2 = 2 * ℓ ^ h - d := by omega
        rw [this]; exact Nat.dvd_sub h1 hℓd
      exact hℓm (hℓ.dvd_of_dvd_pow hℓm2)
    have hp_ne4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    by_cases hpY : p ≤ Y
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpY⟩, hp, hp_neℓ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, ?_⟩⟩
      obtain ⟨k, hk⟩ := hp2d
      have : 2 * ℓ ^ h = m ^ 2 + p ^ 2 * k := by omega
      rw [this, Nat.add_mul_mod_self_left]
    · push Not at hpY
      refine Finset.mem_union_right _ ?_
      obtain ⟨k, hk⟩ := hp2d
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
      have hkp2 : m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h := by linarith
      have hk_le : k ≤ Kmax := by
        refine Nat.le_floor ?_
        have hp_gt : (M : ℝ) ^ ((2 : ℝ) / 3) < (p : ℝ) :=
          lt_of_lt_of_le hY_gt (by exact_mod_cast hpY)
        have hp2_gt : (M : ℝ) ^ ((4 : ℝ) / 3) < (p : ℝ) ^ 2 := by
          have := pow_lt_pow_left₀ hp_gt (by positivity) two_ne_zero
          rwa [← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
            show ((2 : ℝ) / 3) * (2 : ℕ) = (4 : ℝ) / 3 by norm_num] at this
        have hkp2R : (k : ℝ) * (p : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by
          have : k * p ^ 2 ≤ 2 * M ^ 2 := by rw [hM2]; omega
          exact_mod_cast this
        have hmul_lt : (k : ℝ) * (M : ℝ) ^ ((4 : ℝ) / 3) ≤ 2 * (M : ℝ) ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_left hp2_gt.le (Nat.cast_nonneg k)) hkp2R
        have hpow_split :
            (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((4 : ℝ) / 3) = (M : ℝ) ^ 2 := by
          rw [← Real.rpow_add (by positivity), show (2 : ℝ) / 3 + 4 / 3 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        have hpos43 : (0 : ℝ) < (M : ℝ) ^ ((4 : ℝ) / 3) := by positivity
        nlinarith
      rw [Finset.mem_biUnion]
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hℓm, p, hp, hp_neℓ, hkp2⟩⟩
  -- Lower bound `AllOdd.card`
  have hAllOdd : (M : ℝ) / 2 ≤ (AllOdd.card : ℝ) := by
    have hinj : (Finset.range ((M + 1) / 2)).image (fun j ↦ 2 * j + 1) ⊆ AllOdd := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    have hcard : (M + 1) / 2 ≤ AllOdd.card := by
      calc (M + 1) / 2 = (Finset.range ((M + 1) / 2)).card := (Finset.card_range _).symm
        _ = ((Finset.range ((M + 1) / 2)).image (fun j ↦ 2 * j + 1)).card :=
            (Finset.card_image_of_injective _ (fun a b h ↦ by omega)).symm
        _ ≤ AllOdd.card := Finset.card_le_card hinj
    have : (M : ℝ) / 2 ≤ (((M + 1) / 2 : ℕ) : ℝ) := by
      have hnat : M ≤ 2 * ((M + 1) / 2) := by omega
      have hR : (M : ℝ) ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    exact this.trans (by exact_mod_cast hcard)
  -- Upper bound `Multℓ.card`
  have hMultℓ : (Multℓ.card : ℝ) ≤ (M : ℝ) / 100 := by
    have hsub : Multℓ ⊆ (Finset.Icc 1 (M / ℓ)).image (fun k ↦ ℓ * k) := by
      intro m hm
      simp only [Multℓ, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨k, rfl⟩ := hm.2
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr
          ⟨by nlinarith, (Nat.le_div_iff_mul_le hℓ.pos).mpr (by linarith)⟩, rfl⟩
    have hcard : Multℓ.card ≤ M / ℓ :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hle : (M / ℓ : ℕ) * 100 ≤ M := by
      have : 100 ≤ ℓ := by omega
      calc (M / ℓ) * 100 ≤ (M / ℓ) * ℓ := Nat.mul_le_mul_left _ this
        _ ≤ M := Nat.div_mul_le_self M ℓ
    have hcast : (Multℓ.card : ℝ) ≤ ((M / ℓ : ℕ) : ℝ) := by exact_mod_cast hcard
    have hcast2 : ((M / ℓ : ℕ) : ℝ) * 100 ≤ (M : ℝ) := by exact_mod_cast hle
    linarith
  -- Upper bound `SmallBad.card`
  have hSmallBad : (SmallBad.card : ℝ) ≤ (M : ℝ) / 3 + 2 * (M : ℝ) / 300 := by
    have h1 : (SmallBad.card : ℝ) ≤
        ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ),
          (((Finset.Icc 1 M).filter
            (fun m ↦ m ^ 2 % p ^ 2 = (2 * ℓ ^ h) % p ^ 2)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ),
          (((Finset.Icc 1 M).filter
            (fun m ↦ m ^ 2 % p ^ 2 = (2 * ℓ ^ h) % p ^ 2)).card : ℝ) ≤
        ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ),
          (2 * (M : ℝ) / ((p : ℝ) ^ 2) + 2) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_odd : p ≠ 2 := by omega
      have hpa : ¬ (p ∣ 2 * ℓ ^ h) := by
        intro hdiv
        rcases hp.2.1.dvd_mul.mp hdiv with hp2 | hpℓ
        · exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp.2.1 Nat.prime_two).mp hp2)
        · exact hp.2.2 ((Nat.prime_dvd_prime_iff_eq hp.2.1 hℓ).mp (hp.2.1.dvd_of_dvd_pow hpℓ))
      exact card_Icc_sq_modEq_prime_sq_le hp.2.1 hp_odd hpa
    have h3 : ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ),
          (2 * (M : ℝ) / ((p : ℝ) ^ 2) + 2) ≤
        2 * (M : ℝ) * (∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime),
          (1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * (Y : ℝ) := by
      rw [Finset.sum_add_distrib]
      have hfirst : ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ),
            2 * (M : ℝ) / ((p : ℝ) ^ 2) ≤
          2 * (M : ℝ) * ∑ p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime),
            (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
          |> le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ by ring))
        simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      have hsecond :
          ∑ _p ∈ (Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ), (2 : ℝ) ≤
            2 * (Y : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hIcc : (Finset.Icc 5 Y).card ≤ Y := by rw [Nat.card_Icc]; omega
        have hleY : ((Finset.Icc 5 Y).filter (fun p ↦ p.Prime ∧ p ≠ ℓ)).card ≤ Y :=
          (Finset.card_filter_le _ _).trans hIcc
        have : (((Finset.Icc 5 Y).filter
            (fun p ↦ p.Prime ∧ p ≠ ℓ)).card : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast hleY
        linarith
      linarith
    have hsum_inv := sum_inv_prime_sq_five_le Y
    nlinarith
  -- Upper bound `LargeBad.card`
  have hLargeBad : (LargeBad.card : ℝ) ≤ 24 * (M : ℝ) / 300 := by
    have h1 : LargeBad.card ≤ Kmax * 12 := calc
      LargeBad.card ≤ ∑ k ∈ Finset.Icc 1 Kmax,
          ((Finset.Icc 1 M).filter
            (fun m ↦ ¬ (ℓ ∣ m) ∧ ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧
              m ^ 2 + k * p ^ 2 = 2 * ℓ ^ h)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.Icc 1 Kmax, 12 := Finset.sum_le_sum fun k hk ↦
        card_large_prime_bad_m_le_twelve hℓ hℓ_odd hh2 hh_even (Finset.mem_Icc.mp hk).1 _
          fun m hm ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩
      _ = Kmax * 12 := by simp
    have hKmax : (Kmax : ℝ) ≤ 2 * (M : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hcast : (LargeBad.card : ℝ) ≤ (Kmax : ℝ) * 12 := by exact_mod_cast h1
    linarith
  -- Combine via union bound
  have hunion : AllOdd.card ≤ Good.card + Multℓ.card + SmallBad.card + LargeBad.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hunionR : (AllOdd.card : ℝ) ≤
      (Good.card : ℝ) + (Multℓ.card : ℝ) + (SmallBad.card : ℝ) + (LargeBad.card : ℝ) := by
    exact_mod_cast hunion
  linarith

/-- **Soundararajan lower bound, Case 1 (`4 ∣ g`, `g ≥ 4`)**: for every `g ≥ 4` with `4 ∣ g`
and every `ε > 0`, there exist `c > 0` and `B ≥ 1` such that for all `x ≥ B`,
`c * x ^ (1 / 2 + 2 / g - ε) ≤ N_g^{ord}(x)`. -/
theorem soundararajan_case_four_dvd {g : ℕ} (hg4 : 4 ≤ g) (h4g : 4 ∣ g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
      c * x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε) ≤
        ({Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧
          ∃ hΔ : Δ ≠ 0,
          let _ : NeZero Δ := ⟨hΔ⟩
          ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)),
            orderOf u = g}.ncard : ℝ) := by
  classical
  set h := g / 2
  have hh2 : 2 ≤ h := by omega
  have hh_even : Even h := by obtain ⟨k, rfl⟩ := h4g; exact ⟨k, by omega⟩
  have hh2_mul : h / 2 * 2 = h := by obtain ⟨t, ht⟩ := hh_even; omega
  have hh2_real : ((h / 2 : ℕ) : ℝ) = (h : ℝ) / 2 := by
    have hR : ((h / 2 : ℕ) : ℝ) * 2 = (h : ℝ) := by exact_mod_cast hh2_mul
    linarith
  have h2h : 2 * h = g := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  -- Divisor bound exponent `δ = ε / 2`
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := nat_divisors_card_le_rpow hδ_pos
  -- Dyadic odd prime count (`m = 2, a = 1`, `φ(2) = 1`)
  obtain ⟨N₁, hN₁_ge, hdyadic⟩ :=
    exists_card_primes_dyadic 2 1 (by decide : IsUnit (1 : ZMod 2))
  -- Absorbing `log x` into `x ^ (ε / 4)`
  have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (ε / 4)) atTop (nhds 0) :=
    isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < ε / 4) |>.tendsto_div_nhds_zero
  have hlog_ev := hlog_o.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hlog_ev
  obtain ⟨Xlog, hXlog⟩ := hlog_ev
  -- Choose threshold `B` large enough for all bounds
  let Nmin : ℕ := max N₁ (2 * 300 ^ 3 + 4)
  let B : ℝ := max (max 16 Xlog) (8 * ((Nmin + 2 : ℕ) : ℝ) ^ h)
  have hB1 : 1 ≤ B := le_trans (by norm_num : (1 : ℝ) ≤ 16)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Explicit positive constant `c`
  let A₀ : ℝ := (1 / (80 * (2 : ℝ) ^ (h / 2))) * (1 / (4 : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2))
  let C₁ : ℝ :=
    A₀ * ((1 / 2) ^ ((1 : ℝ) + (h : ℝ) / 2) / (8 : ℝ) ^ ((1 : ℝ) / 2 + 2 / (g : ℝ)))
  let C₂ : ℝ := (A₀ ^ 2 * (1 / 2) ^ ((h : ℝ) * (1 - δ))) /
      (4 * Cdiv * (2 : ℝ) ^ δ * (8 : ℝ) ^ (1 - δ))
  let c : ℝ := min (C₁ / 2) C₂
  have hA₀_pos : 0 < A₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hc_pos : 0 < c := lt_min (by positivity) hC₂_pos
  refine ⟨c, hc_pos, B, hB1, fun x hxB ↦ ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hxB)
  have hx_pos : 0 < x := by linarith
  have hx_ge_Xlog : Xlog ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hxB)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ x ^ (ε / 4) := by
    have hlt := hXlog x hx_ge_Xlog
    exact ((div_lt_one (by positivity)).mp hlt).le
  -- Parameter `N = ⌊(x / 8) ^ (1 / h)⌋₊`
  let N : ℕ := ⌊(x / 8) ^ ((1 : ℝ) / (h : ℝ))⌋₊
  have hN_ge_Nmin : Nmin ≤ N := by
    have h1 : ((Nmin + 2 : ℕ) : ℝ) ^ h ≤ x / 8 := by
      have : 8 * ((Nmin + 2 : ℕ) : ℝ) ^ h ≤ x := le_trans (le_max_right _ _) hxB
      linarith
    have h2 : ((Nmin + 2 : ℕ) : ℝ) ≤ (x / 8) ^ ((1 : ℝ) / (h : ℝ)) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (h : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hh_pos.ne', Real.rpow_one] at this
    have h3 : Nmin + 2 ≤ N := Nat.le_floor h2
    omega
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN_ge_Nmin
  have hN_big : 2 * 300 ^ 3 + 4 ≤ N := le_trans (le_max_right _ _) hN_ge_Nmin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le_rpow : (N : ℝ) ≤ (x / 8) ^ ((1 : ℝ) / (h : ℝ)) := Nat.floor_le (by positivity)
  have hN_ge_half_rpow : (1 / 2) * (x / 8) ^ ((1 : ℝ) / (h : ℝ)) ≤ (N : ℝ) := by
    have hgt : (x / 8) ^ ((1 : ℝ) / (h : ℝ)) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hNh_le : ((N : ℝ) ^ h) ≤ x / 8 := by
    calc (N : ℝ) ^ h = (N : ℝ) ^ ((h : ℝ)) := (Real.rpow_natCast _ h).symm
      _ ≤ ((x / 8) ^ ((1 : ℝ) / (h : ℝ))) ^ (h : ℝ) :=
          Real.rpow_le_rpow (by positivity) hN_le_rpow (by positivity)
      _ = x / 8 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hh_pos.ne', Real.rpow_one]
  -- Define prime set `P` and witness pair set `T`
  let P : Finset ℕ := (Finset.Icc (N / 2) N).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % 2 = 1)
  let T : Finset (ℕ × ℕ) := P.sigma (fun ℓ ↦
    (Finset.Icc 1 (ℓ ^ (h / 2))).filter
      (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧ Squarefree (2 * ℓ ^ h - m ^ 2)))
    |>.map ⟨fun p ↦ (p.1, p.2), fun a b hab ↦ by cases a; cases b; simpa using hab⟩
  have hT_mem : ∀ p ∈ T, p.1 ∈ P ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ^ (h / 2) ∧
      Odd p.2 ∧ ¬ (p.1 ∣ p.2) ∧ Squarefree (2 * p.1 ^ h - p.2 ^ 2) := by
    intro p hp
    simp only [T, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨a, b⟩, ⟨ha, ⟨hb1, hb2⟩, hodd, hnd, hsf⟩, hab⟩
    have h1 : a = p.1 := congrArg Prod.fst hab
    have h2 : b = p.2 := congrArg Prod.snd hab
    subst h1; subst h2
    exact ⟨ha, hb1, hb2, hodd, hnd, hsf⟩
  have hT_m2_le : ∀ p ∈ T, p.2 ^ 2 ≤ p.1 ^ h := by
    intro p hp
    have h1 := (hT_mem p hp).2.2.1
    have h2 : (p.1 ^ (h / 2)) ^ 2 = p.1 ^ h := by rw [← pow_mul, hh2_mul]
    exact (Nat.pow_le_pow_left h1 2).trans_eq h2
  -- Map `φ (ℓ, m) = 4 * (2 * ℓ ^ h - m ^ 2)` into the target discriminant set
  let φ : ℕ × ℕ → ℕ := fun p ↦ 4 * (2 * p.1 ^ h - p.2 ^ 2)
  let Target : Set ℕ :=
    {Δ : ℕ | (Δ : ℝ) ≤ x ∧ Int.IsFundamentalDiscr (-(Δ : ℤ)) ∧ ∃ hΔ : Δ ≠ 0,
      let _ : NeZero Δ := ⟨hΔ⟩
      ∃ u : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-Δ : ℤ) : ℚ) 0)), orderOf u = g}
  have hTarget_fin : Target.Finite :=
    (Finset.Icc 0 ⌊x⌋₊).finite_toSet.subset fun Δ hΔ ↦
      Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le Δ, Nat.le_floor hΔ.1⟩)
  have hImg_sub : (T.image φ : Set ℕ) ⊆ Target := by
    intro Δ hΔ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hΔ) with ⟨⟨ℓ, m⟩, hlm, rfl⟩
    obtain ⟨hℓP, -, -, hmodd, hℓm, hsf⟩ := hT_mem (ℓ, m) hlm
    have hm2_le : m ^ 2 ≤ ℓ ^ h := hT_m2_le (ℓ, m) hlm
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hℓP
    obtain ⟨⟨_, hℓhi⟩, hℓp, hℓodd⟩ := hℓP
    set d := 2 * ℓ ^ h - m ^ 2
    have hd_eq : m ^ 2 + d = 2 * ℓ ^ h := by omega
    have hd_ge : ℓ ^ h ≤ d := by omega
    have hwit := exists_orderOf_eq_case1 hg4 h4g hℓp (Nat.odd_iff.mpr hℓodd) hmodd hℓm
      hsf hd_eq hd_ge
    refine ⟨?_, hwit.1, hwit.2⟩
    have h4d_le : (4 * d : ℕ) ≤ 8 * N ^ h := by
      have hℓN : ℓ ^ h ≤ N ^ h := Nat.pow_le_pow_left hℓhi h
      omega
    have hcast : ((4 * d : ℕ) : ℝ) ≤ 8 * (N : ℝ) ^ h := by exact_mod_cast h4d_le
    linarith
  have hImg_le_Target : ((T.image φ).card : ℝ) ≤ (Target.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_coe_finset (T.image φ) ▸ Set.ncard_le_ncard hImg_sub hTarget_fin)
  -- Lower bound `T.card`
  have hP_card : (1 / 4) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (P.card : ℝ) := by
    have hd := hdyadic N hN_ge_N₁
    simpa [P, Nat.totient_two] using hd
  have hT_card_lower :
      A₀ * ((N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) / Real.log (N : ℝ)) ≤ (T.card : ℝ) := by
    have hT_sum : (T.card : ℝ) = ∑ ℓ ∈ P,
        (((Finset.Icc 1 (ℓ ^ (h / 2))).filter
          (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧
            Squarefree (2 * ℓ ^ h - m ^ 2))).card : ℝ) := by
      have : T.card = ∑ ℓ ∈ P, ((Finset.Icc 1 (ℓ ^ (h / 2))).filter
          (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧ Squarefree (2 * ℓ ^ h - m ^ 2))).card := by
        simp [T]
      exact_mod_cast this
    have hterm_ge : ∀ ℓ ∈ P, ((1 : ℝ) / 20) * (((N / 2 : ℕ) : ℝ) ^ (h / 2)) ≤
        (((Finset.Icc 1 (ℓ ^ (h / 2))).filter
          (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧
            Squarefree (2 * ℓ ^ h - m ^ 2))).card : ℝ) := by
      intro ℓ hℓP
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hℓP
      have hℓbig : 300 ^ 3 ≤ ℓ := by omega
      have h1 := card_case1_good_m_ge hℓP.2.1 hℓbig hh2 hh_even
      have h2 : (((N / 2 : ℕ) : ℝ) ^ (h / 2)) ≤ ((ℓ ^ (h / 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left hℓP.1.1 (h / 2)
      linarith
    have hN2_ge : (N : ℝ) / 4 ≤ ((N / 2 : ℕ) : ℝ) := by
      have hnat : N ≤ 4 * (N / 2) := by omega
      have hR : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hsum_ge :
        (P.card : ℝ) * (((1 : ℝ) / 20) * ((N : ℝ) / 4) ^ (h / 2)) ≤ (T.card : ℝ) := by
      rw [hT_sum]
      calc (P.card : ℝ) * (((1 : ℝ) / 20) * ((N : ℝ) / 4) ^ (h / 2))
          ≤ (P.card : ℝ) * (((1 : ℝ) / 20) * ((N / 2 : ℕ) : ℝ) ^ (h / 2)) := by
            gcongr
        _ = ∑ _ℓ ∈ P, (((1 : ℝ) / 20) * ((N / 2 : ℕ) : ℝ) ^ (h / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ℓ ∈ P, (((Finset.Icc 1 (ℓ ^ (h / 2))).filter
              (fun m ↦ Odd m ∧ ¬ (ℓ ∣ m) ∧
                Squarefree (2 * ℓ ^ h - m ^ 2))).card : ℝ) :=
            Finset.sum_le_sum hterm_ge
    have hpow_eq :
        ((N : ℝ) / 4) ^ (h / 2) = (N : ℝ) ^ ((h : ℝ) / 2) / (4 : ℝ) ^ (h / 2) := by
      rw [div_pow, ← Real.rpow_natCast (N : ℝ) (h / 2), hh2_real]
    have hN_pow :
        (N : ℝ) * (N : ℝ) ^ ((h : ℝ) / 2) = (N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    have h4_le : (4 : ℝ) ^ (h / 2) ≤ (4 : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) := by
      rw [← Real.rpow_natCast (4 : ℝ) (h / 2), hh2_real]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc A₀ * ((N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) / Real.log (N : ℝ))
        = (1 / 4) * ((N : ℝ) / Real.log (N : ℝ)) *
          ((1 / (20 * (2 : ℝ) ^ (h / 2))) *
            ((N : ℝ) ^ ((h : ℝ) / 2) / (4 : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2))) := by
            dsimp only [A₀]; rw [← hN_pow]; ring
      _ ≤ (1 / 4) * ((N : ℝ) / Real.log (N : ℝ)) *
          ((1 / 20) * ((N : ℝ) ^ ((h : ℝ) / 2) / (4 : ℝ) ^ (h / 2))) := by
            have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (h / 2) := one_le_pow₀ (by norm_num)
            have hcoef : 1 / (20 * (2 : ℝ) ^ (h / 2)) ≤ 1 / 20 := by
              gcongr; linarith
            have hdiv_le : (N : ℝ) ^ ((h : ℝ) / 2) / (4 : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) ≤
                (N : ℝ) ^ ((h : ℝ) / 2) / (4 : ℝ) ^ (h / 2) := by gcongr
            gcongr
      _ ≤ (P.card : ℝ) * (((1 : ℝ) / 20) * ((N : ℝ) / 4) ^ (h / 2)) := by
            rw [← hpow_eq]; gcongr
      _ ≤ (T.card : ℝ) := hsum_ge
  -- Upper bound the diagonal + off-diagonal fiber sum `#{p ∈ T×T | φ p.1 = φ p.2}`
  set Diag := (T ×ˢ T).filter (fun p ↦ φ p.1 = φ p.2)
  have hDiag_upper :
      (Diag.card : ℝ) ≤
        (T.card : ℝ) + 2 * Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ (2 + (h : ℝ) * δ) := by
    let D0 := Diag.filter (fun p ↦ p.1.1 = p.2.1)
    let Dpos := Diag.filter (fun p ↦ p.2.1 < p.1.1)
    let Dneg := Diag.filter (fun p ↦ p.1.1 < p.2.1)
    have hpart : Diag ⊆ D0 ∪ Dpos ∪ Dneg := by
      intro p hp
      rcases lt_trichotomy p.1.1 p.2.1 with hlt | heq | hgt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hlt⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, heq⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hgt⟩))
    have hD0_le : D0.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ hfst ↦ ?_)
      · simp only [D0, Diag, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_coe.mpr hp.1.1.1
      · have heq_m : ∀ p : (ℕ × ℕ) × (ℕ × ℕ), p ∈ D0 → p.1 = p.2 := by
          intro p hp
          simp only [D0, Diag, Finset.mem_filter, Finset.mem_product, φ] at hp
          rcases p with ⟨⟨ℓ₁, m₁⟩, ⟨ℓ₂, m₂⟩⟩
          dsimp only at hp
          have hℓeq : ℓ₁ = ℓ₂ := hp.2
          subst hℓeq
          have hm1le : m₁ ^ 2 ≤ ℓ₁ ^ h := hT_m2_le (ℓ₁, m₁) hp.1.1.1
          have hm2le : m₂ ^ 2 ≤ ℓ₁ ^ h := hT_m2_le (ℓ₁, m₂) hp.1.1.2
          have hsq : m₁ ^ 2 = m₂ ^ 2 := by omega
          have hmeq : m₁ = m₂ := by nlinarith
          rw [hmeq]
        have h1 := heq_m p₁ (Finset.mem_coe.mp hp₁)
        have h2 := heq_m p₂ (Finset.mem_coe.mp hp₂)
        exact Prod.ext hfst (h1.symm.trans (hfst.trans h2))
    have hDneg_eq : Dneg.card = Dpos.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Dneg, Dpos, Diag, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [Dneg, Dpos, Diag, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩, rfl⟩
    -- Bound `Dpos.card` via divisors of `2 * (ℓ₁ ^ h - ℓ₂ ^ h)`
    have hDpos_le :
        (Dpos.card : ℝ) ≤ Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ (2 + (h : ℝ) * δ) := by
      let Pairs := (P ×ˢ P).filter (fun q ↦ q.2 < q.1)
      have hsub_bi : Dpos ⊆ Pairs.biUnion (fun q ↦
          Dpos.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hT1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).1
        have hT2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).2
        have hP1 : p.1.1 ∈ P := (hT_mem p.1 hT1).1
        have hP2 : p.2.1 ∈ P := (hT_mem p.2 hT2).1
        exact Finset.mem_biUnion.mpr ⟨(p.1.1, p.2.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP1, hP2⟩, hp'.2⟩,
          Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩⟩
      have hfiber_le : ∀ q ∈ Pairs,
          ((Dpos.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)).card : ℝ) ≤
            Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ ((h : ℝ) * δ) := by
        intro q hq
        simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hq
        set K := 2 * (q.1 ^ h - q.2 ^ h)
        have hqpow : q.2 ^ h < q.1 ^ h := Nat.pow_lt_pow_left hq.2 (by omega)
        have hK_pos : 1 ≤ K := by omega
        have hK_le : K ≤ 2 * N ^ h := by
          have hq1N : q.1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq.1.1).1).2
          have := Nat.pow_le_pow_left hq1N h; omega
        have hdiff_eq : ∀ p : (ℕ × ℕ) × (ℕ × ℕ),
            p ∈ Dpos.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2) →
            p.1.1 = q.1 ∧ p.2.1 = q.2 ∧ p.2.2 < p.1.2 ∧
              (p.1.2 - p.2.2) * (p.1.2 + p.2.2) = K := by
          intro p hp
          simp only [Dpos, Diag, Finset.mem_filter, Finset.mem_product, φ] at hp
          have hm1le : p.1.2 ^ 2 ≤ q.1 ^ h := by
            have := hT_m2_le p.1 hp.1.1.1.1; rwa [hp.2.1] at this
          have hm2le : p.2.2 ^ 2 ≤ q.2 ^ h := by
            have := hT_m2_le p.2 hp.1.1.1.2; rwa [hp.2.2] at this
          have hdiff_sq : p.1.2 ^ 2 - p.2.2 ^ 2 = K := by
            have hφ := hp.1.1.2; rw [hp.2.1, hp.2.2] at hφ; omega
          have hm2_lt_m1 : p.2.2 < p.1.2 := by
            by_contra hle
            push Not at hle
            have := Nat.pow_le_pow_left hle 2
            omega
          refine ⟨hp.2.1, hp.2.2, hm2_lt_m1, ?_⟩
          have : (p.1.2 - p.2.2) * (p.1.2 + p.2.2) = p.1.2 ^ 2 - p.2.2 ^ 2 := by
            zify [hm2_lt_m1.le, (Nat.pow_le_pow_left hm2_lt_m1.le 2)]; ring
          exact this.trans hdiff_sq
        -- Inject fiber into `K.divisors` via `p ↦ p.1.2 - p.2.2`
        have hcard_div :
            (Dpos.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)).card ≤ K.divisors.card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ p.1.2 - p.2.2) ?_ ?_
          · intro p hp
            obtain ⟨_, _, _, hfac⟩ := hdiff_eq p (Finset.mem_coe.mp hp)
            exact Finset.mem_coe.mpr
              (Nat.mem_divisors.mpr ⟨⟨p.1.2 + p.2.2, hfac.symm⟩, by omega⟩)
          · intro p₁ hp₁ p₂ hp₂ hsub_eq
            dsimp only at hsub_eq
            obtain ⟨h1a, h1b, h1lt, h1f⟩ := hdiff_eq p₁ (Finset.mem_coe.mp hp₁)
            obtain ⟨h2a, h2b, h2lt, h2f⟩ := hdiff_eq p₂ (Finset.mem_coe.mp hp₂)
            have hpos_d : 0 < p₁.1.2 - p₁.2.2 := by omega
            have hsum_eq : p₁.1.2 + p₁.2.2 = p₂.1.2 + p₂.2.2 :=
              Nat.eq_of_mul_eq_mul_left hpos_d (by rw [h1f, ← h2f, ← hsub_eq])
            have hm1_eq : p₁.1.2 = p₂.1.2 := by omega
            have hm2_eq : p₁.2.2 = p₂.2.2 := by omega
            exact Prod.ext (Prod.ext (h1a.trans h2a.symm) hm1_eq)
              (Prod.ext (h1b.trans h2b.symm) hm2_eq)
        calc ((Dpos.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)).card : ℝ)
            ≤ (K.divisors.card : ℝ) := by exact_mod_cast hcard_div
          _ ≤ Cdiv * (K : ℝ) ^ δ := hdiv K hK_pos
          _ ≤ Cdiv * ((2 * N ^ h : ℕ) : ℝ) ^ δ := by gcongr
          _ = Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ ((h : ℝ) * δ) := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (N : ℝ) h, ← Real.rpow_mul (by positivity)]
              ring
      have hPairs_le : (Pairs.card : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hP_le : P.card ≤ N := (Finset.card_filter_le _ _).trans (by simp; omega)
        have hle : Pairs.card ≤ N ^ 2 :=
          (Finset.card_filter_le _ _).trans
            (by rw [Finset.card_product, sq]; exact Nat.mul_le_mul hP_le hP_le)
        exact_mod_cast hle
      calc (Dpos.card : ℝ)
          ≤ ∑ q ∈ Pairs,
              ((Dpos.filter (fun p ↦ p.1.1 = q.1 ∧ p.2.1 = q.2)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Pairs, (Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ ((h : ℝ) * δ)) :=
            Finset.sum_le_sum hfiber_le
        _ = (Pairs.card : ℝ) * (Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ ((h : ℝ) * δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) ^ 2 * (Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ ((h : ℝ) * δ)) := by gcongr
        _ = Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ (2 + (h : ℝ) * δ) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, Real.rpow_add hN_pos]; push_cast; ring
    have hDiag_part : Diag.card ≤ D0.card + Dpos.card + Dneg.card :=
      (Finset.card_le_card hpart).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcast : (Diag.card : ℝ) ≤ (D0.card : ℝ) + (Dpos.card : ℝ) + (Dneg.card : ℝ) := by
      exact_mod_cast hDiag_part
    have hD0R : (D0.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hD0_le
    have hDnegR : (Dneg.card : ℝ) = (Dpos.card : ℝ) := by exact_mod_cast hDneg_eq
    linarith
  -- Apply Cauchy–Schwarz and split on whether `T.card` or `Doff` dominates
  have hcs := sq_card_le_card_image_mul_card_diag T φ
  have hlogN_le_logx : Real.log (N : ℝ) ≤ Real.log x := by
    refine Real.log_le_log hN_pos ?_
    calc (N : ℝ)
        ≤ (N : ℝ) ^ h := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega)
      _ ≤ x / 8 := hNh_le
      _ ≤ x := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hT_pos : 0 < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hT_card_lower
  have hexp_h : (1 : ℝ) + (h : ℝ) / 2 = (h : ℝ) * ((1 : ℝ) / 2 + 2 / (g : ℝ)) := by
    have hg_eq : (g : ℝ) = 2 * (h : ℝ) := by exact_mod_cast h2h.symm
    rw [hg_eq]; field_simp; ring
  have hN_pow_lower :
      ((1 / 2) ^ ((1 : ℝ) + (h : ℝ) / 2) / (8 : ℝ) ^ ((1 : ℝ) / 2 + 2 / (g : ℝ))) *
          x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_ge_half_rpow
      (by positivity : (0 : ℝ) ≤ 1 + (h : ℝ) / 2)
    calc ((1 / 2) ^ ((1 : ℝ) + (h : ℝ) / 2) / (8 : ℝ) ^ ((1 : ℝ) / 2 + 2 / (g : ℝ))) *
          x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ))
        = (1 / 2) ^ ((1 : ℝ) + (h : ℝ) / 2) * (x / 8) ^ ((1 : ℝ) / 2 + 2 / (g : ℝ)) := by
          rw [Real.div_rpow hx_pos.le (by norm_num)]; ring
      _ = ((1 / 2) * (x / 8) ^ ((1 : ℝ) / (h : ℝ))) ^ ((1 : ℝ) + (h : ℝ) / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            hexp_h, ← mul_assoc, one_div_mul_cancel hh_pos.ne', one_mul]
      _ ≤ (N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) := h1
  have hT_x : C₁ * x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε) ≤ (T.card : ℝ) := by
    have hlog_le_eps : Real.log x ≤ x ^ ε :=
      hlogx_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h1 : C₁ * (x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ)) / Real.log x) ≤ (T.card : ℝ) := by
      calc C₁ * (x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ)) / Real.log x)
          = A₀ * (((1 / 2) ^ ((1 : ℝ) + (h : ℝ) / 2) /
                (8 : ℝ) ^ ((1 : ℝ) / 2 + 2 / (g : ℝ))) *
              x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ)) / Real.log x) := by dsimp only [C₁]; ring
        _ ≤ A₀ * ((N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) / Real.log (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hA₀_pos.le
              exact div_le_div₀ (by positivity) hN_pow_lower hlogN_pos hlogN_le_logx
        _ ≤ (T.card : ℝ) := hT_card_lower
    refine le_trans ?_ h1
    rw [Real.rpow_sub hx_pos]
    gcongr
  set Doff : ℝ := 2 * Cdiv * (2 : ℝ) ^ δ * (N : ℝ) ^ (2 + (h : ℝ) * δ)
  have hDoff_pos : 0 < Doff := by positivity
  refine le_trans ?_ hImg_le_Target
  rcases le_or_gt Doff (T.card : ℝ) with hdom | hdom
  · have hDiag2 : (Diag.card : ℝ) ≤ 2 * (T.card : ℝ) := by linarith
    have hmul : (T.card : ℝ) ^ 2 ≤ ((T.image φ).card : ℝ) * (2 * (T.card : ℝ)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hDiag2 (Nat.cast_nonneg _))
    have hhalf : (T.card : ℝ) / 2 ≤ ((T.image φ).card : ℝ) := by
      have h2T :
          (T.card : ℝ) * (T.card : ℝ) ≤ (((T.image φ).card : ℝ) * 2) * (T.card : ℝ) := by
        linarith [sq (T.card : ℝ)]
      linarith [le_of_mul_le_mul_right h2T hT_pos]
    calc c * x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε)
        ≤ (C₁ / 2) * x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε) := by
          gcongr; exact min_le_left _ _
      _ ≤ (T.card : ℝ) / 2 := by linarith
      _ ≤ ((T.image φ).card : ℝ) := hhalf
  · have hDiag2 : (Diag.card : ℝ) ≤ 2 * Doff := by linarith
    have hmul : (T.card : ℝ) ^ 2 ≤ ((T.image φ).card : ℝ) * (2 * Doff) :=
      hcs.trans (mul_le_mul_of_nonneg_left hDiag2 (Nat.cast_nonneg _))
    have hquot : (T.card : ℝ) ^ 2 / (2 * Doff) ≤ ((T.image φ).card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hmul
    have hT_sq :
        A₀ ^ 2 * ((N : ℝ) ^ (2 + (h : ℝ)) / (Real.log x) ^ 2) ≤ (T.card : ℝ) ^ 2 := by
      have hT1 :
          A₀ * ((N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) / Real.log x) ≤ (T.card : ℝ) := by
        refine le_trans ?_ hT_card_lower
        refine mul_le_mul_of_nonneg_left ?_ hA₀_pos.le
        exact div_le_div_of_nonneg_left (by positivity) hlogN_pos hlogN_le_logx
      have hsq := pow_le_pow_left₀ (by positivity) hT1 2
      have hNsq : ((N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2)) ^ 2 = (N : ℝ) ^ (2 + (h : ℝ)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      calc A₀ ^ 2 * ((N : ℝ) ^ (2 + (h : ℝ)) / (Real.log x) ^ 2)
          = (A₀ * ((N : ℝ) ^ ((1 : ℝ) + (h : ℝ) / 2) / Real.log x)) ^ 2 := by
            symm; rw [mul_pow, div_pow, hNsq]
        _ ≤ (T.card : ℝ) ^ 2 := hsq
    have hN_sub : (N : ℝ) ^ (2 + (h : ℝ)) / (N : ℝ) ^ (2 + (h : ℝ) * δ) =
        (N : ℝ) ^ ((h : ℝ) * (1 - δ)) := by
      rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have h1mδ_pos : 0 < 1 - δ := by
      have : δ ≤ 1 / 4 := min_le_right _ _; linarith
    have hNhδ_lower : ((1 / 2) ^ ((h : ℝ) * (1 - δ)) / (8 : ℝ) ^ (1 - δ)) * x ^ (1 - δ) ≤
        (N : ℝ) ^ ((h : ℝ) * (1 - δ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hN_ge_half_rpow
        (by positivity : (0 : ℝ) ≤ (h : ℝ) * (1 - δ))
      calc ((1 / 2) ^ ((h : ℝ) * (1 - δ)) / (8 : ℝ) ^ (1 - δ)) * x ^ (1 - δ)
          = (1 / 2) ^ ((h : ℝ) * (1 - δ)) * (x / 8) ^ (1 - δ) := by
            rw [Real.div_rpow hx_pos.le (by norm_num)]; ring
        _ = ((1 / 2) * (x / 8) ^ ((1 : ℝ) / (h : ℝ))) ^ ((h : ℝ) * (1 - δ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
            congr 2; field_simp
        _ ≤ (N : ℝ) ^ ((h : ℝ) * (1 - δ)) := h1
    have hlogsq : (Real.log x) ^ 2 ≤ x ^ (ε / 2) := by
      calc (Real.log x) ^ 2 ≤ (x ^ (ε / 4)) ^ 2 := pow_le_pow_left₀ hlogx_pos.le hlogx_le 2
        _ = x ^ (ε / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have hexp_le : (1 : ℝ) / 2 + 2 / (g : ℝ) - ε ≤ 1 - δ - ε / 2 := by
      have hg4R : (4 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg4
      have h2g : 2 / (g : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hg_pos]; linarith
      linarith
    have hx_pow : x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε) ≤ x ^ (1 - δ) / (Real.log x) ^ 2 := by
      calc x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε)
          ≤ x ^ (1 - δ - ε / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
        _ = x ^ (1 - δ) / x ^ (ε / 2) := Real.rpow_sub hx_pos _ _
        _ ≤ x ^ (1 - δ) / (Real.log x) ^ 2 := by gcongr
    calc c * x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε)
        ≤ C₂ * x ^ ((1 : ℝ) / 2 + 2 / (g : ℝ) - ε) := by
          gcongr; exact min_le_right _ _
      _ ≤ C₂ * (x ^ (1 - δ) / (Real.log x) ^ 2) := by gcongr
      _ = (A₀ ^ 2 / (4 * Cdiv * (2 : ℝ) ^ δ)) *
            (((1 / 2) ^ ((h : ℝ) * (1 - δ)) / (8 : ℝ) ^ (1 - δ)) * x ^ (1 - δ) /
              (Real.log x) ^ 2) := by
            dsimp only [C₂]; ring
      _ ≤ (A₀ ^ 2 / (4 * Cdiv * (2 : ℝ) ^ δ)) *
            ((N : ℝ) ^ ((h : ℝ) * (1 - δ)) / (Real.log x) ^ 2) := by gcongr
      _ = (A₀ ^ 2 * ((N : ℝ) ^ (2 + (h : ℝ)) / (Real.log x) ^ 2)) / (2 * Doff) := by
            rw [← hN_sub]; dsimp only [Doff]; ring
      _ ≤ (T.card : ℝ) ^ 2 / (2 * Doff) := by gcongr
      _ ≤ ((T.image φ).card : ℝ) := hquot

end TauCeti.SoundararajanOrder


