module

public import PaperLib.GroupTheory.FiniteSimpleGroup.LowDimLinearMaximal.Defs
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Cyclotomic.Zsigmondy

import PaperLib.GroupTheory.FiniteSimpleGroup.LowDimLinearMaximal.Spectral
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Subgroups of $\mathrm{SL}_n(q)$ ($n \ge 3$) and Low-Dimensional Specializations

This pillar leaf module records the unified Kleidman–Liebeck (1990) and Bray–Holt–Roney-Dougal
(2013) maximal subgroup classification for $\mathrm{SL}_n(F)$ ($n \ge 3$) over arbitrary finite
fields $F$, derives the Bray–Holt–Roney-Dougal (2013, Chapter 8, Tables 8.54–8.55, 8.60–8.63, and
8.70–8.71) maximal subgroup classifications for $\mathrm{SL}_9(F)$, $\mathrm{SL}_{10}(F)$, and
$\mathrm{SL}_{11}(F)$ as `@[megatheorem_corollary]` theorems, establishes base-case and
hypothesis-sharpness witnesses under standard Lean axioms, and derives Zsigmondy-order dichotomies,
Zsigmondy-prime order classifications, and small-field maximal-subgroup order exclusions as
`@[megatheorem_corollary]` theorems.

## Main results

- `PaperLib.LowDimLinearMaximal.kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL`: unified canonical
  `megatheorem` for the Kleidman–Liebeck (1990) and Bray–Holt–Roney-Dougal (2013) maximal subgroup
  classification of $\mathrm{SL}_n(F)$ for all $n \ge 3$ and finite fields $F$.
- `PaperLib.LowDimLinearMaximal.brayHoltRoneyDougal_maximal_SL9`,
  `PaperLib.LowDimLinearMaximal.brayHoltRoneyDougal_maximal_SL10`,
  `PaperLib.LowDimLinearMaximal.brayHoltRoneyDougal_maximal_SL11`: `@[megatheorem_corollary]`
  theorems derived from `kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL` for $\mathrm{SL}_9(F)$,
  $\mathrm{SL}_{10}(F)$, and $\mathrm{SL}_{11}(F)$.
- `PaperLib.LowDimLinearMaximal.base_case_maximal_SL11`,
  `PaperLib.LowDimLinearMaximal.not_isMaximalSubgroupOrder11_bot_of_field`: unmarked base-case
  and hypothesis-sharpness witnesses for $\mathrm{SL}_{11}(F)$ proved under standard Lean axioms.
- `PaperLib.LowDimLinearMaximal.maximal_SL9_stabilizes_or_orderOf_ne`,
  `PaperLib.LowDimLinearMaximal.maximal_SL10_stabilizes_or_orderOf_ne`,
  `PaperLib.LowDimLinearMaximal.maximal_SL11_order_of_zsigmondy_dvd`: `@[megatheorem_corollary]`
  Zsigmondy-order maximal-subgroup dichotomies and order classifications for $\mathrm{SL}_9(F)$,
  $\mathrm{SL}_{10}(F)$, and $\mathrm{SL}_{11}(F)$.
- `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL9_card_two`,
  `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL9_card_four`,
  `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL10_card_two`,
  `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL10_card_three`,
  `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL10_card_four`,
  `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL11_card_two`,
  `PaperLib.LowDimLinearMaximal.not_dvd_natCard_maximal_SL11_card_three`:
  `@[megatheorem_corollary]` small-field maximal-subgroup order exclusions.

## References

- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  London Mathematical Society Lecture Note Series **129**, Cambridge University Press, Cambridge,
  1990, ISBN 978-0-521-35949-8, DOI: `10.1017/CBO9780511629235`, Main Theorem, Table 3.5.A, and
  Chapter 4 (Propositions 4.1.17, 4.2.9, 4.3.6, 4.4.10, 4.5.3, 4.6.5–4.6.6, 4.7.3, 4.8.3–4.8.5).
- J. N. Bray, D. F. Holt, and C. M. Roney-Dougal, *The Maximal Subgroups of the Low-Dimensional
  Finite Classical Groups*, London Mathematical Society Lecture Note Series **407**, Cambridge
  University Press, Cambridge, 2013, ISBN 978-0-521-13860-4,
  DOI: `10.1017/CBO9781139192576`, Chapters 2 and 8, Tables 8.54–8.55 ($\mathrm{SL}_9(q)$),
  Tables 8.60–8.63 ($\mathrm{SL}_{10}(q)$), and Tables 8.70–8.71 ($\mathrm{SL}_{11}(q)$).
- M. Aschbacher, *On the maximal subgroups of the finite classical groups*, *Invent. Math.*
  **76** (1984), 469–514, DOI: `10.1007/BF01388470`.
- L. Di Martino and N. Vavilov, *$(2,3)$-generation of $\mathrm{SL}(n,q)$. II. Cases $n \ge 8$*,
  *Comm. Algebra* **24** (1996), 487–515, DOI: `10.1080/00927879608825582`.
- M. W. Liebeck and A. Shalev, *Classical groups, probabilistic methods, and the
  $(2,3)$-generation problem*, *Ann. of Math.* (2) **144** (1996), 77–125,
  DOI: `10.2307/2118584`.
- K. Zsigmondy, *Zur Theorie der Potenzreste*, *Monatsh. Math. Phys.* **3** (1892), 265–284,
  DOI: `10.1007/BF01692444`.
-/

public section

namespace PaperLib.LowDimLinearMaximal

open Matrix

section Megatheorems

/-- **Unified Kleidman–Liebeck and Bray–Holt–Roney-Dougal Maximal Subgroup Classification for
$\mathrm{SL}_n(F)$**: for every dimension $n \ge 3$, every finite field $F$, and every maximal
subgroup $M < \mathrm{SL}_n(F)$ (`IsCoatom M`), $M$ belongs either to one of the eight Aschbacher
geometric classes $\mathcal{C}_1, \dots, \mathcal{C}_8$ (`IsSLGeometricMaximal M`) with the exact
Kleidman–Liebeck structure and subgroup-order formulas, or to the residual almost simple Class
$\mathcal{S}$ (`IsSLClassS M`) with its complete Bray–Holt–Roney-Dougal classification in dimensions
$9, 10, 11$.

References:
- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  London Mathematical Society Lecture Note Series **129**, Cambridge University Press, Cambridge,
  1990, ISBN 978-0-521-35949-8, DOI: `10.1017/CBO9780511629235`, Main Theorem, Table 3.5.A, and
  Chapter 4 (Propositions 4.1.17, 4.2.9, 4.3.6, 4.4.10, 4.5.3, 4.6.5–4.6.6, 4.7.3, 4.8.3–4.8.5).
- J. N. Bray, D. F. Holt, and C. M. Roney-Dougal, *The Maximal Subgroups of the Low-Dimensional
  Finite Classical Groups*, London Mathematical Society Lecture Note Series **407**, Cambridge
  University Press, Cambridge, 2013, ISBN 978-0-521-13860-4,
  DOI: `10.1017/CBO9781139192576`, Chapters 2 and 8, Tables 8.54–8.55, 8.60–8.63, and 8.70–8.71.
- M. Aschbacher, *On the maximal subgroups of the finite classical groups*, *Invent. Math.*
  **76** (1984), 469–514, DOI: `10.1007/BF01388470`. -/
megatheorem kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL (n : ℕ) (hn : 3 ≤ n)
    (F : Type*) [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) (hM : IsCoatom M) :
    IsSLGeometricMaximal M ∨ IsSLClassS M

end Megatheorems

section LowDimClassificationCorollaries

private lemma div_sub_one_sq {q : ℕ} (hq : 2 ≤ q) : (q ^ 2 - 1) / (q - 1) = q + 1 := by
  have h : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
  rw [h, Nat.mul_div_cancel_left _ (by omega)]

private lemma div_sub_one_cube {q : ℕ} (hq : 2 ≤ q) :
    (q ^ 3 - 1) / (q - 1) = q ^ 2 + q + 1 := by
  have h : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 3 q (by omega)]; ring
  rw [h, Nat.mul_div_cancel_left _ (by omega)]

private lemma ord_mod_eleven_odd {p e : ℕ} (hp : p.Prime) (hne : 11 ≠ p) (he : 1 ≤ e)
    (hodd : Odd e) (hpow : p ^ e % 11 = 1) (hmin : ∀ k : ℕ, 0 < k → k < e → p ^ k % 11 ≠ 1) :
    (e = 1 ∧ p % 11 = 1) ∨ (e = 5 ∧ p % 11 ∈ ({3, 4, 5, 9} : Finset ℕ)) := by
  have hne0 : p % 11 ≠ 0 := fun h ↦
    hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h))
  have hlt : p % 11 < 11 := Nat.mod_lt p (by decide)
  have hpe : ∀ k : ℕ, p ^ k % 11 = (p % 11) ^ k % 11 := fun k ↦ Nat.pow_mod p k 11
  have hle : ∀ d : ℕ, 0 < d → (p % 11) ^ d % 11 = 1 → e ≤ d := fun d hd h1 ↦ by
    by_contra hgt; exact hmin d hd (by omega) ((hpe d).trans h1)
  rcases hodd with ⟨k, rfl⟩
  set a := p % 11
  interval_cases a
  · omega
  · have : 2 * k + 1 ≤ 1 := hle 1 (by decide) (by decide); exact Or.inl ⟨by omega, rfl⟩
  all_goals first
    | (have : 2 * k + 1 ≤ 5 := hle 5 (by decide) (by decide)
       have : k ≤ 2 := by omega
       interval_cases k <;> first
         | (rw [hpe] at hpow; exact absurd hpow (by decide))
         | exact Or.inr ⟨rfl, by decide⟩)
    | (have : 2 * k + 1 ≤ 10 := hle 10 (by decide) (by decide)
       have : k ≤ 4 := by omega
       interval_cases k <;> (rw [hpe] at hpow; exact absurd hpow (by decide)))

private lemma dvd_mul_reassoc {a b x y : ℕ} (c : ℕ) (hab : a ∣ b) (hx : x = a * c)
    (hy : y = b * c) : x ∣ y := by
  rw [hx, hy]; exact mul_dvd_mul_right hab c

private lemma prod_Icc_two_three (f : ℕ → ℕ) : ∏ i ∈ Finset.Icc 2 3, f i = f 2 * f 3 := by
  repeat rw [Finset.prod_Icc_succ_top (by decide)]
  simp

private lemma prod_Icc_two_five (f : ℕ → ℕ) :
    ∏ i ∈ Finset.Icc 2 5, f i = f 2 * f 3 * f 4 * f 5 := by
  repeat rw [Finset.prod_Icc_succ_top (by decide)]
  simp

private lemma prod_Icc_one_four (f : ℕ → ℕ) :
    ∏ i ∈ Finset.Icc 1 4, f i = f 1 * f 2 * f 3 * f 4 := by
  repeat rw [Finset.prod_Icc_succ_top (by decide)]
  simp

/-- **Bray–Holt–Roney-Dougal Maximal Subgroup Classification for $\mathrm{SL}_9(F)$**:
for every finite field $F$ and every maximal subgroup $M < \mathrm{SL}_9(F)$ (`IsCoatom M`),
$M$ belongs to one of the geometric ($\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3, \mathcal{C}_5,
\mathcal{C}_6, \mathcal{C}_7, \mathcal{C}_8$) or residual ($\mathcal{S}$) families classified in
Tables 8.54 and 8.55 of Bray–Holt–Roney-Dougal (2013).

Derived from `kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL` at $n = 9$. -/
@[megatheorem_corollary]
theorem brayHoltRoneyDougal_maximal_SL9 (F : Type*) [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 9) F)) (hM : IsCoatom M) :
    IsBHRDMaximalSubgroup9 M := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL 9 (by decide) F M hM with
    (hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8) | hS
  · rcases hC1 with ⟨k, hk1, hk9, hstab, hcard⟩
    interval_cases k
    · exact Or.inl ⟨Or.inl hstab, by rw [hcard]; simp [Finset.prod_Icc_succ_top]; ring⟩
    · exact Or.inr (Or.inl ⟨2, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨3, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨4, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨4, by decide, by rw [hcard]; ring⟩)
    · exact Or.inr (Or.inl ⟨3, by decide, by rw [hcard]; ring⟩)
    · exact Or.inr (Or.inl ⟨2, by decide, by rw [hcard]; ring⟩)
    · exact Or.inl ⟨Or.inr hstab, by rw [hcard]; simp [Finset.prod_Icc_succ_top]; ring⟩
  · rcases hC2 with ⟨m, t, hm, ht, hmt, _, hcard⟩
    have : m ≤ 4 := by nlinarith
    interval_cases m
    · have ht9 : t = 9 := by omega
      subst ht9; exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [hcard, slOrder_def]; simp))))
    · omega
    · have ht3 : t = 3 := by omega
      subst ht3; refine Or.inr (Or.inr (Or.inl (Or.inr (dvd_of_eq ?_))))
      rw [hcard, slOrder_def, prod_Icc_two_three, show Nat.factorial 3 = 6 by decide]; ring
    · omega
  · rcases hC3 with ⟨r, m, hr, hm, hrm, hcard⟩
    have hr3 : r = 3 := by
      have := Nat.le_of_dvd (by decide) ⟨m, hrm.symm⟩; have := hr.two_le
      interval_cases r <;> first | rfl | exact absurd hr (by decide) | omega
    subst hr3; have hm3 : m = 3 := by omega
    subst hm3; refine Or.inr (Or.inr (Or.inr (Or.inl (dvd_of_eq ?_))))
    rw [hcard, div_sub_one_cube hq2, prod_Icc_two_three]; ring
  · rcases hC4 with ⟨n₁, n₂, hn₁, hlt, hmul, _⟩
    have : n₁ = 2 := by nlinarith
    rw [this] at hmul; omega
  · rcases hC5 with ⟨q₀, r, hr, hq, hcard⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q₀, r, hr, hq, hcard ▸ dvd_rfl⟩))))
  · rcases hC6 with ⟨r, m, _, _, hr, hm, hn, _, _, _, _, (hodd | heven)⟩
    · have hdvd : r ∣ 9 := hn ▸ dvd_pow_self r (by omega)
      have hr3 : r = 3 := by
        have := Nat.le_of_dvd (by decide) hdvd; have := hr.two_le
        interval_cases r <;> first | rfl | exact absurd hr (by decide) | omega
      subst hr3
      have hm2 : m = 2 := by
        rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
        · omega
        · rfl
        · have : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) h3; omega
      subst hm2; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      rw [hodd.2.2.2.2.2 (by decide),
        show (2 ^ 7 * 3 ^ 10 * 5 : ℕ) = 9 * 3 ^ (2 * 2) * spOrder 2 3 by decide]
      exact mul_dvd_mul_right (mul_dvd_mul_right (Nat.gcd_dvd_left 9 _) _) _
    · rcases heven with ⟨rfl, _, _⟩
      have : 2 ∣ 9 := hn ▸ dvd_pow_self 2 (by omega); omega
  · rcases hC7 with ⟨d, t, hd, ht, hdt, hdvd⟩
    have hd3 : d = 3 := by
      have : d ^ 2 ≤ d ^ t := Nat.pow_le_pow_right (by omega) ht; nlinarith
    subst hd3
    have ht2 : t = 2 := by
      by_contra hne; have : 3 ^ 3 ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (by omega); omega
    subst ht2; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    have hgcd := dvd_trans (Nat.gcd_dvd_right 9 (Fintype.card F - 1))
      (dvd_pow_self (Fintype.card F - 1) (n := 2) (by decide))
    rw [slOrder_def, prod_Icc_two_three, mul_assoc] at hdvd
    exact dvd_trans hdvd (dvd_mul_reassoc _ hgcd rfl (by ring))
  · rcases hC8 with ⟨m, _, hn, _⟩ | ⟨hodd, hquad, (⟨m, _, hn, hcard⟩ | ⟨m, _, hn, _⟩)⟩ |
        ⟨q₀, hq, _, hcard⟩
    · omega
    · have : m = 4 := by omega
      subst this; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hodd, hquad, dvd_of_eq ?_⟩)))))))
      rw [hcard, spOrder_def, prod_Icc_one_four]; ring
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨q₀, hq, by rw [hcard, suOrder_nine]; exact dvd_of_eq (by ring)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hS.2.2.1 rfl)))))))))

/-- **Bray–Holt–Roney-Dougal Maximal Subgroup Classification for $\mathrm{SL}_{10}(F)$**:
for every finite field $F$ and every maximal subgroup $M < \mathrm{SL}_{10}(F)$ (`IsCoatom M`),
$M$ belongs to one of the geometric ($\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3, \mathcal{C}_4,
\mathcal{C}_5, \mathcal{C}_8$) or residual ($\mathcal{S}$) families classified in Tables 8.60 and
8.61 of Bray–Holt–Roney-Dougal (2013).

Derived from `kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL` at $n = 10$. -/
@[megatheorem_corollary]
theorem brayHoltRoneyDougal_maximal_SL10 (F : Type*) [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 10) F)) (hM : IsCoatom M) :
    IsBHRDMaximalSubgroup10 M := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL 10 (by decide) F M hM with
    (hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8) | hS
  · rcases hC1 with ⟨k, hk1, hk10, hstab, hcard⟩
    interval_cases k
    · exact Or.inl ⟨Or.inl hstab, by rw [hcard]; simp⟩
    · exact Or.inr (Or.inl ⟨2, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨3, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨4, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨5, by decide, hcard⟩)
    · exact Or.inr (Or.inl ⟨4, by decide, by rw [hcard]; ring⟩)
    · exact Or.inr (Or.inl ⟨3, by decide, by rw [hcard]; ring⟩)
    · exact Or.inr (Or.inl ⟨2, by decide, by rw [hcard]; ring⟩)
    · exact Or.inl ⟨Or.inr hstab, by rw [hcard]; simp⟩
  · rcases hC2 with ⟨m, t, hm, ht, hmt, _, hcard⟩
    have : m ≤ 5 := by nlinarith
    interval_cases m
    · have : t = 10 := by omega
      subst this; exact Or.inr (Or.inr (Or.inl (Or.inl (by rw [hcard, slOrder_def]; simp))))
    · have : t = 5 := by omega
      subst this
      exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by rw [hcard, slOrder_def]; simp)))))
    · omega
    · omega
    · have : t = 2 := by omega
      subst this; refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (dvd_of_eq ?_)))))
      rw [hcard, slOrder_def, prod_Icc_two_five, Nat.factorial_two]; ring
  · rcases hC3 with ⟨r, m, hr, hm, hrm, hcard⟩
    have := Nat.le_of_dvd (by decide) ⟨m, hrm.symm⟩; have := hr.two_le
    interval_cases r
    · have : m = 5 := by omega
      subst this; refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (dvd_of_eq ?_)))))
      rw [hcard, div_sub_one_sq hq2, prod_Icc_two_five]; ring
    · omega
    · exact absurd hr (by decide)
    · have : m = 2 := by omega
      subst this; exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by rw [hcard]; simp)))))
    all_goals first | exact absurd hr (by decide) | omega
  · rcases hC4 with ⟨n₁, n₂, hn₁, hlt, hmul, hdvd⟩
    have hn1 : n₁ = 2 := by nlinarith
    subst hn1; have hn2 : n₂ = 5 := by omega
    subst hn2; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [slOrder_def, slOrder_def, prod_Icc_two_five, Finset.Icc_self, Finset.prod_singleton] at hdvd
    convert hdvd using 1; ring
  · rcases hC5 with ⟨q₀, r, hr, hq, hcard⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q₀, r, hr, hq, hcard ▸ dvd_rfl⟩)))))
  · rcases hC6 with ⟨r, m, _, _, hr, hm, hn, _⟩
    have hdvd : r ∣ 10 := hn ▸ dvd_pow_self r (by omega)
    have := Nat.le_of_dvd (by decide) hdvd; have := hr.two_le
    interval_cases r
    · rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | rfl | h4
      · omega
      · omega
      · omega
      · have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h4; omega
    · omega
    · exact absurd hr (by decide)
    · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
      · omega
      · have : 5 ^ 2 ≤ 5 ^ m := Nat.pow_le_pow_right (by decide) h2; omega
    all_goals first | exact absurd hr (by decide) | omega
  · rcases hC7 with ⟨d, t, hd, ht, hdt, _⟩
    have hd3 : d = 3 := by
      have : d ^ 2 ≤ d ^ t := Nat.pow_le_pow_right (by omega) ht; nlinarith
    subst hd3
    rcases (show t = 2 ∨ 3 ≤ t by omega) with rfl | h3
    · omega
    · have : 3 ^ 3 ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) h3; omega
  · rcases hC8 with ⟨m, _, hn, hcard⟩ | ⟨_, _, (⟨m, _, hn, _⟩ | ⟨m, _, hn, hor⟩)⟩ |
        ⟨q₀, hq, hherm, hcard⟩
    · have : m = 5 := by omega
      subst this; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
      rw [hcard, spOrder_def, Finset.prod_Icc_succ_top (by decide), prod_Icc_one_four]
      exact dvd_mul_reassoc _ (Nat.gcd_dvd_gcd_of_dvd_left _ (by decide : 5 ∣ 10)) rfl (by ring)
    · omega
    · have : m = 5 := by omega
      subst this; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
      have h20 : 2 * Nat.gcd 10 (Fintype.card F - 1) ∣ 20 :=
        mul_dvd_mul_left 2 (Nat.gcd_dvd_left 10 _)
      rcases hor with hdvd | hdvd
      · left; rw [prod_Icc_one_four, mul_assoc, mul_assoc] at hdvd
        exact dvd_trans hdvd (dvd_mul_reassoc _ h20 rfl (by ring))
      · right; rw [prod_Icc_one_four, mul_assoc, mul_assoc] at hdvd
        exact dvd_trans hdvd (dvd_mul_reassoc _ h20 rfl (by ring))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨q₀, hq, hherm, by rw [hcard, suOrder_ten]; exact dvd_of_eq (by ring)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (hS.2.2.2.1 rfl)))))))))

/-- **Bray–Holt–Roney-Dougal Maximal Subgroup Order Classification for $\mathrm{SL}_{11}(F)$**:
for every finite field $F$ and every maximal subgroup $M < \mathrm{SL}_{11}(F)$ (`IsCoatom M`),
the order $|M|$ satisfies one of the 14 maximal subgroup order formulas from Tables 8.70 and 8.71 of
Bray–Holt–Roney-Dougal (2013).

Derived from `kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL` at $n = 11$. -/
@[megatheorem_corollary]
theorem brayHoltRoneyDougal_maximal_SL11 (F : Type*) [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 11) F)) (hM : IsCoatom M) :
    IsMaximalSubgroupOrder11 (Fintype.card F) (Nat.card M) := by
  rcases kleidmanLiebeck_brayHoltRoneyDougal_maximal_SL 11 (by decide) F M hM with
    (hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8) | hS
  · rcases hC1 with ⟨k, hk1, hk11, _, hcard⟩
    have hcase : ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
        Nat.card M = Fintype.card F ^ 55 * (Fintype.card F - 1) *
          (∏ i ∈ Finset.Icc 2 j, (Fintype.card F ^ i - 1)) *
          (∏ i ∈ Finset.Icc 2 (11 - j), (Fintype.card F ^ i - 1)) →
        IsMaximalSubgroupOrder11 (Fintype.card F) (Nat.card M) := by
      intro j hj1 hj5 hjcard; rw [hjcard]; interval_cases j
      · convert IsMaximalSubgroupOrder11.case1 (q := Fintype.card F) using 1
        rw [maxSubgroupOrder11Case1_def]; simp [Finset.prod_Icc_succ_top]; ring
      · convert IsMaximalSubgroupOrder11.case2 (q := Fintype.card F) using 1
        rw [maxSubgroupOrder11Case2_def]; simp [Finset.prod_Icc_succ_top]; ring
      · convert IsMaximalSubgroupOrder11.case3 (q := Fintype.card F) using 1
        rw [maxSubgroupOrder11Case3_def]; simp [Finset.prod_Icc_succ_top]; ring
      · convert IsMaximalSubgroupOrder11.case4 (q := Fintype.card F) using 1
        rw [maxSubgroupOrder11Case4_def]; simp [Finset.prod_Icc_succ_top]; ring
      · convert IsMaximalSubgroupOrder11.case5 (q := Fintype.card F) using 1
        rw [maxSubgroupOrder11Case5_def]; simp [Finset.prod_Icc_succ_top]; ring
    by_cases hk5 : k ≤ 5
    · exact hcase k hk1 hk5 hcard
    · exact hcase (11 - k) (by omega) (by omega) (by
        rw [hcard, show 11 - (11 - k) = k by omega]; ring)
  · rcases hC2 with ⟨m, t, hm, ht, hmt, hq5, hcard⟩
    have hm1 : m = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp ⟨t, hmt.symm⟩ with rfl | rfl
      · rfl
      · omega
    subst hm1; have ht11 : t = 11 := by omega
    subst ht11; rw [hcard]; convert IsMaximalSubgroupOrder11.case6 (hq5 rfl) using 1
    have h1 : slOrder 1 (Fintype.card F) = 1 := by rw [slOrder_def]; simp
    rw [maxSubgroupOrder11Case6_def, h1, one_pow, mul_one,
      show Nat.factorial 11 = 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 * 11 by decide]
  · rcases hC3 with ⟨r, m, hr, hm, hrm, hcard⟩
    have hr11 : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp ⟨m, hrm.symm⟩
    subst hr11; have hm1 : m = 1 := by omega
    subst hm1; rw [hcard]; convert IsMaximalSubgroupOrder11.case7 (q := Fintype.card F) using 1
    rw [maxSubgroupOrder11Case7_def]; simp
  · rcases hC4 with ⟨n₁, n₂, hn₁, hlt, hmul, _⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp ⟨n₂, hmul.symm⟩ with h1 | h11
    · omega
    · rw [h11] at hmul; omega
  · rcases hC5 with ⟨q₀, r, hr, hq, hcard⟩
    rw [hcard]; convert IsMaximalSubgroupOrder11.case8 q₀ r hr hq using 1
    rw [hq, maxSubgroupOrder11Case8_def, slOrder_def]; simp [Finset.prod_Icc_succ_top]; ring
  · rcases hC6 with ⟨r, m, p, e, hr, hm, hn, hp, hne, he, hq, (hodd | heven)⟩
    · have hr11 : r = 11 :=
        (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hn ▸ dvd_pow_self r (by omega))
      subst hr11
      have hm1 : m = 1 := by
        by_contra hne1; have : 11 ^ 2 ≤ 11 ^ m := Nat.pow_le_pow_right (by decide) (by omega); omega
      subst hm1
      have hord := ord_mod_eleven_odd hp hne he hodd.2.1 hodd.2.2.1 hodd.2.2.2.1
      have hdvd11 : 11 ∣ Fintype.card F - 1 := by
        have hqpos : 1 ≤ Fintype.card F := by rw [hq]; exact Nat.one_le_pow e p hp.pos
        have hmod : Fintype.card F % 11 = 1 := hq.symm ▸ hodd.2.2.1
        omega
      have hval : Nat.card M = maxSubgroupOrder11Case9 := by
        rw [hodd.2.2.2.2.2 (by decide), Nat.gcd_eq_left hdvd11, maxSubgroupOrder11Case9_def]; decide
      rw [hval]; refine IsMaximalSubgroupOrder11.case9 p hp ?_
      rcases hord with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
      · exact Or.inl ⟨by simpa using hq, hmod⟩
      · exact Or.inr ⟨hq, hmod⟩
    · rcases heven with ⟨rfl, _, _⟩
      have : 2 ∣ 11 := hn ▸ dvd_pow_self 2 (by omega); omega
  · rcases hC7 with ⟨d, t, hd, ht, hdt, _⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp (hdt ▸ dvd_pow_self d (by omega)) with
      rfl | rfl
    · omega
    · have : 11 ^ 2 ≤ 11 ^ t := Nat.pow_le_pow_right (by decide) ht; omega
  · rcases hC8 with ⟨m, _, hn, _⟩ | ⟨hodd, _, (⟨m, _, hn, hcard⟩ | ⟨m, _, hn, _⟩)⟩ |
        ⟨q₀, hq, _, hcard⟩
    · omega
    · have : m = 5 := by omega
      subst this; rw [hcard]; convert IsMaximalSubgroupOrder11.case10 hodd using 1
      rw [maxSubgroupOrder11Case10_def, spOrder_def]; simp [Finset.prod_Icc_succ_top]; ring
    · omega
    · rw [hcard]; convert IsMaximalSubgroupOrder11.case11 q₀ hq using 1
      rw [maxSubgroupOrder11Case11_def, suOrder_eleven]; ring
  · rcases hS.2.2.2.2 rfl with ⟨hp, hmod, hne, hcard⟩ | ⟨hp, hmod, hcard⟩ | ⟨hq2, hcard⟩
    · exact hcard ▸ IsMaximalSubgroupOrder11.case12 hp hmod hne
    · exact hcard ▸ IsMaximalSubgroupOrder11.case13 hp hmod
    · exact hcard ▸ IsMaximalSubgroupOrder11.case14 hq2

end LowDimClassificationCorollaries

section StandardLeanAxiomsArithmeticHelpers

private lemma prime_dvd_finset_prod_iff {ι : Type*} {r : ℕ} (hr : r.Prime) (s : Finset ι)
    (f : ι → ℕ) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hr.not_dvd_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private lemma zsigmondy_dvd_reduced_eight {q r : ℕ}
    (hr : Nat.IsZsigmondyPrime q 8 r) :
    r ∣ (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) := by
  split_ifs with h
  · have hr_odd : r ≠ 2 := hr.ne_two_of_two_le (by decide)
    have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr.prime Nat.prime_two).mpr hr_odd
    have heven : 2 ∣ q ^ 8 - 1 := by rcases h with rfl | rfl <;> decide
    have hmul : r ∣ 2 * ((q ^ 8 - 1) / 2) := by rw [Nat.mul_div_cancel' heven]; exact hr.dvd
    exact hcop.dvd_of_dvd_mul_left hmul
  · exact hr.dvd

private lemma zsigmondy_dvd_reduced_nine {q r : ℕ}
    (hr : Nat.IsZsigmondyPrime q 9 r) :
    r ∣ (if q = 3 ∨ q = 7 then (q ^ 9 - 1) / 2 else q ^ 9 - 1) := by
  split_ifs with h
  · have hr_odd : r ≠ 2 := hr.ne_two_of_two_le (by decide)
    have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr.prime Nat.prime_two).mpr hr_odd
    have heven : 2 ∣ q ^ 9 - 1 := by rcases h with rfl | rfl <;> decide
    have hmul : r ∣ 2 * ((q ^ 9 - 1) / 2) := by rw [Nat.mul_div_cancel' heven]; exact hr.dvd
    exact hcop.dvd_of_dvd_mul_left hmul
  · exact hr.dvd

private lemma zsigmondy_ge_seventeen {q r : ℕ} (hr : Nat.IsZsigmondyPrime q 8 r) : 17 ≤ r := by
  have h8 : 8 ∣ r - 1 := hr.dvd_sub_one
  have hlt : 8 < r := hr.lt_prime
  rcases h8 with ⟨k, hk⟩
  have hne9 : r ≠ 9 := fun h ↦ by have := hr.prime; rw [h] at this; exact absurd this (by decide)
  omega

private lemma zsigmondy_ge_nineteen {q r : ℕ} (hr : Nat.IsZsigmondyPrime q 9 r) : 19 ≤ r := by
  have h9 : 9 ∣ r - 1 := hr.dvd_sub_one
  have hlt : 9 < r := hr.lt_prime
  rcases h9 with ⟨k, hk⟩
  have hne10 : r ≠ 10 := fun h ↦ by
    have := hr.prime; rw [h] at this; exact absurd this (by decide)
  omega

private lemma zsigmondy_not_dvd_pow_add_one {a n r k : ℕ}
    (hr : Nat.IsZsigmondyPrime a n r) (hkpos : 0 < k) (hk2 : 2 * k < n) :
    ¬ r ∣ a ^ k + 1 := by
  intro hdvd
  have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a hr.one_le
  have hsq : a ^ (2 * k) - 1 = (a ^ k - 1) * (a ^ k + 1) := by
    zify [h1, Nat.one_le_pow (2 * k) a hr.one_le]
    rw [pow_mul']; ring
  exact hr.not_dvd_of_lt (by omega) hk2 (hsq ▸ dvd_mul_of_dvd_right hdvd _)

private lemma zsigmondy_not_dvd_of_lt {r m : ℕ} (hm0 : 0 < m) (hmn : m < r) : ¬ r ∣ m :=
  fun hdvd ↦ absurd (Nat.le_of_dvd hm0 hdvd) (by omega)

private lemma zsigmondy_not_dvd_prod_Icc {q n r a b : ℕ}
    (hr : Nat.IsZsigmondyPrime q n r) (ha : 1 ≤ a) (hb : b < n) :
    ¬ r ∣ ∏ i ∈ Finset.Icc a b, (q ^ i - 1) := by
  intro hdvd
  rw [prime_dvd_finset_prod_iff hr.prime] at hdvd
  rcases hdvd with ⟨i, hi, hidvd⟩
  rw [Finset.mem_Icc] at hi
  exact hr.not_dvd_of_lt (by omega) (by omega) hidvd

private lemma zsigmondy_not_dvd_pow_base {q n r e : ℕ} (hr : Nat.IsZsigmondyPrime q n r) :
    ¬ r ∣ q ^ e :=
  fun hdvd ↦ hr.not_dvd_base (hr.prime.dvd_of_dvd_pow hdvd)

private lemma zsigmondy_pow_nine_not_dvd_pow_ten {q r : ℕ} (hr : Nat.IsZsigmondyPrime q 9 r) :
    ¬ r ∣ q ^ 10 - 1 := fun hdvd ↦ by
  have h1 : 9 ∣ 10 := hr.dvd_pow_sub_one_iff_dvd.mp hdvd
  omega

private lemma zsigmondy_pow_eight_not_dvd_pow_nine {q r : ℕ} (hr : Nat.IsZsigmondyPrime q 8 r) :
    ¬ r ∣ q ^ 9 - 1 := fun hdvd ↦ by
  have h1 : 8 ∣ 9 := hr.dvd_pow_sub_one_iff_dvd.mp hdvd
  omega

private lemma zsigmondy_not_dvd_factorial {r m : ℕ} (hr : r.Prime) (hm : m < r) :
    ¬ r ∣ Nat.factorial m := by
  induction m with
  | zero => exact hr.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
    · exact ih (by omega) h2

end StandardLeanAxiomsArithmeticHelpers

section StandardLeanAxiomsWitnesses

/-- Base-case witness (under standard Lean axioms) for $\mathrm{SL}_{11}(F)$: for every finite field
$F$, the coordinate-line stabilizer `coordLineStab 10 F` is a maximal subgroup of
$\mathrm{SL}_{11}(F)$ whose cardinality satisfies `IsMaximalSubgroupOrder11`. -/
theorem base_case_maximal_SL11 (F : Type*) [Field F] [Fintype F] :
    IsCoatom (coordLineStab 10 F) ∧
      IsMaximalSubgroupOrder11 (Fintype.card F) (Nat.card (coordLineStab 10 F)) :=
  base_case_isMaximalSubgroupOrder11 F

/-- Hypothesis-sharpness witness (under standard Lean axioms) for every finite field $F$: the
trivial subgroup $\bot \le \mathrm{SL}_{11}(F)$ has cardinality $1$, which violates
`IsMaximalSubgroupOrder11`, showing that dropping `IsCoatom M` breaks
`brayHoltRoneyDougal_maximal_SL11`. -/
theorem not_isMaximalSubgroupOrder11_bot_of_field (F : Type*) [Field F] [Fintype F] :
    ¬ IsMaximalSubgroupOrder11 (Fintype.card F)
        (Nat.card (⊥ : Subgroup (SpecialLinearGroup (Fin 11) F))) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hpow_ne_one : ∀ {a k : ℕ}, 2 ≤ a → 1 ≤ k → a ^ k ≠ 1 := fun {a k} ha hk heq ↦ by
    have hle : 2 ^ 1 ≤ a ^ k := le_trans (Nat.pow_le_pow_right (by omega) hk)
      (Nat.pow_le_pow_left ha k)
    omega
  rw [Subgroup.card_bot, isMaximalSubgroupOrder11_iff]
  rintro (h | h | h | h | h | ⟨_, h⟩ | h | ⟨q₀, r, hr, hq, h⟩ | ⟨_, h⟩ |
      ⟨_, h⟩ | ⟨q₀, hq, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
  · simp only [maxSubgroupOrder11Case1_def, mul_assoc] at h
    exact hpow_ne_one hq2 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · simp only [maxSubgroupOrder11Case2_def, mul_assoc] at h
    exact hpow_ne_one hq2 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · simp only [maxSubgroupOrder11Case3_def, mul_assoc] at h
    exact hpow_ne_one hq2 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · simp only [maxSubgroupOrder11Case4_def, mul_assoc] at h
    exact hpow_ne_one hq2 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · simp only [maxSubgroupOrder11Case5_def, mul_assoc] at h
    exact hpow_ne_one hq2 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · simp only [maxSubgroupOrder11Case6_def, mul_assoc] at h
    exact absurd (Nat.eq_one_of_mul_eq_one_right h.symm) (by decide)
  · have hdvd : 11 ∣ 1 := ⟨_, h⟩
    exact absurd hdvd (by decide)
  · have hq0 : 2 ≤ q₀ := by
      by_contra hlt; push Not at hlt; interval_cases q₀
      · rw [zero_pow hr.ne_zero] at hq; omega
      · rw [one_pow] at hq; omega
    simp only [maxSubgroupOrder11Case8_def, mul_assoc] at h
    exact hpow_ne_one hq0 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · rw [maxSubgroupOrder11Case9_def] at h; exact absurd h (by decide)
  · simp only [maxSubgroupOrder11Case10_def, mul_assoc] at h
    have h1 := Nat.eq_one_of_mul_eq_one_left h.symm
    exact hpow_ne_one hq2 (by decide) (Nat.eq_one_of_mul_eq_one_right h1)
  · have hq0 : 2 ≤ q₀ := by
      by_contra hlt; push Not at hlt; interval_cases q₀ <;> simp at hq <;> omega
    simp only [maxSubgroupOrder11Case11_def, mul_assoc] at h
    exact hpow_ne_one hq0 (by decide) (Nat.eq_one_of_mul_eq_one_right h.symm)
  · simp only [maxSubgroupOrder11Case12_def, mul_assoc] at h
    exact absurd (Nat.eq_one_of_mul_eq_one_right h.symm) (by decide)
  · simp only [maxSubgroupOrder11Case13_def, mul_assoc] at h
    exact absurd (Nat.eq_one_of_mul_eq_one_right h.symm) (by decide)
  · rw [maxSubgroupOrder11Case14_def] at h; exact absurd h (by decide)

end StandardLeanAxiomsWitnesses

section MegatheoremCorollaries

private lemma zsigmondy_prime_pow_of_field {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 8 ≤ m) :
    ∃ (p e r : ℕ), p.Prime ∧ 1 ≤ e ∧ Fintype.card F = p ^ e ∧
      Nat.IsZsigmondyPrime p (m * e) r ∧ Nat.IsZsigmondyPrime (Fintype.card F) m r := by
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hk1 : 1 ≤ (k : ℕ) := k.pos
  have hmk : 8 ≤ m * (k : ℕ) := by nlinarith
  obtain ⟨r, hr⟩ := Nat.exists_isZsigmondyPrime_of_not_isZsigmondyException
    (q := ringChar F) (N := m * (k : ℕ)) hp.two_le (by omega) (by
      rw [Nat.isZsigmondyException_iff]; rintro (⟨h2, _⟩ | ⟨h6, _⟩) <;> omega)
  have hr_q : Nat.IsZsigmondyPrime (Fintype.card F) m r := by
    refine ⟨Fintype.card_pos, by omega, hr.prime, ?_, fun j hj0 hjm hdvd ↦ ?_⟩
    · rw [hcard, ← pow_mul, mul_comm]; exact hr.dvd
    · rw [hcard, ← pow_mul, mul_comm] at hdvd
      exact hr.not_dvd_of_lt (by nlinarith) (by nlinarith) hdvd
  exact ⟨ringChar F, (k : ℕ), r, hp, hk1, hcard, hr, hr_q⟩

private lemma not_zsigmondy_dvd_subfield_order {p e q₀ s n m r : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hq_pe : p ^ e = q₀ ^ s)
    (hr_pe : Nat.IsZsigmondyPrime p (m * e) r)
    (hmn : n = m + 1) (hm : 8 ≤ m) (hr_gt : n < r) :
    ¬ r ∣ q₀ ^ (n * m / 2) * (∏ j ∈ Finset.Icc 2 n, (q₀ ^ j - 1)) *
      Nat.gcd n ((p ^ e - 1) / (q₀ - 1)) := by
  intro hdvd
  have hq0_dvd_pe : q₀ ∣ p ^ e := ⟨q₀ ^ (s - 1), by
    rw [hq_pe, ← pow_succ', Nat.sub_add_cancel hs.pos]⟩
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hq0_dvd_pe
  have hsa : a * s = e := by
    rw [ha, ← pow_mul] at hq_pe
    exact (Nat.pow_right_injective hp.two_le hq_pe).symm
  have hq0_not : ¬ r ∣ q₀ := fun h ↦ by
    rw [ha] at h
    exact hr_pe.not_dvd_base (hr_pe.prime.dvd_of_dvd_pow h)
  rcases hr_pe.prime.dvd_mul.mp hdvd with h1 | hgcd
  · rcases hr_pe.prime.dvd_mul.mp h1 with hpow | hprod
    · exact hq0_not (hr_pe.prime.dvd_of_dvd_pow hpow)
    · rw [prime_dvd_finset_prod_iff hr_pe.prime] at hprod
      rcases hprod with ⟨j, hj, hjdvd⟩
      rw [Finset.mem_Icc] at hj
      rw [ha, ← pow_mul] at hjdvd
      have ha1 : 1 ≤ a := by
        by_contra h0; push Not at h0
        have ha0 : a = 0 := by omega
        rw [ha0, zero_mul] at hsa
        have hpos : 0 < m * e := hr_pe.pos
        rw [← hsa, mul_zero] at hpos
        omega
      have hs2 : 2 ≤ s := hs.two_le
      have hja_pos : 0 < a * j := by nlinarith
      have hja_lt : a * j < m * e := by rw [← hsa]; nlinarith
      exact hr_pe.not_dvd_of_lt hja_pos hja_lt hjdvd
  · have hdvd_n : r ∣ n := dvd_trans hgcd (Nat.gcd_dvd_left _ _)
    exact zsigmondy_not_dvd_of_lt (by omega) hr_gt hdvd_n

/-- **Zsigmondy-order maximal-subgroup dichotomy for $\mathrm{SL}_9(F)$**: for every finite field
$F$ of cardinality $q = |F|$ and every maximal subgroup $M < \mathrm{SL}_9(F)$, either $M$
stabilizes a $1$-dimensional subspace or hyperplane of $F^9$, or $M$ has no element of order
$Q_8(q) = q^8 - 1$ (or $(q^8 - 1)/2$ when $q \in \{3, 7\}$). -/
@[megatheorem_corollary]
theorem maximal_SL9_stabilizes_or_orderOf_ne {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 9) F)) (hM : IsCoatom M) :
    StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 8 ∨
      ∀ g ∈ M, orderOf g ≠ (if Fintype.card F = 3 ∨ Fintype.card F = 7 then
        (Fintype.card F ^ 8 - 1) / 2 else Fintype.card F ^ 8 - 1) := by
  set q := Fintype.card F
  have hq2_ge : 2 ≤ q := Fintype.one_lt_card (α := F)
  obtain ⟨p, e, r, hp, _, hq_pe, hr_pe, hr⟩ := zsigmondy_prime_pow_of_field (F := F) (m := 8)
    (by decide)
  have hr17 : 17 ≤ r := zsigmondy_ge_seventeen hr
  have hrQ : r ∣ (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) :=
    zsigmondy_dvd_reduced_eight hr
  have hnot_elem : ¬ r ∣ Nat.card M →
      ∀ g ∈ M, orderOf g ≠ (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) := by
    intro hnr g hg hord
    exact hnr (dvd_trans (hord ▸ hrQ) (M.orderOf_dvd_natCard hg))
  have hnot_elem_lt : Nat.card M < (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) →
      ∀ g ∈ M, orderOf g ≠ (if q = 3 ∨ q = 7 then (q ^ 8 - 1) / 2 else q ^ 8 - 1) := by
    intro hlt g hg hord
    have hpos : 0 < Nat.card M := Nat.card_pos_iff.mpr ⟨⟨1, M.one_mem⟩, inferInstance⟩
    have hle := Nat.le_of_dvd hpos (hord ▸ M.orderOf_dvd_natCard hg)
    omega
  rcases brayHoltRoneyDougal_maximal_SL9 F M hM with
    ⟨hstab, _⟩ | ⟨k, hk, hcard⟩ | (hdvd | hdvd) | hcard | ⟨q₀, s, hs, hqeq, hcard⟩ |
    hdvd | hdvd | ⟨hodd, hQform, _⟩ | ⟨q₀, hqeq, hcard⟩ |
    (hdvd | ⟨hq4', hdvd⟩ | hdvd | hdvd | hle11)
  · rcases hstab with h1 | h8
    · exact Or.inl h1
    · exact Or.inr (Or.inl h8)
  · right; right; refine hnot_elem ?_; rw [hcard]
    intro hrM
    have hk_le : k ≤ 4 ∧ 9 - k ≤ 7 := by fin_cases hk <;> decide
    rcases hr.prime.dvd_mul.mp hrM with h1 | h2
    · rcases hr.prime.dvd_mul.mp h1 with h1a | h1b
      · rcases hr.prime.dvd_mul.mp h1a with hpow | hq1
        · exact zsigmondy_not_dvd_pow_base hr hpow
        · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide) (by simpa [pow_one] using hq1)
      · exact zsigmondy_not_dvd_prod_Icc hr (by decide) (by omega) h1b
    · exact zsigmondy_not_dvd_prod_Icc hr (by decide) (by omega) h2
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with hfac | hpow
    · exact zsigmondy_not_dvd_factorial hr.prime (by omega) hfac
    · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide)
        (by simpa [pow_one] using hr.prime.dvd_of_dvd_pow hpow)
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | h2
    · rcases hr.prime.dvd_mul.mp h1 with h6 | hq1
      · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h6
      · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide)
          (by simpa [pow_one] using hr.prime.dvd_of_dvd_pow hq1)
    · have h2' := hr.prime.dvd_of_dvd_pow h2
      rcases hr.prime.dvd_mul.mp h2' with h2a | hq3'
      · rcases hr.prime.dvd_mul.mp h2a with hpow | hq2'
        · exact zsigmondy_not_dvd_pow_base hr hpow
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq2'
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq3'
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hcard) with h1 | hq9
    · rcases hr.prime.dvd_mul.mp h1 with h1a | hq6
      · rcases hr.prime.dvd_mul.mp h1a with h1b | hpow
        · rcases hr.prime.dvd_mul.mp h1b with h3 | hpoly
          · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h3
          · have hq3_dvd : r ∣ q ^ 3 - 1 := by
              have h1' : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
                zify [show 1 ≤ q by omega, Nat.one_le_pow 3 q (by omega)]; ring
              exact h1' ▸ dvd_mul_of_dvd_right hpoly _
            exact hr.not_dvd_of_lt (by decide) (by decide) hq3_dvd
        · exact zsigmondy_not_dvd_pow_base hr hpow
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq6
    · exact zsigmondy_pow_eight_not_dvd_pow_nine hr hq9
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hcard
    rw [hq_pe] at hdiv
    exact not_zsigmondy_dvd_subfield_order hp hs (hq_pe.symm.trans hqeq) hr_pe rfl (by decide)
      (by omega) hdiv
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hdvd
    rcases hr.prime.dvd_mul.mp hdiv with h1 | h5
    · rcases hr.prime.dvd_mul.mp h1 with h2 | h3
      · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) (hr.prime.dvd_of_dvd_pow h2)
      · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) (hr.prime.dvd_of_dvd_pow h3)
    · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h5
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hdvd
    rcases hr.prime.dvd_mul.mp hdiv with h1 | hq3'
    · rcases hr.prime.dvd_mul.mp h1 with h1a | hq2'
      · rcases hr.prime.dvd_mul.mp h1a with h1b | hq1
        · rcases hr.prime.dvd_mul.mp h1b with h2 | hpow
          · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h2
          · exact zsigmondy_not_dvd_pow_base hr hpow
        · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide)
            (by simpa [pow_one] using hr.prime.dvd_of_dvd_pow hq1)
      · exact hr.not_dvd_of_lt (by decide) (by decide) (hr.prime.dvd_of_dvd_pow hq2')
    · exact hr.not_dvd_of_lt (by decide) (by decide) (hr.prime.dvd_of_dvd_pow hq3')
  · right; right; intro g hg
    exact not_orderOf_eq_reduced_eight_of_preservesQuadraticForm hodd hQform hg
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hcard
    have hq0_not : ¬ r ∣ q₀ := fun h ↦ hr.not_dvd_base (hqeq ▸ dvd_pow h (by decide))
    have hq0_pos : 1 ≤ q₀ := by
      by_contra hlt; push Not at hlt
      have h0 : q₀ = 0 := by omega
      rw [h0] at hqeq; simp at hqeq
    have hqeq' : q = q₀ ^ 2 := hqeq
    have hodd_add : ∀ k : ℕ, 0 < k → k ≤ 9 → k ≠ 8 → ¬ r ∣ q₀ ^ k + 1 := fun k hk0 hk9 hk8 h ↦ by
      have hsq : q ^ k - 1 = (q₀ ^ k - 1) * (q₀ ^ k + 1) := by
        rw [hqeq', ← pow_mul, mul_comm 2 k, pow_mul]
        have h1 : 1 ≤ (q₀ ^ k) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow k q₀ hq0_pos)
        zify [Nat.one_le_pow k q₀ hq0_pos, h1]
        ring
      have h8k : 8 ∣ k := hr.dvd_pow_sub_one_iff_dvd.mp (hsq ▸ dvd_mul_of_dvd_right h _)
      rcases h8k with ⟨t, rfl⟩
      omega
    have heven_sub : ∀ k : ℕ, 0 < k → k < 8 → ¬ r ∣ q₀ ^ (2 * k) - 1 := fun k hk0 hk8 h ↦ by
      rw [pow_mul, ← hqeq'] at h
      exact hr.not_dvd_of_lt hk0 hk8 h
    rcases hr.prime.dvd_mul.mp hdiv with h1 | h9p
    · rcases hr.prime.dvd_mul.mp h1 with h2 | h8m
      · rcases hr.prime.dvd_mul.mp h2 with h3 | h7p
        · rcases hr.prime.dvd_mul.mp h3 with h4 | h6m
          · rcases hr.prime.dvd_mul.mp h4 with h5 | h5p
            · rcases hr.prime.dvd_mul.mp h5 with h6 | h4m
              · rcases hr.prime.dvd_mul.mp h6 with h7 | h3p
                · rcases hr.prime.dvd_mul.mp h7 with h8 | h2m
                  · rcases hr.prime.dvd_mul.mp h8 with hgcd | hpow
                    · exact zsigmondy_not_dvd_of_lt (by decide) (by omega)
                        (dvd_trans hgcd (Nat.gcd_dvd_left _ _))
                    · exact hq0_not (hr.prime.dvd_of_dvd_pow hpow)
                  · exact heven_sub 1 (by decide) (by decide) h2m
                · exact hodd_add 3 (by decide) (by decide) (by decide) h3p
              · exact heven_sub 2 (by decide) (by decide) h4m
            · exact hodd_add 5 (by decide) (by decide) (by decide) h5p
          · exact heven_sub 3 (by decide) (by decide) h6m
        · exact hodd_add 7 (by decide) (by decide) (by decide) h7p
      · exact heven_sub 4 (by decide) (by decide) h8m
    · exact hodd_add 9 (by decide) (by decide) (by decide) h9p
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hdvd
    rcases hr.prime.dvd_mul.mp hdiv with h1 | hq6m
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq4m
      · rcases hr.prime.dvd_mul.mp h2 with h36 | hpow
        · have h36' : 36 = 2 ^ 2 * 3 ^ 2 := by decide
          rw [h36'] at h36
          rcases hr.prime.dvd_mul.mp h36 with h2p | h3p
          · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) (hr.prime.dvd_of_dvd_pow h2p)
          · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) (hr.prime.dvd_of_dvd_pow h3p)
        · exact zsigmondy_not_dvd_pow_base hr hpow
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq4m
    · exact hr.not_dvd_of_lt (by decide) (by decide) hq6m
  · right; right
    intro g hg hord
    have h257 : 257 ∣ Nat.card M := by
      have h65535 : orderOf g = 65535 := by simpa [q, hq4'] using hord
      exact dvd_trans (by decide : 257 ∣ 65535) (h65535 ▸ M.orderOf_dvd_natCard hg)
    exact absurd (dvd_trans h257 hdvd) (by decide)
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hdvd
    rcases hr.prime.dvd_mul.mp hdiv with h1 | h3420
    · rcases hr.prime.dvd_mul.mp h1 with hgcd | h2
      · exact zsigmondy_not_dvd_of_lt (by decide) (by omega)
          (dvd_trans hgcd (Nat.gcd_dvd_left _ _))
      · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h2
    · have h8 : 8 ∣ r - 1 := hr.dvd_sub_one
      have hfact : 3420 = 2 ^ 2 * 3 ^ 2 * 5 * 19 := by decide
      rw [hfact] at h3420
      rcases hr.prime.dvd_mul.mp h3420 with h1 | h19
      · rcases hr.prime.dvd_mul.mp h1 with h2 | h5
        · rcases hr.prime.dvd_mul.mp h2 with h2' | h3'
          · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) (hr.prime.dvd_of_dvd_pow h2')
          · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) (hr.prime.dvd_of_dvd_pow h3')
        · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h5
      · have hr19 : r = 19 := (Nat.prime_dvd_prime_iff_eq hr.prime (by decide)).mp h19
        rw [hr19] at h8; exact absurd h8 (by decide)
  · right; right
    by_cases hq2' : Fintype.card F = 2
    · intro g hg hord
      have h5 : 5 ∣ Nat.card M := by
        have h255 : orderOf g = 255 := by simpa [q, hq2'] using hord
        exact dvd_trans (by decide : 5 ∣ 255) (h255 ▸ M.orderOf_dvd_natCard hg)
      have hdiv := dvd_trans h5 hdvd
      rw [hq2'] at hdiv
      exact absurd hdiv (by decide)
    · by_cases hq3' : Fintype.card F = 3
      · refine hnot_elem fun hrM ↦ ?_
        have hr41 : r = 41 := by
          have hdvd3 : r ∣ Fintype.card F ^ 8 - 1 := hr.dvd
          rw [hq3'] at hdvd3
          have hfact : 3 ^ 8 - 1 = 2 ^ 5 * 5 * 41 := by decide
          rw [hfact] at hdvd3
          rcases hr.prime.dvd_mul.mp hdvd3 with h1 | h41
          · rcases hr.prime.dvd_mul.mp h1 with h2 | h5
            · exact absurd (hr.prime.dvd_of_dvd_pow h2)
                (zsigmondy_not_dvd_of_lt (by decide) (by omega))
            · exact absurd h5 (zsigmondy_not_dvd_of_lt (by decide) (by omega))
          · exact (Nat.prime_dvd_prime_iff_eq hr.prime (by decide)).mp h41
        have hdiv := dvd_trans hrM hdvd
        rw [hr41, hq3'] at hdiv
        exact absurd hdiv (by decide)
      · refine hnot_elem_lt ?_
        have hle_M : Nat.card M ≤ Nat.gcd 9 (Fintype.card F - 1) * 2 * 2448 := by
          have hpos : 0 < Nat.gcd 9 (Fintype.card F - 1) * 2 * 2448 := by
            have : 0 < Nat.gcd 9 (Fintype.card F - 1) := Nat.gcd_pos_of_pos_left _ (by decide)
            positivity
          exact Nat.le_of_dvd hpos hdvd
        have hgcd9 : Nat.gcd 9 (Fintype.card F - 1) ≤ 9 :=
          Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
        have hle_M9 : Nat.card M ≤ 9 * 2 * 2448 := by nlinarith
        have hq4_ge : 4 ≤ q := by omega
        split_ifs with hq37
        · rcases hq37 with hq3'' | hq7
          · exact absurd hq3'' hq3'
          · rw [hq7]; omega
        · have h48 : 4 ^ 8 ≤ q ^ 8 := Nat.pow_le_pow_left hq4_ge 8
          omega
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have := hle11 r hr.prime hrM
    omega

/-- **Zsigmondy-order maximal-subgroup dichotomy for $\mathrm{SL}_{10}(F)$**: for every finite
field $F$ of cardinality $q = |F|$ and every maximal subgroup $M < \mathrm{SL}_{10}(F)$, either $M$
stabilizes a $1$-dimensional subspace or hyperplane of $F^{10}$, or $M$ has no element of order
$Q_9(q) = q^9 - 1$ (or $(q^9 - 1)/2$ when $q \in \{3, 7\}$). -/
@[megatheorem_corollary]
theorem maximal_SL10_stabilizes_or_orderOf_ne {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 10) F)) (hM : IsCoatom M) :
    StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 9 ∨
      ∀ g ∈ M, orderOf g ≠ (if Fintype.card F = 3 ∨ Fintype.card F = 7 then
        (Fintype.card F ^ 9 - 1) / 2 else Fintype.card F ^ 9 - 1) := by
  set q := Fintype.card F
  have hq2_ge : 2 ≤ q := Fintype.one_lt_card (α := F)
  obtain ⟨p, e, r, hp, _, hq_pe, hr_pe, hr⟩ := zsigmondy_prime_pow_of_field (F := F) (m := 9)
    (by decide)
  have hr19 : 19 ≤ r := zsigmondy_ge_nineteen hr
  have hrQ : r ∣ (if q = 3 ∨ q = 7 then (q ^ 9 - 1) / 2 else q ^ 9 - 1) :=
    zsigmondy_dvd_reduced_nine hr
  have hnot_elem : ¬ r ∣ Nat.card M →
      ∀ g ∈ M, orderOf g ≠ (if q = 3 ∨ q = 7 then (q ^ 9 - 1) / 2 else q ^ 9 - 1) := by
    intro hnr g hg hord
    exact hnr (dvd_trans (hord ▸ hrQ) (M.orderOf_dvd_natCard hg))
  have hnot_elem_lt : Nat.card M < (if q = 3 ∨ q = 7 then (q ^ 9 - 1) / 2 else q ^ 9 - 1) →
      ∀ g ∈ M, orderOf g ≠ (if q = 3 ∨ q = 7 then (q ^ 9 - 1) / 2 else q ^ 9 - 1) := by
    intro hlt g hg hord
    have hpos : 0 < Nat.card M := Nat.card_pos_iff.mpr ⟨⟨1, M.one_mem⟩, inferInstance⟩
    have hle := Nat.le_of_dvd hpos (hord ▸ M.orderOf_dvd_natCard hg)
    omega
  rcases brayHoltRoneyDougal_maximal_SL10 F M hM with
    ⟨hstab, _⟩ | ⟨k, hk, hcard⟩ | (hdvd | hdvd | hdvd) | (hdvd | hdvd) | hdvd |
    ⟨q₀, s, hs, hqeq, hcard⟩ | hdvd | (hdvd | hdvd) | ⟨q₀, hqeq, hHform, _⟩ |
    (hdvd | hdvd | hle11)
  · rcases hstab with h1 | h9
    · exact Or.inl h1
    · exact Or.inr (Or.inl h9)
  · right; right; refine hnot_elem ?_; rw [hcard]
    intro hrM
    have hk_le : k ≤ 5 ∧ 10 - k ≤ 8 := by fin_cases hk <;> decide
    rcases hr.prime.dvd_mul.mp hrM with h1 | h2
    · rcases hr.prime.dvd_mul.mp h1 with h1a | h1b
      · rcases hr.prime.dvd_mul.mp h1a with hpow | hq1
        · exact zsigmondy_not_dvd_pow_base hr hpow
        · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide) (by simpa [pow_one] using hq1)
      · exact zsigmondy_not_dvd_prod_Icc hr (by decide) (by omega) h1b
    · exact zsigmondy_not_dvd_prod_Icc hr (by decide) (by omega) h2
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with hfac | hpow
    · exact zsigmondy_not_dvd_factorial hr.prime (by omega) hfac
    · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide)
        (by simpa [pow_one] using hr.prime.dvd_of_dvd_pow hpow)
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | h2
    · rcases hr.prime.dvd_mul.mp h1 with hfac | hq1
      · exact zsigmondy_not_dvd_factorial hr.prime (by omega) hfac
      · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide)
          (by simpa [pow_one] using hr.prime.dvd_of_dvd_pow hq1)
    · rcases hr.prime.dvd_mul.mp (hr.prime.dvd_of_dvd_pow h2) with hq' | hq2'
      · exact hr.not_dvd_base hq'
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq2'
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | h2
    · rcases hr.prime.dvd_mul.mp h1 with h2' | hq1
      · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h2'
      · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide) (by simpa [pow_one] using hq1)
    · have h2' := hr.prime.dvd_of_dvd_pow h2
      rcases hr.prime.dvd_mul.mp h2' with h2a | hq5
      · rcases hr.prime.dvd_mul.mp h2a with h2b | hq4'
        · rcases hr.prime.dvd_mul.mp h2b with h2c | hq3
          · rcases hr.prime.dvd_mul.mp h2c with hpow | hq2
            · exact zsigmondy_not_dvd_pow_base hr hpow
            · exact hr.not_dvd_of_lt (by decide) (by decide) hq2
          · exact hr.not_dvd_of_lt (by decide) (by decide) hq3
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq5
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq10
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq8
      · rcases hr.prime.dvd_mul.mp h2 with h3 | hq6
        · rcases hr.prime.dvd_mul.mp h3 with h4 | hq4'
          · rcases hr.prime.dvd_mul.mp h4 with h5 | hpow
            · rcases hr.prime.dvd_mul.mp h5 with h2' | hq1p
              · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h2'
              · exact zsigmondy_not_dvd_pow_add_one hr (k := 1) (by decide) (by decide)
                  (by simpa [pow_one] using hq1p)
            · exact zsigmondy_not_dvd_pow_base hr hpow
          · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq6
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq8
    · exact zsigmondy_pow_nine_not_dvd_pow_ten hr hq10
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq10
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hpow
      · rcases hr.prime.dvd_mul.mp h2 with h5 | hdiv
        · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h5
        · exact hr.not_dvd_of_lt (by decide) (by decide)
            (dvd_trans hdiv (Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one q 5)))
      · exact zsigmondy_not_dvd_pow_base hr hpow
    · exact zsigmondy_pow_nine_not_dvd_pow_ten hr hq10
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq5
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq4'
      · rcases hr.prime.dvd_mul.mp h2 with h3 | hq3
        · rcases hr.prime.dvd_mul.mp h3 with h4 | hq2
          · rcases hr.prime.dvd_mul.mp h4 with hpow | hq1
            · exact zsigmondy_not_dvd_pow_base hr hpow
            · exact hr.not_dvd_of_lt (k := 1) (by decide) (by decide) (by simpa [pow_one] using hq1)
          · exact hr.not_dvd_of_lt (by decide) (by decide) (hr.prime.dvd_of_dvd_pow hq2)
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq3
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
    · exact hr.not_dvd_of_lt (by decide) (by decide) hq5
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have hdiv := dvd_trans hrM hcard
    rw [hq_pe] at hdiv
    exact not_zsigmondy_dvd_subfield_order hp hs (hq_pe.symm.trans hqeq) hr_pe rfl (by decide)
      (by omega) hdiv
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq10
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq8
      · rcases hr.prime.dvd_mul.mp h2 with h3 | hq6
        · rcases hr.prime.dvd_mul.mp h3 with h4 | hq4'
          · rcases hr.prime.dvd_mul.mp h4 with h5 | hq2
            · rcases hr.prime.dvd_mul.mp h5 with hgcd | hpow
              · exact zsigmondy_not_dvd_of_lt (by decide) (by omega)
                  (dvd_trans hgcd (Nat.gcd_dvd_left _ _))
              · exact zsigmondy_not_dvd_pow_base hr hpow
            · exact hr.not_dvd_of_lt (by decide) (by decide) hq2
          · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq6
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq8
    · exact zsigmondy_pow_nine_not_dvd_pow_ten hr hq10
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq8
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq6
      · rcases hr.prime.dvd_mul.mp h2 with h3 | hq4'
        · rcases hr.prime.dvd_mul.mp h3 with h4 | hq2
          · rcases hr.prime.dvd_mul.mp h4 with h5 | hq5
            · rcases hr.prime.dvd_mul.mp h5 with h20 | hpow
              · have h20' : 20 = 2 ^ 2 * 5 := by decide
                rw [h20'] at h20
                rcases hr.prime.dvd_mul.mp h20 with h2p | h5p
                · exact zsigmondy_not_dvd_of_lt (by decide) (by omega)
                    (hr.prime.dvd_of_dvd_pow h2p)
                · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h5p
              · exact zsigmondy_not_dvd_pow_base hr hpow
            · exact hr.not_dvd_of_lt (by decide) (by decide) hq5
          · exact hr.not_dvd_of_lt (by decide) (by decide) hq2
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq6
    · exact hr.not_dvd_of_lt (by decide) (by decide) hq8
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq8
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq6
      · rcases hr.prime.dvd_mul.mp h2 with h3 | hq4'
        · rcases hr.prime.dvd_mul.mp h3 with h4 | hq2
          · rcases hr.prime.dvd_mul.mp h4 with h5 | hq5p
            · rcases hr.prime.dvd_mul.mp h5 with h20 | hpow
              · have h20' : 20 = 2 ^ 2 * 5 := by decide
                rw [h20'] at h20
                rcases hr.prime.dvd_mul.mp h20 with h2p | h5p
                · exact zsigmondy_not_dvd_of_lt (by decide) (by omega)
                    (hr.prime.dvd_of_dvd_pow h2p)
                · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h5p
              · exact zsigmondy_not_dvd_pow_base hr hpow
            · have hq10 : r ∣ q ^ 10 - 1 := by
                have hsq : q ^ 10 - 1 = (q ^ 5 - 1) * (q ^ 5 + 1) := by
                  zify [Nat.one_le_pow 5 q (by omega), Nat.one_le_pow 10 q (by omega)]; ring
                exact hsq ▸ dvd_mul_of_dvd_right hq5p _
              exact zsigmondy_pow_nine_not_dvd_pow_ten hr hq10
          · exact hr.not_dvd_of_lt (by decide) (by decide) hq2
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq6
    · exact hr.not_dvd_of_lt (by decide) (by decide) hq8
  · right; right
    have hnot37 : ¬ (Fintype.card F = 3 ∨ Fintype.card F = 7) := by
      rintro (h3 | h7)
      · rw [hqeq] at h3
        have : q₀ ≤ 2 := by nlinarith
        interval_cases q₀ <;> omega
      · rw [hqeq] at h7
        have : q₀ ≤ 3 := by nlinarith
        interval_cases q₀ <;> omega
    split_ifs with h37
    · exact absurd h37 hnot37
    · intro g hg
      exact not_orderOf_eq_pow_nine_sub_one_of_preservesHermitianForm hqeq hHform hg
  · right; right; refine hnot_elem fun hrM ↦ ?_
    rcases hr.prime.dvd_mul.mp (dvd_trans hrM hdvd) with h1 | hq5
    · rcases hr.prime.dvd_mul.mp h1 with h2 | hq4'
      · rcases hr.prime.dvd_mul.mp h2 with h3 | hq3
        · rcases hr.prime.dvd_mul.mp h3 with h4 | hq2
          · rcases hr.prime.dvd_mul.mp h4 with h20 | hpow
            · have h20' : 20 = 2 ^ 2 * 5 := by decide
              rw [h20'] at h20
              rcases hr.prime.dvd_mul.mp h20 with h2p | h5p
              · exact zsigmondy_not_dvd_of_lt (by decide) (by omega)
                  (hr.prime.dvd_of_dvd_pow h2p)
              · exact zsigmondy_not_dvd_of_lt (by decide) (by omega) h5p
            · exact zsigmondy_not_dvd_pow_base hr hpow
          · exact hr.not_dvd_of_lt (by decide) (by decide) hq2
        · exact hr.not_dvd_of_lt (by decide) (by decide) hq3
      · exact hr.not_dvd_of_lt (by decide) (by decide) hq4'
    · exact hr.not_dvd_of_lt (by decide) (by decide) hq5
  · right; right
    by_cases hq4' : q ≤ 4
    · intro g hg hord
      interval_cases q
      · have h73 : 73 ∣ Nat.card M := by
          have h511 : orderOf g = 511 := by simpa using hord
          exact dvd_trans (by decide : 73 ∣ 511) (h511 ▸ M.orderOf_dvd_natCard hg)
        exact absurd (dvd_trans h73 hdvd) (by decide)
      · have h757 : 757 ∣ Nat.card M := by
          have h9841 : orderOf g = 9841 := by simpa using hord
          exact dvd_trans (by decide : 757 ∣ 9841) (h9841 ▸ M.orderOf_dvd_natCard hg)
        exact absurd (dvd_trans h757 hdvd) (by decide)
      · have h73 : 73 ∣ Nat.card M := by
          have h262143 : orderOf g = 262143 := by simpa using hord
          exact dvd_trans (by decide : 73 ∣ 262143) (h262143 ▸ M.orderOf_dvd_natCard hg)
        exact absurd (dvd_trans h73 hdvd) (by decide)
    · refine hnot_elem_lt ?_
      have hle_M : Nat.card M ≤ 20 * 3420 := Nat.le_of_dvd (by decide) hdvd
      split_ifs with hq37
      · rcases hq37 with h3 | h7
        · omega
        · rw [h7]; omega
      · have h59 : 5 ^ 9 ≤ q ^ 9 := Nat.pow_le_pow_left (by omega : 5 ≤ q) 9
        omega
  · right; right; refine hnot_elem fun hrM ↦ ?_
    have := hle11 r hr.prime hrM
    omega

private lemma prime_pow_ne_of_lt_four {q q₀ s : ℕ} (hq : q < 4) (hq2 : 2 ≤ q) (hs : s.Prime) :
    q ≠ q₀ ^ s := by
  intro hqeq
  have hq0 : 2 ≤ q₀ := by
    by_contra hlt; push Not at hlt; interval_cases q₀
    · rw [zero_pow hs.ne_zero] at hqeq; omega
    · rw [one_pow] at hqeq; omega
  have : 2 ^ 2 ≤ q₀ ^ s := le_trans (Nat.pow_le_pow_right (by decide) hs.two_le)
    (Nat.pow_le_pow_left hq0 s)
  omega

private lemma sq_ne_of_lt_four {q q₀ : ℕ} (hq : q < 4) (hq2 : 2 ≤ q) : q ≠ q₀ ^ 2 :=
  prime_pow_ne_of_lt_four hq hq2 Nat.prime_two

private lemma eq_two_of_prime_pow_eq_four {q₀ s : ℕ} (hs : s.Prime) (hqeq : 4 = q₀ ^ s) :
    q₀ = 2 ∧ s = 2 := by
  have hq0_ge : 2 ≤ q₀ := by
    by_contra hlt; push Not at hlt; interval_cases q₀
    · rw [zero_pow hs.ne_zero] at hqeq; omega
    · rw [one_pow] at hqeq; omega
  have hs2 : 2 ≤ s := hs.two_le
  have hq0_le : q₀ ≤ 2 := by
    by_contra hgt; push Not at hgt
    have : 3 ^ 2 ≤ q₀ ^ s := le_trans (Nat.pow_le_pow_right (by decide) hs2)
      (Nat.pow_le_pow_left (by omega) s)
    omega
  have hq0_eq : q₀ = 2 := by omega
  rw [hq0_eq] at hqeq
  have hs_eq : s = 2 := by
    by_contra hne
    have hs3 : 3 ≤ s := by omega
    have : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs3
    omega
  exact ⟨hq0_eq, hs_eq⟩

/-- Small-field exclusion for $\mathrm{SL}_9(2)$: no maximal subgroup has order divisible by
$73 \cdot 127$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL9_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (M : Subgroup (SpecialLinearGroup (Fin 9) F)) (hM : IsCoatom M) :
    ¬ 73 * 127 ∣ Nat.card M := by
  intro hdvd
  have h73 : 73 ∣ Nat.card M := dvd_trans (dvd_mul_right 73 127) hdvd
  have h127 : 127 ∣ Nat.card M := dvd_trans (dvd_mul_left 127 73) hdvd
  have hcl := brayHoltRoneyDougal_maximal_SL9 F M hM
  rw [isBHRDMaximalSubgroup9_iff] at hcl
  dsimp only at hcl
  rw [hcard] at hcl
  rcases hcl with ⟨_, hN⟩ | ⟨k, hk, hN⟩ | (hN | hN) | hN | ⟨q₀, s, hs, hqeq, _⟩ |
    hN | hN | ⟨hodd, _, _⟩ | ⟨q₀, hqeq, _⟩ | (hN | ⟨h24, _⟩ | hN | hN | hle13)
  · rw [hN] at h73; exact absurd h73 (by decide)
  · fin_cases hk <;> (rw [hN] at h73; exact absurd h73 (by decide))
  all_goals first
    | exact absurd (dvd_trans h73 hN) (by decide)
    | exact absurd (dvd_trans h127 hN) (by decide)
    | exact prime_pow_ne_of_lt_four (by decide) (by decide) hs hqeq
    | exact absurd hodd (by decide)
    | exact sq_ne_of_lt_four (by decide) (by decide) hqeq
    | omega
    | (have := hle13 73 (by decide) h73; omega)

/-- Small-field exclusion for $\mathrm{SL}_9(4)$: no maximal subgroup has order divisible by
$43 \cdot 73$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL9_card_four {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) (M : Subgroup (SpecialLinearGroup (Fin 9) F)) (hM : IsCoatom M) :
    ¬ 43 * 73 ∣ Nat.card M := by
  intro hdvd
  have h43 : 43 ∣ Nat.card M := dvd_trans (dvd_mul_right 43 73) hdvd
  have h73 : 73 ∣ Nat.card M := dvd_trans (dvd_mul_left 73 43) hdvd
  have hcl := brayHoltRoneyDougal_maximal_SL9 F M hM
  rw [isBHRDMaximalSubgroup9_iff] at hcl
  dsimp only at hcl
  rw [hcard] at hcl
  rcases hcl with ⟨_, hN⟩ | ⟨k, hk, hN⟩ | (hN | hN) | hN | ⟨q₀, s, hs, hqeq, hN⟩ |
    hN | hN | ⟨hodd, _, _⟩ | ⟨q₀, hqeq, hN⟩ | (hN | ⟨_, hN⟩ | hN | hN | hle13)
  · rw [hN] at h73; exact absurd h73 (by decide)
  · fin_cases hk <;> (rw [hN] at h73; exact absurd h73 (by decide))
  all_goals first
    | exact absurd (dvd_trans h43 hN) (by decide)
    | (have hq0 := eq_two_of_prime_pow_eq_four hs hqeq
       rw [hq0.1] at hN; exact absurd (dvd_trans h43 hN) (by decide))
    | exact absurd hodd (by decide)
    | (have hq0 : q₀ = 2 := by nlinarith
       rw [hq0] at hN; exact absurd (dvd_trans h73 hN) (by decide))
    | (have := hle13 43 (by decide) h43; omega)

private lemma isBHRDMaximalSubgroup10_of_card {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hcard : Fintype.card F = q)
    {M : Subgroup (SpecialLinearGroup (Fin 10) F)} (hcl : IsBHRDMaximalSubgroup10 M) :
    ((StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 9) ∧
      Nat.card M = q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 9, (q ^ i - 1))) ∨
    (∃ k ∈ ({2, 3, 4, 5} : Finset ℕ),
      Nat.card M = q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 k, (q ^ i - 1)) *
        (∏ j ∈ Finset.Icc 2 (10 - k), (q ^ j - 1))) ∨
    (Nat.card M ∣ Nat.factorial 10 * (q - 1) ^ 9 ∨
      Nat.card M ∣ Nat.factorial 5 * (q - 1) ^ 4 * (q * (q ^ 2 - 1)) ^ 5 ∨
      Nat.card M ∣ 2 * (q - 1) *
        (q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) ^ 2) ∨
    (Nat.card M ∣ 2 * (q + 1) * q ^ 20 * (q ^ 4 - 1) * (q ^ 6 - 1) *
        (q ^ 8 - 1) * (q ^ 10 - 1) ∨
      Nat.card M ∣ 5 * ((q ^ 5 - 1) / (q - 1)) * q ^ 5 * (q ^ 10 - 1)) ∨
    (Nat.card M ∣ q ^ 11 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) ∨
    (∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧
      Nat.card M ∣ q₀ ^ 45 * (∏ i ∈ Finset.Icc 2 10, (q₀ ^ i - 1)) *
        Nat.gcd 10 ((q - 1) / (q₀ - 1))) ∨
    (Nat.card M ∣ Nat.gcd 10 (q - 1) * q ^ 25 * (q ^ 2 - 1) * (q ^ 4 - 1) *
        (q ^ 6 - 1) * (q ^ 8 - 1) * (q ^ 10 - 1)) ∨
    (Nat.card M ∣ 20 * q ^ 20 * (q ^ 5 - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) *
        (q ^ 6 - 1) * (q ^ 8 - 1) ∨
      Nat.card M ∣ 20 * q ^ 20 * (q ^ 5 + 1) * (q ^ 2 - 1) * (q ^ 4 - 1) *
        (q ^ 6 - 1) * (q ^ 8 - 1)) ∨
    (∃ q₀ : ℕ, q = q₀ ^ 2 ∧ PreservesNondegenerateHermitianFormUpToScalar M ∧
      Nat.card M ∣ Nat.gcd 10 (q₀ - 1) * q₀ ^ 45 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) *
        (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) * (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) *
        (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1)) ∨
    (Nat.card M ∣ 20 * q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) ∨
      Nat.card M ∣ 20 * 3420 ∨
      (∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ≤ 17)) := by
  rw [isBHRDMaximalSubgroup10_iff] at hcl
  dsimp only at hcl
  rwa [hcard] at hcl

/-- Small-field exclusion for $\mathrm{SL}_{10}(2)$: no maximal subgroup has order divisible by
$11 \cdot 73$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL10_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (M : Subgroup (SpecialLinearGroup (Fin 10) F))
    (hM : IsCoatom M) :
    ¬ 11 * 73 ∣ Nat.card M := by
  intro hdvd
  have h11 : 11 ∣ Nat.card M := dvd_trans (dvd_mul_right 11 73) hdvd
  have h73 : 73 ∣ Nat.card M := dvd_trans (dvd_mul_left 73 11) hdvd
  rcases isBHRDMaximalSubgroup10_of_card hcard (brayHoltRoneyDougal_maximal_SL10 F M hM) with
    ⟨_, hN⟩ | ⟨k, hk, hN⟩ | (hN | hN | hN) | (hN | hN) | hN | ⟨q₀, s, hs, hqeq, _⟩ | hN |
    (hN | hN) | ⟨q₀, hqeq, _, _⟩ | (hN | hN | hle17)
  · rw [hN] at h11; exact absurd h11 (by decide)
  · fin_cases hk <;> (rw [hN] at h73; exact absurd h73 (by decide))
  all_goals first
    | exact absurd (dvd_trans h73 hN) (by decide)
    | exact prime_pow_ne_of_lt_four (by decide) (by decide) hs hqeq
    | exact sq_ne_of_lt_four (by decide) (by decide) hqeq
    | (have := hle17 73 (by decide) h73; omega)

/-- Small-field exclusion for $\mathrm{SL}_{10}(3)$: no maximal subgroup has order divisible by
$61 \cdot 757$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL10_card_three {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 3) (M : Subgroup (SpecialLinearGroup (Fin 10) F))
    (hM : IsCoatom M) :
    ¬ 61 * 757 ∣ Nat.card M := by
  intro hdvd
  have h61 : 61 ∣ Nat.card M := dvd_trans (dvd_mul_right 61 757) hdvd
  have h757 : 757 ∣ Nat.card M := dvd_trans (dvd_mul_left 757 61) hdvd
  rcases isBHRDMaximalSubgroup10_of_card hcard (brayHoltRoneyDougal_maximal_SL10 F M hM) with
    ⟨_, hN⟩ | ⟨k, hk, hN⟩ | (hN | hN | hN) | (hN | hN) | hN | ⟨q₀, s, hs, hqeq, _⟩ | hN |
    (hN | hN) | ⟨q₀, hqeq, _, _⟩ | (hN | hN | hle17)
  · rw [hN] at h61; exact absurd h61 (by decide)
  · fin_cases hk <;> (rw [hN] at h757; exact absurd h757 (by decide))
  all_goals first
    | exact absurd (dvd_trans h757 hN) (by decide)
    | exact prime_pow_ne_of_lt_four (by decide) (by decide) hs hqeq
    | exact sq_ne_of_lt_four (by decide) (by decide) hqeq
    | (have := hle17 61 (by decide) h61; omega)

/-- Small-field exclusion for $\mathrm{SL}_{10}(4)$: no maximal subgroup has order divisible by
$41 \cdot 73$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL10_card_four {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 4) (M : Subgroup (SpecialLinearGroup (Fin 10) F))
    (hM : IsCoatom M) :
    ¬ 41 * 73 ∣ Nat.card M := by
  intro hdvd
  have h41 : 41 ∣ Nat.card M := dvd_trans (dvd_mul_right 41 73) hdvd
  have h73 : 73 ∣ Nat.card M := dvd_trans (dvd_mul_left 73 41) hdvd
  rcases isBHRDMaximalSubgroup10_of_card hcard (brayHoltRoneyDougal_maximal_SL10 F M hM) with
    ⟨_, hN⟩ | ⟨k, hk, hN⟩ | (hN | hN | hN) | (hN | hN) | hN | ⟨q₀, s, hs, hqeq, hN⟩ | hN |
    (hN | hN) | ⟨q₀, hqeq, _, hN⟩ | (hN | hN | hle17)
  · rw [hN] at h41; exact absurd h41 (by decide)
  · fin_cases hk <;> (rw [hN] at h41; exact absurd h41 (by decide))
  all_goals first
    | exact absurd (dvd_trans h41 hN) (by decide)
    | exact absurd (dvd_trans h73 hN) (by decide)
    | (have hq0 := eq_two_of_prime_pow_eq_four hs hqeq
       rw [hq0.1] at hN; exact absurd (dvd_trans h41 hN) (by decide))
    | (have hq0 : q₀ = 2 := by nlinarith
       rw [hq0] at hN; exact absurd (dvd_trans h41 hN) (by decide))
    | (have := hle17 41 (by decide) h41; omega)

private lemma zsigmondy_not_dvd_pow_sub_one_pow {q n r k m : ℕ}
    (hr : Nat.IsZsigmondyPrime q n r) (hk0 : 0 < k) (hkn : k < n) :
    ¬ r ∣ (q ^ k - 1) ^ m := fun h ↦
  hr.not_dvd_of_lt hk0 hkn (hr.prime.dvd_of_dvd_pow h)

/-- **Zsigmondy-prime maximal-subgroup order classification for $\mathrm{SL}_{11}(F)$**: if
$F$ is a finite field of cardinality $q = p^e$ ($p$ prime, $e \ge 1$), $r$ is a Zsigmondy
primitive prime divisor of $p^{11e} - 1$, and $M < \mathrm{SL}_{11}(F)$ is a maximal subgroup
whose order is divisible by $r$, then $M$ falls into Case 7 ($\mathcal{C}_3$ field-extension
normalizer), Case 11 ($\mathcal{C}_8$ unitary), Case 12 ($\mathrm{PSL}_2(23)$ with $r = 23$), or
Case 14 ($M_{24}$ over $\mathbb{F}_2$ with $r = 23$). -/
@[megatheorem_corollary]
theorem maximal_SL11_order_of_zsigmondy_dvd {F : Type*} [Field F] [Fintype F] {p e r : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hcard : Fintype.card F = p ^ e)
    (hr : Nat.IsZsigmondyPrime p (11 * e) r)
    (M : Subgroup (SpecialLinearGroup (Fin 11) F)) (hM : IsCoatom M) (hrM : r ∣ Nat.card M) :
    Nat.card M = maxSubgroupOrder11Case7 (Fintype.card F) ∨
      (∃ q₀ : ℕ, Fintype.card F = q₀ ^ 2 ∧ Nat.card M = maxSubgroupOrder11Case11 q₀) ∨
      (r = 23 ∧ Nat.card M = maxSubgroupOrder11Case12 (Fintype.card F)) ∨
      (r = 23 ∧ Fintype.card F = 2 ∧ Nat.card M = maxSubgroupOrder11Case14) := by
  set q := Fintype.card F
  have hr_q : Nat.IsZsigmondyPrime q 11 r := by
    refine ⟨Fintype.card_pos, by decide, hr.prime, ?_, fun j hj0 hj11 hdvd ↦ ?_⟩
    · rw [hcard, ← pow_mul, mul_comm]; exact hr.dvd
    · rw [hcard, ← pow_mul, mul_comm] at hdvd
      exact hr.not_dvd_of_lt (by nlinarith) (by nlinarith) hdvd
  have hr23 : 23 ≤ r := by
    have h11 : 11 ∣ r - 1 := hr_q.dvd_sub_one
    have hlt : 11 < r := hr_q.lt_prime
    rcases h11 with ⟨k, hk⟩
    have hne12 : r ≠ 12 := fun h ↦ by
      have := hr_q.prime; rw [h] at this; exact absurd this (by decide)
    omega
  have hnot_q1 : ¬ r ∣ q - 1 := by
    simpa [pow_one] using hr_q.not_dvd_of_lt (k := 1) (by decide) (by decide)
  have hnot_small : ∀ m : ℕ, 0 < m → m < 23 → ¬ r ∣ m :=
    fun m hm0 hm23 ↦ zsigmondy_not_dvd_of_lt hm0 (by omega)
  have hnot_small_pow : ∀ {m k : ℕ}, 0 < m → m < 23 → ¬ r ∣ m ^ k :=
    fun hm0 hm23 h ↦ hnot_small _ hm0 hm23 (hr_q.prime.dvd_of_dvd_pow h)
  have hnot_gcd11 : ∀ n : ℕ, ¬ r ∣ Nat.gcd 11 n := fun n hdvd ↦
    hnot_small 11 (by decide) (by decide) (dvd_trans hdvd (Nat.gcd_dvd_left _ _))
  have hcl := brayHoltRoneyDougal_maximal_SL11 F M hM
  rw [isMaximalSubgroupOrder11_iff] at hcl
  rcases hcl with hN | hN | hN | hN | hN | ⟨_, hN⟩ | hN | ⟨q₀, s, hs, hqeq, hN⟩ |
    ⟨_, hN⟩ | ⟨_, hN⟩ | ⟨q₀, hqeq, hN⟩ | ⟨_, _, _, hN⟩ | ⟨_, _, hN⟩ | ⟨hq2, hN⟩
  · rw [hN, maxSubgroupOrder11Case1_def] at hrM; simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals first | exact absurd h (zsigmondy_not_dvd_pow_base hr_q) | exact absurd h hnot_q1 |
      exact absurd h (by refine hr_q.not_dvd_of_lt ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case2_def] at hrM; simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals first | exact absurd h (zsigmondy_not_dvd_pow_base hr_q) | exact absurd h hnot_q1 |
      exact absurd h (by refine zsigmondy_not_dvd_pow_sub_one_pow hr_q ?_ ?_ <;> decide) |
      exact absurd h (by refine hr_q.not_dvd_of_lt ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case3_def] at hrM; simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals first | exact absurd h (zsigmondy_not_dvd_pow_base hr_q) | exact absurd h hnot_q1 |
      exact absurd h (by refine zsigmondy_not_dvd_pow_sub_one_pow hr_q ?_ ?_ <;> decide) |
      exact absurd h (by refine hr_q.not_dvd_of_lt ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case4_def] at hrM; simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with (((((((h | h) | h) | h) | h) | h) | h) | h)
    all_goals first | exact absurd h (zsigmondy_not_dvd_pow_base hr_q) | exact absurd h hnot_q1 |
      exact absurd h (by refine zsigmondy_not_dvd_pow_sub_one_pow hr_q ?_ ?_ <;> decide) |
      exact absurd h (by refine hr_q.not_dvd_of_lt ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case5_def] at hrM; simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with ((((((h | h) | h) | h) | h) | h) | h)
    all_goals first | exact absurd h (zsigmondy_not_dvd_pow_base hr_q) | exact absurd h hnot_q1 |
      exact absurd h (by refine zsigmondy_not_dvd_pow_sub_one_pow hr_q ?_ ?_ <;> decide) |
      exact absurd h (by refine hr_q.not_dvd_of_lt ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case6_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with (((((h | h) | h) | h) | h) | h)
    all_goals first
      | exact absurd (hr_q.prime.dvd_of_dvd_pow h) hnot_q1
      | exact absurd h (by refine hnot_small_pow ?_ ?_ <;> decide)
      | exact absurd h (by refine hnot_small _ ?_ ?_ <;> decide)
  · exact Or.inl hN
  · change q = q₀ ^ s at hqeq
    have hq0_dvd : q₀ ∣ p ^ e := ⟨q₀ ^ (s - 1), by
      rw [← hcard, hqeq, ← pow_succ', Nat.sub_add_cancel hs.pos]⟩
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hq0_dvd
    have hsa : a * s = e := by
      rw [ha, ← pow_mul] at hqeq
      exact (Nat.pow_right_injective hp.two_le (hcard.symm.trans hqeq)).symm
    have ha1 : 1 ≤ a := by
      by_contra h0; push Not at h0
      have : a = 0 := by omega
      rw [this, zero_mul] at hsa; omega
    have hs2 : 2 ≤ s := hs.two_le
    have hq0_not : ¬ r ∣ q₀ := fun h ↦ by
      rw [ha] at h
      exact hr.not_dvd_base (hr.prime.dvd_of_dvd_pow h)
    have hq0_sub : ∀ j : ℕ, 1 ≤ j → j ≤ 11 → ¬ r ∣ q₀ ^ j - 1 := fun j hj1 hj11 h ↦ by
      rw [ha, ← pow_mul] at h
      exact hr.not_dvd_of_lt (by nlinarith) (by rw [← hsa]; nlinarith) h
    rw [hN, maxSubgroupOrder11Case8_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals first
      | exact absurd (hr_q.prime.dvd_of_dvd_pow h) hq0_not
      | exact absurd h (hnot_gcd11 _)
      | exact absurd h (by refine hq0_sub _ ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case9_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with (((h | h) | h) | h)
    all_goals first
      | exact absurd h (by refine hnot_small_pow ?_ ?_ <;> decide)
      | exact absurd h (by refine hnot_small _ ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case10_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with ((((((h | h) | h) | h) | h) | h) | h)
    · exact absurd h (hnot_gcd11 _)
    · exact absurd h (zsigmondy_not_dvd_pow_base hr_q)
    all_goals exact absurd h (by refine hr_q.not_dvd_of_lt ?_ ?_ <;> decide)
  · exact Or.inr (Or.inl ⟨q₀, hqeq, hN⟩)
  · rw [hN, maxSubgroupOrder11Case12_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    have h23_dvd : r ∣ 23 := by
      rcases hrM with (((h | h) | h) | h) | h
      all_goals first
        | exact h
        | exact absurd h (hnot_gcd11 _)
        | exact absurd h (by refine hnot_small_pow ?_ ?_ <;> decide)
        | exact absurd h (by refine hnot_small _ ?_ ?_ <;> decide)
    exact Or.inr (Or.inr (Or.inl
      ⟨(Nat.prime_dvd_prime_iff_eq hr_q.prime (by decide)).mp h23_dvd, hN⟩))
  · rw [hN, maxSubgroupOrder11Case13_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    rcases hrM with (((h | h) | h) | h) | h
    all_goals first
      | exact absurd h (hnot_gcd11 _)
      | exact absurd h (by refine hnot_small_pow ?_ ?_ <;> decide)
      | exact absurd h (by refine hnot_small _ ?_ ?_ <;> decide)
  · rw [hN, maxSubgroupOrder11Case14_def] at hrM
    simp only [hr_q.prime.dvd_mul] at hrM
    have h23_dvd : r ∣ 23 := by
      rcases hrM with ((((h | h) | h) | h) | h) | h
      all_goals first
        | exact h
        | exact absurd h (by refine hnot_small_pow ?_ ?_ <;> decide)
        | exact absurd h (by refine hnot_small _ ?_ ?_ <;> decide)
    exact Or.inr (Or.inr (Or.inr
      ⟨(Nat.prime_dvd_prime_iff_eq hr_q.prime (by decide)).mp h23_dvd, hq2, hN⟩))

/-- Small-field exclusion for $\mathrm{SL}_{11}(2)$: no maximal subgroup has order divisible by
$2 \cdot 89$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL11_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (M : Subgroup (SpecialLinearGroup (Fin 11) F))
    (hM : IsCoatom M) :
    ¬ 2 * 89 ∣ Nat.card M := by
  intro hdvd
  have h2 : 2 ∣ Nat.card M := dvd_trans (dvd_mul_right 2 89) hdvd
  have h89 : 89 ∣ Nat.card M := dvd_trans (dvd_mul_left 89 2) hdvd
  have hcard_pow : Fintype.card F = 2 ^ 1 := by simpa using hcard
  have hr89 : Nat.IsZsigmondyPrime 2 (11 * 1) 89 := by decide
  rcases maximal_SL11_order_of_zsigmondy_dvd Nat.prime_two le_rfl hcard_pow hr89 M hM h89 with
    h7 | ⟨q₀, hq, _⟩ | ⟨h23, _⟩ | ⟨h23, _, _⟩
  · rw [h7, hcard] at h2
    have hodd : 2 ∣ 11 * ((2 ^ 11 - 1) / (2 - 1)) := h2
    exact absurd hodd (by decide)
  · exact sq_ne_of_lt_four (by decide) (by decide) (hcard ▸ hq)
  · omega
  · omega

/-- Small-field exclusion for $\mathrm{SL}_{11}(3)$: no maximal subgroup has order divisible by
$2 \cdot 3851$. -/
@[megatheorem_corollary]
theorem not_dvd_natCard_maximal_SL11_card_three {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 3) (M : Subgroup (SpecialLinearGroup (Fin 11) F))
    (hM : IsCoatom M) :
    ¬ 2 * 3851 ∣ Nat.card M := by
  intro hdvd
  have h2 : 2 ∣ Nat.card M := dvd_trans (dvd_mul_right 2 3851) hdvd
  have h3851 : 3851 ∣ Nat.card M := dvd_trans (dvd_mul_left 3851 2) hdvd
  have hcard_pow : Fintype.card F = 3 ^ 1 := by simpa using hcard
  have hr3851 : Nat.IsZsigmondyPrime 3 (11 * 1) 3851 := by
    rw [Nat.isZsigmondyPrime_iff]
    have hp3851 : Nat.Prime 3851 := by
      rw [Nat.prime_def_le_sqrt]
      have hall : ∀ m ∈ Finset.Icc 2 62, ¬ m ∣ 3851 := by decide
      have hsq : Nat.sqrt 3851 < 63 := by rw [Nat.sqrt_lt']; decide
      exact ⟨by decide, fun m hm2 hm_le ↦ hall m (Finset.mem_Icc.mpr ⟨hm2, by omega⟩)⟩
    have hlt : ∀ k ∈ Finset.Icc 1 10, ¬ 3851 ∣ 3 ^ k - 1 := by decide
    exact ⟨by decide, by decide, hp3851, by decide,
      fun k hk0 hk11 ↦ hlt k (Finset.mem_Icc.mpr ⟨hk0, by omega⟩)⟩
  rcases maximal_SL11_order_of_zsigmondy_dvd Nat.prime_three le_rfl hcard_pow hr3851 M hM h3851
    with h7 | ⟨q₀, hq, _⟩ | ⟨h23, _⟩ | ⟨h23, _, _⟩
  · rw [h7, hcard] at h2
    have hodd : 2 ∣ 11 * ((3 ^ 11 - 1) / (3 - 1)) := h2
    exact absurd hodd (by decide)
  · exact sq_ne_of_lt_four (by decide) (by decide) (hcard ▸ hq)
  · omega
  · omega

end MegatheoremCorollaries

end PaperLib.LowDimLinearMaximal
