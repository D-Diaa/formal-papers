module

public import PaperLib.LinearAlgebra.SymplecticGroup.Card
public import PaperLib.NumberTheory.ArithmeticFunction.MinkowskiNumber.Basic

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Data.ZMod.OrderOf

/-!
# Silverberg–Minkowski GCD Theorem for Finite Symplectic Groups

This module proves the Silverberg–Minkowski greatest-common-divisor theorem for the orders of
finite symplectic groups over odd prime fields: for every genus $g \in \mathbb{N}$,
$$\gcd\bigl\{\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert : q \ge 3\text{ prime}\bigr\}
  = M(2g),$$
where $M(2g) = \mathrm{PaperLib.Nat.minkowskiNumber}(2g)$ is the even-index Minkowski number.

## Main declarations

- `Matrix.SymplecticGroup.minkowskiNumber_two_mul_dvd_natCard_zmod`:
  universal divisibility $M(2g) \mid \lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert$ for every odd
  prime $q \ge 3$.
- `Matrix.SymplecticGroup.padicValNat_two_natCard_zmod_three`:
  exact realization of the $2$-adic valuation at $q = 3$:
  $v_2(\lvert \mathrm{Sp}_{2g}(\mathbb{F}_3) \rvert) = v_2(M(2g))$.
- `Matrix.SymplecticGroup.exists_prime_ge_three_padicValNat_natCard_zmod_eq`:
  exact realization of the $p$-adic valuation for every odd prime $p$ via a primitive root modulo
  $p^2$ and Dirichlet's theorem on primes in arithmetic progressions.
- `Matrix.SymplecticGroup.oddPrimeSymplecticCardSet`,
  `Matrix.SymplecticGroup.oddPrimeSymplecticCardSet_def`,
  `Matrix.SymplecticGroup.mem_oddPrimeSymplecticCardSet_iff`:
  the set $\{\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert : q \ge 3\text{ prime}\}$ with its API.
- `Matrix.SymplecticGroup.isSetGcd_oddPrimeSymplecticCardSet`,
  `Matrix.SymplecticGroup.setGcd_oddPrimeSymplecticCardSet`,
  `Matrix.SymplecticGroup.dvd_minkowskiNumber_two_mul_of_forall_dvd_natCard_zmod`:
  the Silverberg–Minkowski GCD theorem and its universal common-divisor corollary, together with
  concrete genus-$0$ and genus-$1$ witnesses.
-/

@[expose] public section

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

/-! ### Part 1: Auxiliary Valuation Formulas -/

/-- The `p`-adic valuation of a product over a finset of nonzero natural numbers is the sum of
their `p`-adic valuations. -/
private lemma padicValNat_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ) [hp : Fact p.Prime]
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  simp only [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp.out]
  exact Nat.factorization_prod_apply hf

/-- The `p`-adic valuation of `r!` equals the sum of `padicValNat p m` over `m ∈ Finset.Icc 1 r`.
-/
private lemma sum_Icc_padicValNat_eq_factorial (p r : ℕ) [hp : Fact p.Prime] :
    ∑ m ∈ Finset.Icc 1 r, padicValNat p m = padicValNat p r.factorial := by
  have hprod : ∏ m ∈ Finset.Icc 1 r, m = r.factorial := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : r + 1 ∉ Finset.Icc 1 r := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnotmem, ih, Nat.factorial_succ]
  rw [← hprod, padicValNat_prod]
  intro m hm
  rw [Finset.mem_Icc] at hm
  omega

/-- The `p`-adic valuation of `Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))` splits as the
valuation of `q ^ (g ^ 2)` plus the sum of valuations of `q ^ (2 * k) - 1` over `1 ≤ k ≤ g`. -/
private lemma padicValNat_natCard_zmod (g q p : ℕ) [hq : Fact q.Prime] [hp : Fact p.Prime] :
    padicValNat p (Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))) =
      g ^ 2 * padicValNat p q + ∑ k ∈ Finset.Icc 1 g, padicValNat p (q ^ (2 * k) - 1) := by
  rw [natCard_zmod_prime]
  have hpow_ne : q ^ (g ^ 2) ≠ 0 := pow_ne_zero _ hq.out.ne_zero
  have hfac_ne : ∀ k ∈ Finset.Icc 1 g, q ^ (2 * k) - 1 ≠ 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hlt : 1 < q ^ (2 * k) := one_lt_pow₀ hq.out.one_lt (by omega)
    omega
  have hprod_ne : (∏ k ∈ Finset.Icc 1 g, (q ^ (2 * k) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfac_ne
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hpow_ne hprod_ne, Nat.multiplicity_pow,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def, padicValNat_prod _ _ p hfac_ne]

/-- For an odd prime `p`, `p - 1` is even and equals `2 * ((p - 1) / 2)`. -/
private lemma two_mul_div_two_pred {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  omega

/-- For an odd prime `p`, `2 * g / (p - 1) = g / ((p - 1) / 2)`. -/
private lemma two_mul_div_pred_eq_div_half_pred (g : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * g / (p - 1) = g / ((p - 1) / 2) := by
  have h2s : 2 * ((p - 1) / 2) = p - 1 := two_mul_div_two_pred hp hp2
  nth_rw 1 [← h2s]
  exact Nat.mul_div_mul_left g ((p - 1) / 2) two_pos

/-- For an odd prime `q`, `padicValNat q (PaperLib.Nat.minkowskiNumber (2 * g)) ≤ g ^ 2`. -/
private lemma padicValNat_minkowskiNumber_two_mul_le_sq (g q : ℕ) [hq : Fact q.Prime]
    (hq3 : 3 ≤ q) :
    padicValNat q (PaperLib.Nat.minkowskiNumber (2 * g)) ≤ g ^ 2 := by
  rw [PaperLib.Nat.padicValNat_minkowskiNumber_eq_add_factorial]
  set k := 2 * g / (q - 1)
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [k, Nat.padicValNat_def]
  · have hq1 : 2 ≤ q - 1 := by omega
    have hk_le_g : k ≤ g := by
      have h1 : 2 * g / (q - 1) ≤ 2 * g / 2 := Nat.div_le_div_left hq1 two_pos
      simpa [k] using h1
    rcases eq_or_ne k 0 with hk0 | hk_ne
    · simp [hk0, Nat.padicValNat_def]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
      have hfac : padicValNat q k.factorial ≤ (k - 1) / (q - 1) :=
        PaperLib.Nat.padicValNat_factorial_le_div_pred q hk1
      have hfac2 : (k - 1) / (q - 1) ≤ (k - 1) / 2 := Nat.div_le_div_left hq1 two_pos
      have hsum_le : k + padicValNat q k.factorial ≤ g + (g - 1) / 2 := by
        have hmono : (k - 1) / 2 ≤ (g - 1) / 2 := Nat.div_le_div_right (by omega)
        omega
      have hsq : g + (g - 1) / 2 ≤ g ^ 2 := by
        rcases eq_or_ne g 1 with rfl | hg1
        · decide
        · have hg2 : 2 ≤ g := by omega
          have hmul : 2 * g ≤ g * g := Nat.mul_le_mul_right g hg2
          rw [pow_two]
          omega
      exact hsum_le.trans hsq

/-! ### Part 2: Universal Divisibility and Exact Valuation Realization -/

/-- **Universal divisibility by the even Minkowski number**: for every genus $g \in \mathbb{N}$
and every odd prime $q \ge 3$, $M(2g) \mid \lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert$. -/
theorem minkowskiNumber_two_mul_dvd_natCard_zmod (g q : ℕ) [hq : Fact q.Prime] (hq3 : 3 ≤ q) :
    PaperLib.Nat.minkowskiNumber (2 * g) ∣
      Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q)) := by
  have hcard_ne : Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q)) ≠ 0 := by
    rw [natCard_eq (K := ZMod q), ZMod.card]
    exact (symplecticGroupOrder_pos hq.out.two_le g).ne'
  rw [← Nat.factorization_le_iff_dvd (PaperLib.Nat.minkowskiNumber_ne_zero (2 * g)) hcard_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, ← Nat.padicValNat_def,
      ← Nat.padicValNat_def, padicValNat_natCard_zmod]
    by_cases hpq : p = q
    · subst hpq
      have hvq : padicValNat p p = 1 := by
        rw [Nat.padicValNat_def]
        exact Nat.Prime.multiplicity_self
      rw [hvq, mul_one]
      exact (padicValNat_minkowskiNumber_two_mul_le_sq g p hq3).trans (Nat.le_add_right _ _)
    · by_cases hp2 : p = 2
      · subst hp2
        rw [PaperLib.Nat.padicValNat_two_minkowskiNumber_two_mul]
        have hq_odd : Odd q := hq.out.odd_of_ne_two (by omega)
        have h8 : 8 ∣ q ^ 2 - 1 := by
          obtain ⟨t, rfl⟩ := hq_odd
          refine ⟨t * (t + 1) / 2, ?_⟩
          have heven : Even (t * (t + 1)) := Nat.even_mul_succ_self t
          obtain ⟨u, hu⟩ := heven
          have hdiv : t * (t + 1) / 2 = u := by omega
          rw [hdiv]
          have hsq : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by
            have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
            omega
          omega
        have h4 : 4 ∣ q ^ 2 - 1 := dvd_trans (by decide : 4 ∣ 8) h8
        have hq2_ge : 2 ≤ q ^ 2 := by
          have : 9 ≤ q ^ 2 := by nlinarith
          omega
        have hv8 : 3 ≤ padicValNat 2 (q ^ 2 - 1) := by
          rw [Nat.padicValNat_def]
          have hne : q ^ 2 - 1 ≠ 0 := by omega
          exact (multiplicity_dvd_iff_le hne).mp (show 2 ^ 3 ∣ q ^ 2 - 1 from h8)
        have hterm : ∀ k ∈ Finset.Icc 1 g,
            3 + padicValNat 2 k ≤ padicValNat 2 (q ^ (2 * k) - 1) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [pow_mul, Nat.padicValNat_two_pow_sub_one_of_four_dvd_sub_one hq2_ge hk.1 h4]
          omega
        have hsum : 3 * g + padicValNat 2 g.factorial ≤
            ∑ k ∈ Finset.Icc 1 g, padicValNat 2 (q ^ (2 * k) - 1) := by
          calc
            3 * g + padicValNat 2 g.factorial
                = ∑ k ∈ Finset.Icc 1 g, (3 + padicValNat 2 k) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
                    Nat.add_sub_cancel, sum_Icc_padicValNat_eq_factorial, mul_comm]
            _ ≤ ∑ k ∈ Finset.Icc 1 g, padicValNat 2 (q ^ (2 * k) - 1) :=
                  Finset.sum_le_sum hterm
        exact hsum.trans (Nat.le_add_left _ _)
      · rw [PaperLib.Nat.padicValNat_minkowskiNumber_eq_add_factorial,
          two_mul_div_pred_eq_div_half_pred g hp hp2]
        set s := (p - 1) / 2
        set r := g / s
        have h2s : 2 * s = p - 1 := two_mul_div_two_pred hp hp2
        have hs_pos : 0 < s := by
          have hp3 : 3 ≤ p := by
            have := hp.two_le
            omega
          omega
        have hcop : ¬ p ∣ q := fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq.out).mp hd)
        have hflt : p ∣ q ^ (p - 1) - 1 := by
          have hz : (q : ZMod p) ≠ 0 := by
            intro h0
            exact hcop ((ZMod.natCast_eq_zero_iff q p).mp h0)
          have hpow1 : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz
          rw [← ZMod.natCast_eq_zero_iff]
          rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.out.pos), Nat.cast_pow, Nat.cast_one, hpow1,
            sub_self]
        have hlte_dvd : Nat.lteModulus p ∣ q ^ (p - 1) - 1 := by
          rwa [Nat.lteModulus_of_ne_two hp2]
        have hqp_ge : 2 ≤ q ^ (p - 1) :=
          le_trans hq.out.two_le (Nat.le_self_pow (by omega : p - 1 ≠ 0) q)
        have hvp1 : 1 ≤ padicValNat p (q ^ (p - 1) - 1) := by
          rw [Nat.padicValNat_def]
          exact one_le_multiplicity_of_dvd (by omega) hflt
        have hsub : (Finset.Icc 1 r).image (fun m ↦ s * m) ⊆ Finset.Icc 1 g := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          rw [Finset.mem_Icc] at hm ⊢
          refine ⟨Nat.mul_pos hs_pos hm.1, ?_⟩
          calc
            s * m ≤ s * r := Nat.mul_le_mul_left s hm.2
            _ ≤ g := Nat.mul_div_le g s
        have hinj : Set.InjOn (fun m ↦ s * m) (Finset.Icc 1 r : Set ℕ) :=
          fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hs_pos h
        have hsum_ge : r + padicValNat p r.factorial ≤
            ∑ k ∈ Finset.Icc 1 g, padicValNat p (q ^ (2 * k) - 1) := by
          calc
            r + padicValNat p r.factorial
                = ∑ m ∈ Finset.Icc 1 r, (1 + padicValNat p m) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
                    Nat.add_sub_cancel, sum_Icc_padicValNat_eq_factorial, mul_one]
            _ ≤ ∑ m ∈ Finset.Icc 1 r, padicValNat p (q ^ (2 * (s * m)) - 1) := by
                  refine Finset.sum_le_sum fun m hm ↦ ?_
                  rw [Finset.mem_Icc] at hm
                  have hexp : 2 * (s * m) = (p - 1) * m := by
                    rw [← mul_assoc, h2s]
                  rw [hexp, pow_mul,
                    Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hp hqp_ge hm.1 hlte_dvd]
                  omega
            _ = ∑ k ∈ (Finset.Icc 1 r).image (fun m ↦ s * m),
                  padicValNat p (q ^ (2 * k) - 1) := by
                  rw [Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
            _ ≤ ∑ k ∈ Finset.Icc 1 g, padicValNat p (q ^ (2 * k) - 1) :=
                  Finset.sum_le_sum_of_subset hsub
        exact hsum_ge.trans (Nat.le_add_left _ _)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Exact $2$-adic valuation at $q = 3$**: for every genus $g \in \mathbb{N}$,
$v_2(\lvert \mathrm{Sp}_{2g}(\mathbb{F}_3) \rvert) = v_2(M(2g))$. -/
theorem padicValNat_two_natCard_zmod_three (g : ℕ) :
    padicValNat 2 (Nat.card (Matrix.symplecticGroup (Fin g) (ZMod 3))) =
      padicValNat 2 (PaperLib.Nat.minkowskiNumber (2 * g)) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [padicValNat_natCard_zmod, PaperLib.Nat.padicValNat_two_minkowskiNumber_two_mul]
  have hv3 : padicValNat 2 3 = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by decide)
  rw [hv3, mul_zero, zero_add]
  have hv8 : padicValNat 2 (3 ^ 2 - 1) = 3 := by
    rw [Nat.padicValNat_def]
    have h8 : (3 ^ 2 - 1 : ℕ) = 2 ^ 3 := by decide
    rw [h8]
    exact Nat.multiplicity_prime_pow 3
  have hterm : ∀ k ∈ Finset.Icc 1 g,
      padicValNat 2 (3 ^ (2 * k) - 1) = 3 + padicValNat 2 k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [pow_mul,
      Nat.padicValNat_two_pow_sub_one_of_four_dvd_sub_one (by decide) hk.1 (by decide), hv8]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    smul_eq_mul, Nat.add_sub_cancel, sum_Icc_padicValNat_eq_factorial, mul_comm]

/-- **Exact odd-prime valuation realization**: for every genus $g \in \mathbb{N}$ and every odd
prime $p$, there exists an odd prime $q \ge 3$ such that
$v_p(\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert) = v_p(M(2g))$. -/
theorem exists_prime_ge_three_padicValNat_natCard_zmod_eq (g p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    ∃ (q : ℕ) (_ : Fact q.Prime), 3 ≤ q ∧
      padicValNat p (Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))) =
        padicValNat p (PaperLib.Nat.minkowskiNumber (2 * g)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have : IsCyclic (ZMod (p ^ 2))ˣ := ZMod.isCyclic_units_of_prime_pow p hp.out hp2 2
  -- Choose a primitive root `a` modulo `p ^ 2`.
  obtain ⟨a, ha_ord⟩ := ZMod.exists_orderOf_natCast_eq_totient (n := p ^ 2)
  have ha_unit : IsUnit (a : ZMod (p ^ 2)) := ZMod.isUnit_of_orderOf_eq_totient ha_ord
  -- Apply Dirichlet's theorem to find a prime `q > max 2 p` with `q ≡ a (mod p ^ 2)`.
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ha_unit (max 2 p)
  have hq3 : 3 ≤ q := by omega
  have hqp : q ≠ p := by omega
  have : Fact q.Prime := ⟨hq_prime⟩
  refine ⟨q, ⟨hq_prime⟩, hq3, ?_⟩
  -- `q` is also a primitive root modulo `p ^ 2`, hence modulo `p`.
  have hq_ord_p2 : orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient := by
    rw [hq_mod, ha_ord]
  have hq_ord_p : orderOf (q : ZMod p) = p - 1 := by
    have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    have h := ZMod.orderOf_natCast_eq_totient_of_dvd hdvd hq_ord_p2
    rwa [Nat.totient_prime hp.out] at h
  have htot_p2 : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp.out two_pos]
    simp
  -- Therefore `p ∣ q ^ (p - 1) - 1` and `¬ p ^ 2 ∣ q ^ (p - 1) - 1`, so `v_p(q^(p-1) - 1) = 1`.
  have hp_dvd : p ∣ q ^ (p - 1) - 1 := by
    rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hq_prime.pos, hq_ord_p]
  have hp2_not_dvd : ¬ p ^ 2 ∣ q ^ (p - 1) - 1 := by
    rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hq_prime.pos, hq_ord_p2, htot_p2]
    intro hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hdvd
    have hlt := Nat.mul_lt_mul_of_pos_right hp.out.one_lt (by omega : 0 < p - 1)
    omega
  have hqp_ge : 2 ≤ q ^ (p - 1) :=
    le_trans hq_prime.two_le (Nat.le_self_pow (by omega : p - 1 ≠ 0) q)
  have hvp_one : padicValNat p (q ^ (p - 1) - 1) = 1 := by
    rw [Nat.padicValNat_def]
    have hne : q ^ (p - 1) - 1 ≠ 0 := by omega
    have hge1 : 1 ≤ multiplicity p (q ^ (p - 1) - 1) := one_le_multiplicity_of_dvd hne hp_dvd
    have hlt2 : ¬ 2 ≤ multiplicity p (q ^ (p - 1) - 1) :=
      mt (multiplicity_dvd_iff_le hne).mpr hp2_not_dvd
    omega
  -- Compute `padicValNat p (Nat.card ...)` term by term.
  rw [padicValNat_natCard_zmod, PaperLib.Nat.padicValNat_minkowskiNumber_eq_add_factorial,
    two_mul_div_pred_eq_div_half_pred g hp.out hp2]
  have hvq : padicValNat p q = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_primes hqp.symm
  rw [hvq, mul_zero, zero_add]
  set s := (p - 1) / 2
  set r := g / s
  have h2s : 2 * s = p - 1 := two_mul_div_two_pred hp.out hp2
  have hs_pos : 0 < s := by omega
  have hlte_dvd : Nat.lteModulus p ∣ q ^ (p - 1) - 1 := by
    rwa [Nat.lteModulus_of_ne_two hp2]
  -- Every index `k ∈ Finset.Icc 1 g` with `¬ s ∣ k` contributes `0`.
  have hsub : (Finset.Icc 1 r).image (fun m ↦ s * m) ⊆ Finset.Icc 1 g := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm ⊢
    refine ⟨Nat.mul_pos hs_pos hm.1, ?_⟩
    calc
      s * m ≤ s * r := Nat.mul_le_mul_left s hm.2
      _ ≤ g := Nat.mul_div_le g s
  have hzero_outside : ∀ k ∈ Finset.Icc 1 g,
      k ∉ (Finset.Icc 1 r).image (fun m ↦ s * m) → padicValNat p (q ^ (2 * k) - 1) = 0 := by
    intro k hk hnotmem
    rw [Finset.mem_Icc] at hk
    have hndvd_s : ¬ s ∣ k := by
      rintro ⟨m, rfl⟩
      apply hnotmem
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0
        have hm' : m = 0 := by omega
        subst hm'
        omega
      · exact (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [mul_comm]; exact hk.2)
    have hndvd_p : ¬ p ∣ q ^ (2 * k) - 1 := by
      rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hq_prime.pos, hq_ord_p, ← h2s]
      intro hdvd
      exact hndvd_s ((Nat.mul_dvd_mul_iff_left two_pos).mp hdvd)
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hndvd_p
  have hinj : Set.InjOn (fun m ↦ s * m) (Finset.Icc 1 r : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hs_pos h
  calc
    ∑ k ∈ Finset.Icc 1 g, padicValNat p (q ^ (2 * k) - 1)
        = ∑ k ∈ (Finset.Icc 1 r).image (fun m ↦ s * m),
            padicValNat p (q ^ (2 * k) - 1) :=
          (Finset.sum_subset hsub hzero_outside).symm
    _ = ∑ m ∈ Finset.Icc 1 r, padicValNat p (q ^ (2 * (s * m)) - 1) :=
          Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)
    _ = ∑ m ∈ Finset.Icc 1 r, (1 + padicValNat p m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hexp : 2 * (s * m) = (p - 1) * m := by
            rw [← mul_assoc, h2s]
          rw [hexp, pow_mul,
            Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_sub_one hp.out hqp_ge hm.1 hlte_dvd,
            hvp_one]
    _ = r + padicValNat p r.factorial := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
            Nat.add_sub_cancel, sum_Icc_padicValNat_eq_factorial, mul_one]

/-! ### Part 3: The Silverberg–Minkowski GCD Theorem -/

/-- The set of orders $\{\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert : q \ge 3\text{ prime}\}$
of the finite symplectic groups of genus `g` over odd prime fields. -/
def oddPrimeSymplecticCardSet (g : ℕ) : Set ℕ :=
  {d : ℕ | ∃ (q : ℕ) (_ : Fact q.Prime), 3 ≤ q ∧
    d = Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))}

/-- Definitional unfolding of `oddPrimeSymplecticCardSet`. -/
lemma oddPrimeSymplecticCardSet_def (g : ℕ) :
    oddPrimeSymplecticCardSet g =
      {d : ℕ | ∃ (q : ℕ) (_ : Fact q.Prime), 3 ≤ q ∧
        d = Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))} :=
  rfl

/-- Membership characterization for `oddPrimeSymplecticCardSet`. -/
@[simp, grind =]
lemma mem_oddPrimeSymplecticCardSet_iff (g d : ℕ) :
    d ∈ oddPrimeSymplecticCardSet g ↔
      ∃ (q : ℕ) (_ : Fact q.Prime), 3 ≤ q ∧
        d = Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q)) :=
  Iff.rfl

/-- **Silverberg–Minkowski GCD Theorem (set-level `Nat.setGcd` form)**: for every genus
$g \in \mathbb{N}$,
$$\gcd\bigl\{\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert : q \ge 3\text{ prime}\bigr\}
  = M(2g).$$ -/
theorem setGcd_oddPrimeSymplecticCardSet (g : ℕ) :
    Nat.setGcd (oddPrimeSymplecticCardSet g) = PaperLib.Nat.minkowskiNumber (2 * g) := by
  have h3_prime : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3_mem : Nat.card (Matrix.symplecticGroup (Fin g) (ZMod 3)) ∈
      oddPrimeSymplecticCardSet g :=
    ⟨3, h3_prime, le_rfl, rfl⟩
  have h3_ne : Nat.card (Matrix.symplecticGroup (Fin g) (ZMod 3)) ≠ 0 := by
    rw [natCard_eq (K := ZMod 3), ZMod.card]
    exact (symplecticGroupOrder_pos (by decide) g).ne'
  refine PaperLib.Nat.setGcd_eq_of_padicValNat (PaperLib.Nat.minkowskiNumber_pos (2 * g))
    ⟨_, h3_mem, h3_ne⟩ ?_ ?_
  · intro p hp x hx
    rcases (mem_oddPrimeSymplecticCardSet_iff g x).mp hx with ⟨q, hq, hq3, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpow : p ^ padicValNat p (PaperLib.Nat.minkowskiNumber (2 * g)) ∣
        PaperLib.Nat.minkowskiNumber (2 * g) := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (PaperLib.Nat.minkowskiNumber (2 * g))
    exact hpow.trans (minkowskiNumber_two_mul_dvd_natCard_zmod g q hq3)
  · intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨Nat.card (Matrix.symplecticGroup (Fin g) (ZMod 3)), h3_mem, h3_ne, ?_⟩
      rw [padicValNat_two_natCard_zmod_three]
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq, hq3, hval⟩ := exists_prime_ge_three_padicValNat_natCard_zmod_eq g p hp2
      have hq_ne : Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q)) ≠ 0 := by
        rw [natCard_eq (K := ZMod q), ZMod.card]
        exact (symplecticGroupOrder_pos hq.out.two_le g).ne'
      exact ⟨Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q)), ⟨q, hq, hq3, rfl⟩, hq_ne,
        hval.le⟩

/-- **Silverberg–Minkowski GCD Theorem (universal `PaperLib.Nat.IsSetGcd` form)**: for every genus
$g \in \mathbb{N}$, $M(2g)$ is the greatest common divisor of
$\{\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert : q \ge 3\text{ prime}\}$. -/
theorem isSetGcd_oddPrimeSymplecticCardSet (g : ℕ) :
    PaperLib.Nat.IsSetGcd (oddPrimeSymplecticCardSet g)
      (PaperLib.Nat.minkowskiNumber (2 * g)) := by
  rw [← setGcd_oddPrimeSymplecticCardSet g]
  exact PaperLib.Nat.isSetGcd_setGcd (oddPrimeSymplecticCardSet g)

/-- **Universal common-divisor corollary**: if $D \in \mathbb{N}$ divides
$\lvert \mathrm{Sp}_{2g}(\mathbb{F}_q) \rvert$ for every odd prime $q \ge 3$, then
$D \mid M(2g)$. -/
theorem dvd_minkowskiNumber_two_mul_of_forall_dvd_natCard_zmod {g D : ℕ}
    (h : ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
      D ∣ Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))) :
    D ∣ PaperLib.Nat.minkowskiNumber (2 * g) := by
  rw [← setGcd_oddPrimeSymplecticCardSet g]
  refine PaperLib.Nat.dvd_setGcd fun d hd ↦ ?_
  rcases (mem_oddPrimeSymplecticCardSet_iff g d).mp hd with ⟨q, hq, hq3, rfl⟩
  exact h q hq3

/-! ### Part 4: Concrete Genus Witnesses -/

/-- Concrete genus-$0$ witness: the Silverberg–Minkowski GCD equals `1`. -/
theorem setGcd_oddPrimeSymplecticCardSet_zero :
    Nat.setGcd (oddPrimeSymplecticCardSet 0) = 1 := by
  rw [setGcd_oddPrimeSymplecticCardSet, mul_zero, PaperLib.Nat.minkowskiNumber_zero]

/-- Concrete genus-$1$ witness: the Silverberg–Minkowski GCD equals `24`. -/
theorem setGcd_oddPrimeSymplecticCardSet_one :
    Nat.setGcd (oddPrimeSymplecticCardSet 1) = 24 := by
  rw [setGcd_oddPrimeSymplecticCardSet, mul_one, PaperLib.Nat.minkowskiNumber_two]

/-- Positive non-vacuity witness for `oddPrimeSymplecticCardSet`: $24$ belongs to
`oddPrimeSymplecticCardSet 1` (realized by $q = 3$). -/
theorem twenty_four_mem_oddPrimeSymplecticCardSet_one :
    24 ∈ oddPrimeSymplecticCardSet 1 :=
  ⟨3, ⟨by decide⟩, le_rfl, natCard_zmod_three_one.symm⟩

/-- Negative witness for `oddPrimeSymplecticCardSet`: $1$ does not belong to
`oddPrimeSymplecticCardSet 1` (every element is divisible by $24$). -/
theorem one_not_mem_oddPrimeSymplecticCardSet_one :
    1 ∉ oddPrimeSymplecticCardSet 1 := by
  intro hmem
  have hdvd : 24 ∣ 1 := by
    have h := PaperLib.Nat.setGcd_dvd hmem
    rwa [setGcd_oddPrimeSymplecticCardSet_one] at h
  omega

end Matrix.SymplecticGroup
