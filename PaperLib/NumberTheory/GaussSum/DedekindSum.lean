module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

import TauCeti.Data.ZMod.Count

/-!
# Classical Dedekind Sums and Dedekind's Reciprocity Law

This module defines the classical Dedekind sum `GaussSum.dedekindSum` via the midpoint-regularized
first periodic Bernoulli function `Rat.periodicBernoulli 1` from
`PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli`, establishes its boundary values,
sign symmetries, integer-multiple periodicity, unit-numerator closed form, and modular-inverse
symmetry, and proves Dedekind's reciprocity law for positive coprime moduli via Raabe's
multiplication identity and Chinese Remainder reindexing.

## Main declarations

- `GaussSum.dedekindSum`, `GaussSum.dedekindSum_def`: classical Dedekind
  sum $s(a, c) = \sum_{k=0}^{|c|-1} \widetilde{B}_1(k / |c|)\,\widetilde{B}_1(a k / |c|) \in
  \mathbb{Q}$.
- `GaussSum.dedekindSum_zero_right`, `GaussSum.dedekindSum_one_right`,
  `GaussSum.dedekindSum_neg_one_right`, `GaussSum.dedekindSum_zero_left`,
  `GaussSum.dedekindSum_neg_right`, `GaussSum.dedekindSum_neg_left`,
  `GaussSum.dedekindSum_add_mul`, `GaussSum.dedekindSum_congr`, `GaussSum.dedekindSum_self`:
  boundary evaluations, parity symmetries, and periodicity modulo $c$.
- `GaussSum.dedekindSum_one_left`, `GaussSum.dedekindSum_one_two`,
  `GaussSum.dedekindSum_one_three`: closed form $s(1, c) = (c - 1)(c - 2) / (12 c)$ for $c \ge 1$
  and explicit evaluations $s(1, 2) = 0$ and $s(1, 3) = 1 / 18$.
- `GaussSum.dedekindSum_eq_of_mul_modEq_one`: modular-inverse symmetry $s(a, c) = s(d, c)$ when
  $a d \equiv 1 \pmod{c}$.
- `GaussSum.dedekindSum_reciprocity_nat`, `GaussSum.dedekindSum_reciprocity`: Dedekind's
  reciprocity law in cleared-denominator and rational quotient forms for positive coprime $a, c$.
-/

@[expose] public section

open Finset

namespace GaussSum

section PrivateHelpers

private lemma sum_range_cast_rat (c : ℕ) :
    ∑ k ∈ range c, (k : ℚ) = (c : ℚ) * ((c : ℚ) - 1) / 2 := by
  induction c with
  | zero => simp
  | succ c ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_cast_rat (c : ℕ) :
    ∑ k ∈ range c, (k : ℚ) ^ 2 = (c : ℚ) * ((c : ℚ) - 1) * (2 * (c : ℚ) - 1) / 6 := by
  induction c with
  | zero => simp
  | succ c ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma sum_mul_div_periodic {c : ℕ} (hc : 0 < c) {a : ℕ} (hcop : Nat.Coprime a c)
    (f : ℚ → ℚ) (hf : ∀ (x : ℚ) (z : ℤ), f (x + (z : ℚ)) = f x) :
    ∑ k ∈ range c, f ((a : ℚ) * (k : ℚ) / (c : ℚ)) = ∑ k ∈ range c, f ((k : ℚ) / (c : ℚ)) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hunit : IsUnit (a : ZMod c) := (ZMod.isUnit_iff_coprime a c).mpr hcop
  let e : ZMod c ≃ ZMod c := hunit.unit.mulLeft
  rw [← ZMod.sum_val_eq_sum_range (fun k ↦ f ((a : ℚ) * (k : ℚ) / (c : ℚ))),
    ← ZMod.sum_val_eq_sum_range (fun k ↦ f ((k : ℚ) / (c : ℚ))),
    ← Equiv.sum_comp e (fun x : ZMod c ↦ f ((x.val : ℚ) / (c : ℚ)))]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have he_val : ((e x).val : ℤ) ≡ (a : ℤ) * (x.val : ℤ) [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  obtain ⟨q, hq⟩ := he_val.symm.dvd
  have hZ : ((e x).val : ℤ) = (a : ℤ) * (x.val : ℤ) + (c : ℤ) * q := by linarith
  have hQ : ((e x).val : ℚ) = (a : ℚ) * (x.val : ℚ) + (c : ℚ) * (q : ℚ) := by exact_mod_cast hZ
  have hdiv : ((e x).val : ℚ) / (c : ℚ) = (a : ℚ) * (x.val : ℚ) / (c : ℚ) + (q : ℚ) := by
    rw [hQ]; field_simp
  symm
  rw [hdiv, hf]

private lemma sum_neg_div_periodic {c : ℕ} (hc : 0 < c) (f : ℚ → ℚ)
    (hf : ∀ (x : ℚ) (z : ℤ), f (x + (z : ℚ)) = f x) (t : ℚ) :
    ∑ k ∈ range c, f (t - (k : ℚ) / (c : ℚ)) = ∑ m ∈ range c, f (t + (m : ℚ) / (c : ℚ)) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [← ZMod.sum_val_eq_sum_range (fun k ↦ f (t - (k : ℚ) / (c : ℚ))),
    ← ZMod.sum_val_eq_sum_range (fun m ↦ f (t + (m : ℚ) / (c : ℚ))),
    ← Equiv.sum_comp (Equiv.neg (ZMod c)) (fun x : ZMod c ↦ f (t + (x.val : ℚ) / (c : ℚ)))]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have he_val : (((Equiv.neg (ZMod c) x).val : ℤ)) ≡ -(x.val : ℤ) [ZMOD (c : ℤ)] := by
    rw [Equiv.neg_apply, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_neg,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := he_val.symm.dvd
  have hZ : ((Equiv.neg (ZMod c) x).val : ℤ) = -(x.val : ℤ) + (c : ℤ) * q := by linarith
  have hQ : ((Equiv.neg (ZMod c) x).val : ℚ) = -(x.val : ℚ) + (c : ℚ) * (q : ℚ) := by
    exact_mod_cast hZ
  have hdiv : t + ((Equiv.neg (ZMod c) x).val : ℚ) / (c : ℚ) =
      (t - (x.val : ℚ) / (c : ℚ)) + (q : ℚ) := by
    rw [hQ]; field_simp; ring
  symm
  rw [hdiv, hf]

private lemma sum_crt_sub_periodic {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c)
    (f : ℚ → ℚ) (hf : ∀ (x : ℚ) (z : ℤ), f (x + (z : ℚ)) = f x) :
    ∑ j ∈ range a, ∑ k ∈ range c, f ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
      ∑ r ∈ range (a * c), f ((r : ℚ) / ((a * c : ℕ) : ℚ)) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero c := ⟨hc.ne'⟩
  have hac_pos : 0 < a * c := mul_pos ha hc
  have : NeZero (a * c) := ⟨hac_pos.ne'⟩
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h1 : ∑ j ∈ range a, ∑ k ∈ range c, f ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
      ∑ p : ZMod a × ZMod c, f ((p.1.val : ℚ) / (a : ℚ) - (p.2.val : ℚ) / (c : ℚ)) := by
    rw [← ZMod.sum_val_eq_sum_range
      (fun j ↦ ∑ k ∈ range c, f ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)))]
    have hinner : ∀ x : ZMod a,
        ∑ k ∈ range c, f ((x.val : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
          ∑ y : ZMod c, f ((x.val : ℚ) / (a : ℚ) - (y.val : ℚ) / (c : ℚ)) :=
      fun x ↦ (ZMod.sum_val_eq_sum_range
        (fun k ↦ f ((x.val : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)))).symm
    simp_rw [hinner]
    exact (Fintype.sum_prod_type fun p : ZMod a × ZMod c ↦
      f ((p.1.val : ℚ) / (a : ℚ) - (p.2.val : ℚ) / (c : ℚ))).symm
  let map_crt : ZMod a × ZMod c → ZMod (a * c) :=
    fun p ↦ ((p.1.val : ℤ) * (c : ℤ) - (p.2.val : ℤ) * (a : ℤ) : ℤ)
  have hbij_crt : Function.Bijective map_crt := by
    refine (Fintype.bijective_iff_injective_and_card map_crt).mpr ⟨?_, by simp [ZMod.card]⟩
    intro p q hpq
    have hZ : (p.1.val : ℤ) * (c : ℤ) - (p.2.val : ℤ) * (a : ℤ) ≡
        (q.1.val : ℤ) * (c : ℤ) - (q.2.val : ℤ) * (a : ℤ) [ZMOD ((a * c : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      exact hpq
    obtain ⟨m, hm⟩ := hZ.symm.dvd
    have ha_dvd : (a : ℤ) ∣ ((p.1.val : ℤ) - (q.1.val : ℤ)) * (c : ℤ) :=
      ⟨m * (c : ℤ) + (p.2.val : ℤ) - (q.2.val : ℤ), by push_cast at hm; linear_combination hm⟩
    have hc_dvd : (c : ℤ) ∣ ((q.2.val : ℤ) - (p.2.val : ℤ)) * (a : ℤ) :=
      ⟨m * (a : ℤ) - (p.1.val : ℤ) + (q.1.val : ℤ), by push_cast at hm; linear_combination hm⟩
    have hcopZ : IsCoprime (a : ℤ) (c : ℤ) := Nat.Coprime.isCoprime hcop
    have hpq1_dvd : (a : ℤ) ∣ (p.1.val : ℤ) - (q.1.val : ℤ) :=
      hcopZ.dvd_of_dvd_mul_right ha_dvd
    have hpq2_dvd : (c : ℤ) ∣ (q.2.val : ℤ) - (p.2.val : ℤ) :=
      hcopZ.symm.dvd_of_dvd_mul_right hc_dvd
    have hp1_lt := ZMod.val_lt p.1
    have hq1_lt := ZMod.val_lt q.1
    have hp2_lt := ZMod.val_lt p.2
    have hq2_lt := ZMod.val_lt q.2
    have hval1 : p.1.val = q.1.val := by
      obtain ⟨k1, hk1⟩ := hpq1_dvd
      have hk1_0 : k1 = 0 := by nlinarith
      have hZ1 : (p.1.val : ℤ) = (q.1.val : ℤ) := by
        rw [hk1_0, mul_zero, sub_eq_zero] at hk1; exact hk1
      exact Int.ofNat.inj hZ1
    have hval2 : p.2.val = q.2.val := by
      obtain ⟨k2, hk2⟩ := hpq2_dvd
      have hk2_0 : k2 = 0 := by nlinarith
      have hZ2 : (p.2.val : ℤ) = (q.2.val : ℤ) := by
        rw [hk2_0, mul_zero, sub_eq_zero] at hk2; exact hk2.symm
      exact Int.ofNat.inj hZ2
    exact Prod.ext (ZMod.val_injective a hval1) (ZMod.val_injective c hval2)
  rw [h1, ← ZMod.sum_val_eq_sum_range (n := a * c),
    ← Equiv.sum_comp (Equiv.ofBijective map_crt hbij_crt)
      (fun r : ZMod (a * c) ↦ f ((r.val : ℚ) / ((a * c : ℕ) : ℚ)))]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  have hmod : (((map_crt p).val : ℤ)) ≡
      (p.1.val : ℤ) * (c : ℤ) - (p.2.val : ℤ) * (a : ℤ) [ZMOD ((a * c : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := hmod.symm.dvd
  have hZ : ((map_crt p).val : ℤ) =
      (p.1.val : ℤ) * (c : ℤ) - (p.2.val : ℤ) * (a : ℤ) + ((a * c : ℕ) : ℤ) * q := by linarith
  have hQ : ((map_crt p).val : ℚ) =
      (p.1.val : ℚ) * (c : ℚ) - (p.2.val : ℚ) * (a : ℚ) + (a : ℚ) * (c : ℚ) * (q : ℚ) := by
    exact_mod_cast hZ
  have hdiv : ((map_crt p).val : ℚ) / ((a * c : ℕ) : ℚ) =
      ((p.1.val : ℚ) / (a : ℚ) - (p.2.val : ℚ) / (c : ℚ)) + (q : ℚ) := by
    push_cast; rw [hQ]; field_simp
  symm
  change f (((map_crt p).val : ℚ) / ((a * c : ℕ) : ℚ)) =
    f ((p.1.val : ℚ) / (a : ℚ) - (p.2.val : ℚ) / (c : ℚ))
  rw [hdiv, hf]

private lemma sub_periodicBernoulli_one_sq_of_mem_Ioo {u : ℚ} (hu1 : -1 < u) (hu2 : u < 1)
    (hu0 : u ≠ 0) :
    (u - Rat.periodicBernoulli 1 u) ^ 2 = 1 / 4 := by
  rcases lt_or_gt_of_ne hu0 with hneg | hpos
  · have hfr : Int.fract u = u + 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
    have hne : Int.fract u ≠ 0 := by rw [hfr]; linarith
    rw [Rat.periodicBernoulli_one, ite_eq_right hne, hfr]
    ring
  · have hfr : Int.fract u = u :=
      Int.fract_eq_self.mpr ⟨le_of_lt hpos, hu2⟩
    have hne : Int.fract u ≠ 0 := by rw [hfr]; linarith
    rw [Rat.periodicBernoulli_one, ite_eq_right hne, hfr]
    ring

private lemma double_sum_sub_periodicBernoulli_sq {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    ∑ j ∈ range a, ∑ k ∈ range c,
      (((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) -
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) ^ 2 =
      ((a : ℚ) * (c : ℚ) - 1) / 4 := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
  have haQ : (a : ℚ) ≠ 0 := ha_pos.ne'
  have hcQ : (c : ℚ) ≠ 0 := hc_pos.ne'
  have hterm : ∀ j ∈ range a, ∀ k ∈ range c,
      (((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) -
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) ^ 2 =
      if j = 0 ∧ k = 0 then 0 else 1 / 4 := by
    intro j hj k hk
    by_cases h0 : j = 0 ∧ k = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
    · rw [ite_eq_right h0]
      have hj_lt : j < a := mem_range.mp hj
      have hk_lt : k < c := mem_range.mp hk
      have hj_div_lt : (j : ℚ) / (a : ℚ) < 1 := (div_lt_one ha_pos).mpr (Nat.cast_lt.mpr hj_lt)
      have hk_div_lt : (k : ℚ) / (c : ℚ) < 1 := (div_lt_one hc_pos).mpr (Nat.cast_lt.mpr hk_lt)
      have hj_div_nn : (0 : ℚ) ≤ (j : ℚ) / (a : ℚ) := by positivity
      have hk_div_nn : (0 : ℚ) ≤ (k : ℚ) / (c : ℚ) := by positivity
      have hne_zero : (j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ) ≠ 0 := by
        intro heq
        have hmulQ : (j : ℚ) * (c : ℚ) = (k : ℚ) * (a : ℚ) := by
          have := sub_eq_zero.mp heq
          field_simp at this
          linarith
        have hmulN : j * c = k * a := by exact_mod_cast hmulQ
        have ha_dvd_j : a ∣ j := hcop.dvd_of_dvd_mul_right ⟨k, by linarith⟩
        have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt ha_dvd_j hj_lt
        have hk0 : k = 0 := by subst hj0; simp only [zero_mul, zero_eq_mul] at hmulN; omega
        exact h0 ⟨hj0, hk0⟩
      exact sub_periodicBernoulli_one_sq_of_mem_Ioo (by linarith) (by linarith) hne_zero
  rw [sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ hterm j hj k hk]
  have hinner : ∀ j ∈ range a,
      (∑ k ∈ range c, if j = 0 ∧ k = 0 then (0 : ℚ) else 1 / 4) =
        if j = 0 then ((c : ℚ) - 1) / 4 else (c : ℚ) / 4 := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0
      simp only [true_and, ↓reduceIte]
      have hadd : (∑ k ∈ range c, if k = 0 then (0 : ℚ) else 1 / 4) + 1 / 4 =
          ∑ _k ∈ range c, (1 / 4 : ℚ) := by
        have hsp : ∀ k ∈ range c,
            (if k = 0 then (0 : ℚ) else (1 / 4 : ℚ)) + (if k = 0 then (1 / 4 : ℚ) else 0) =
              1 / 4 := by
          intro k _; by_cases hk0 : k = 0 <;> simp [hk0]
        rw [← sum_congr rfl hsp, sum_add_distrib]
        simp [hc]
      rw [sum_const, card_range, nsmul_eq_mul] at hadd
      linarith
    · simp only [hj0, false_and, ↓reduceIte, sum_const, card_range, nsmul_eq_mul]
      ring
  rw [sum_congr rfl hinner]
  have houter : (∑ j ∈ range a, if j = 0 then ((c : ℚ) - 1) / 4 else (c : ℚ) / 4) + 1 / 4 =
      ∑ _j ∈ range a, ((c : ℚ) / 4) := by
    have hsp : ∀ j ∈ range a,
        (if j = 0 then ((c : ℚ) - 1) / 4 else (c : ℚ) / 4) +
          (if j = 0 then (1 / 4 : ℚ) else 0) = (c : ℚ) / 4 := by
      intro j _
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte]; ring
      · simp [hj0]
    rw [← sum_congr rfl hsp, sum_add_distrib]
    simp [ha]
  rw [sum_const, card_range, nsmul_eq_mul] at houter
  linarith

private lemma double_sum_sub_sq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    ∑ j ∈ range a, ∑ k ∈ range c, ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2 =
      (c : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / (6 * (a : ℚ)) -
        ((a : ℚ) - 1) * ((c : ℚ) - 1) / 2 +
        (a : ℚ) * ((c : ℚ) - 1) * (2 * (c : ℚ) - 1) / (6 * (c : ℚ)) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hexp : ∀ j k : ℕ, ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2 =
      (1 / (a : ℚ) ^ 2) * (j : ℚ) ^ 2 -
        2 * ((j : ℚ) * ((1 / (a : ℚ)) * ((k : ℚ) * (1 / (c : ℚ))))) +
        (1 / (c : ℚ) ^ 2) * (k : ℚ) ^ 2 := fun j k ↦ by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
  have hs1 : ∑ j ∈ range a, ∑ _k ∈ range c, (1 / (a : ℚ) ^ 2) * (j : ℚ) ^ 2 =
      (c : ℚ) * (1 / (a : ℚ) ^ 2) * (∑ j ∈ range a, (j : ℚ) ^ 2) := by
    simp_rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]; ring
  have hs2 : ∑ j ∈ range a, ∑ k ∈ range c,
        2 * ((j : ℚ) * ((1 / (a : ℚ)) * ((k : ℚ) * (1 / (c : ℚ))))) =
      2 * (1 / (a : ℚ)) * (∑ j ∈ range a, (j : ℚ)) *
        ((1 / (c : ℚ)) * (∑ k ∈ range c, (k : ℚ))) := by
    simp_rw [← mul_sum, ← sum_mul]; ring
  have hs3 : ∑ _j ∈ range a, ∑ k ∈ range c, (1 / (c : ℚ) ^ 2) * (k : ℚ) ^ 2 =
      (a : ℚ) * (1 / (c : ℚ) ^ 2) * (∑ k ∈ range c, (k : ℚ) ^ 2) := by
    simp_rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum]; ring
  rw [hs1, hs2, hs3, sum_range_sq_cast_rat, sum_range_cast_rat, sum_range_cast_rat,
    sum_range_sq_cast_rat]
  field_simp

end PrivateHelpers

/-! ### Classical Dedekind sum and basic symmetries -/

/-- The classical Dedekind sum
$s(a, c) := \sum_{k=0}^{|c|-1} \widetilde{B}_1(k / |c|)\,\widetilde{B}_1(a k / |c|) \in \mathbb{Q}$
for integers $a, c \in \mathbb{Z}$, with $s(a, 0) = 0$. -/
noncomputable def dedekindSum (a c : ℤ) : ℚ :=
  ∑ k ∈ range c.natAbs,
    Rat.periodicBernoulli 1 ((k : ℚ) / (c.natAbs : ℚ)) *
      Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ))

/-- Definitional unfolding of `GaussSum.dedekindSum`. -/
theorem dedekindSum_def (a c : ℤ) :
    dedekindSum a c =
      ∑ k ∈ range c.natAbs,
        Rat.periodicBernoulli 1 ((k : ℚ) / (c.natAbs : ℚ)) *
          Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) := rfl

/-- At modulus $c = 0$, the Dedekind sum vanishes: $s(a, 0) = 0$. -/
@[simp, grind =] theorem dedekindSum_zero_right (a : ℤ) : dedekindSum a 0 = 0 := by
  simp [dedekindSum]

/-- At modulus $c = 1$, the Dedekind sum vanishes: $s(a, 1) = 0$. -/
@[simp, grind =] theorem dedekindSum_one_right (a : ℤ) : dedekindSum a 1 = 0 := by
  simp [dedekindSum]

/-- At modulus $c = -1$, the Dedekind sum vanishes: $s(a, -1) = 0$. -/
@[grind =] theorem dedekindSum_neg_one_right (a : ℤ) : dedekindSum a (-1) = 0 := by
  simp [dedekindSum]

/-- At numerator $a = 0$, the Dedekind sum vanishes: $s(0, c) = 0$. -/
@[simp, grind =] theorem dedekindSum_zero_left (c : ℤ) : dedekindSum 0 c = 0 := by
  simp [dedekindSum, Rat.periodicBernoulli_one_of_fract_eq_zero]

/-- Evenness of `GaussSum.dedekindSum` in the modulus: $s(a, -c) = s(a, c)$. -/
@[simp, grind =]
theorem dedekindSum_neg_right (a c : ℤ) : dedekindSum a (-c) = dedekindSum a c := by
  simp [dedekindSum]

/-- Oddness of `GaussSum.dedekindSum` in the numerator: $s(-a, c) = -s(a, c)$. -/
@[simp, grind =]
theorem dedekindSum_neg_left (a c : ℤ) : dedekindSum (-a) c = -dedekindSum a c := by
  rw [dedekindSum_def, dedekindSum_def, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have hneg : ((-a : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ) =
      -((a : ℚ) * (k : ℚ) / (c.natAbs : ℚ)) := by push_cast; ring
  rw [hneg, Rat.periodicBernoulli_neg]
  ring

/-- Periodicity of `GaussSum.dedekindSum` under adding an integer multiple of $c$ to $a$:
$s(a + q c, c) = s(a, c)$. -/
@[simp, grind =] theorem dedekindSum_add_mul (a q c : ℤ) :
    dedekindSum (a + q * c) c = dedekindSum a c := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hcQ : (c.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hc0)
  rw [dedekindSum_def, dedekindSum_def]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 1
  rcases Int.natAbs_eq c with hc | hc
  · have hc' : (c : ℚ) = (c.natAbs : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) hc
    have hshift : ((a + q * c : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ) =
        (a : ℚ) * (k : ℚ) / (c.natAbs : ℚ) + ((q * (k : ℤ) : ℤ) : ℚ) := by
      push_cast; rw [hc']; field_simp
    rw [hshift, Rat.periodicBernoulli_add_intCast]
  · have hc' : (c : ℚ) = -(c.natAbs : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) hc
    have hshift : ((a + q * c : ℤ) : ℚ) * (k : ℚ) / (c.natAbs : ℚ) =
        (a : ℚ) * (k : ℚ) / (c.natAbs : ℚ) + ((-q * (k : ℤ) : ℤ) : ℚ) := by
      push_cast; rw [hc']; field_simp
    rw [hshift, Rat.periodicBernoulli_add_intCast]

/-- Congruence invariance of `GaussSum.dedekindSum` modulo $c$: if $a_1 \equiv a_2 \pmod{c}$, then
$s(a_1, c) = s(a_2, c)$. -/
theorem dedekindSum_congr {a₁ a₂ c : ℤ} (h : a₁ ≡ a₂ [ZMOD c]) :
    dedekindSum a₁ c = dedekindSum a₂ c := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  have ha : a₁ = a₂ + q * c := by linarith
  rw [ha, dedekindSum_add_mul]

/-- Self-modulus vanishing of `GaussSum.dedekindSum`: $s(c, c) = 0$. -/
@[simp, grind =] theorem dedekindSum_self (c : ℤ) : dedekindSum c c = 0 := by
  simpa using dedekindSum_add_mul 0 1 c

/-- Closed-form evaluation of the unit-numerator Dedekind sum for $c \ge 1$:
$s(1, c) = \frac{(c - 1)(c - 2)}{12 c}$. -/
theorem dedekindSum_one_left {c : ℕ} (hc : 0 < c) :
    dedekindSum 1 (c : ℤ) = ((c : ℚ) - 1) * ((c : ℚ) - 2) / (12 * (c : ℚ)) := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
  have hcQ : (c : ℚ) ≠ 0 := hc_pos.ne'
  rw [dedekindSum_def, Int.natAbs_natCast, Int.cast_one]
  have hterm : ∀ k ∈ range c,
      Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli 1 (1 * (k : ℚ) / (c : ℚ)) =
      if k = 0 then 0 else ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2 := by
    intro k hk
    rw [one_mul]
    by_cases hk0 : k = 0
    · subst hk0
      simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
    · have hk_lt : k < c := mem_range.mp hk
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hdiv_pos : (0 : ℚ) < (k : ℚ) / (c : ℚ) := div_pos (Nat.cast_pos.mpr hk_pos) hc_pos
      have hdiv_lt : (k : ℚ) / (c : ℚ) < 1 := (div_lt_one hc_pos).mpr (Nat.cast_lt.mpr hk_lt)
      have hfract : Int.fract ((k : ℚ) / (c : ℚ)) = (k : ℚ) / (c : ℚ) :=
        Int.fract_eq_self.mpr ⟨le_of_lt hdiv_pos, hdiv_lt⟩
      have hne0 : Int.fract ((k : ℚ) / (c : ℚ)) ≠ 0 := by rw [hfract]; exact hdiv_pos.ne'
      rw [ite_eq_right hk0, Rat.periodicBernoulli_one, ite_eq_right hne0, hfract, sq]
  rw [sum_congr rfl hterm]
  have hsum_add : (∑ k ∈ range c, if k = 0 then (0 : ℚ) else ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2) +
      (1 / 4 : ℚ) = ∑ k ∈ range c, ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2 := by
    have hsplit : ∀ k ∈ range c,
        (if k = 0 then (0 : ℚ) else ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2) +
          (if k = 0 then (1 / 4 : ℚ) else 0) = ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2 := by
      intro k _
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · simp [hk0]
    rw [← sum_congr rfl hsplit, sum_add_distrib]
    simp [hc]
  have hexpand : ∑ k ∈ range c, ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2 =
      (1 / (c : ℚ) ^ 2) * (∑ k ∈ range c, (k : ℚ) ^ 2) -
        (1 / (c : ℚ)) * (∑ k ∈ range c, (k : ℚ)) + (c : ℚ) * (1 / 4) := by
    have h1 : ∀ k : ℕ, ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2 =
        (1 / (c : ℚ) ^ 2) * (k : ℚ) ^ 2 - (1 / (c : ℚ)) * (k : ℚ) + 1 / 4 := fun k ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [sum_range_sq_cast_rat, sum_range_cast_rat] at hexpand
  have hgoal : ∑ k ∈ range c, (if k = 0 then (0 : ℚ) else ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2) =
      (∑ k ∈ range c, ((k : ℚ) / (c : ℚ) - 1 / 2) ^ 2) - 1 / 4 := by linarith
  rw [hgoal, hexpand]
  field_simp
  ring

/-- Concrete evaluation $s(1, 2) = 0$. -/
theorem dedekindSum_one_two : dedekindSum 1 2 = 0 := by
  simpa using dedekindSum_one_left (c := 2) (by decide)

/-- Concrete non-vanishing evaluation $s(1, 3) = 1 / 18$. -/
theorem dedekindSum_one_three : dedekindSum 1 3 = 1 / 18 := by
  have h := dedekindSum_one_left (c := 3) (by decide)
  norm_num at h
  exact h

/-! ### Modular-inverse symmetry -/

/-- Modular-inverse symmetry of the Dedekind sum: for every $c \in \mathbb{N}$ and all
$a, d \in \mathbb{Z}$ satisfying $a d \equiv 1 \pmod{c}$, one has $s(a, c) = s(d, c)$. -/
theorem dedekindSum_eq_of_mul_modEq_one {c : ℕ} {a d : ℤ} (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    dedekindSum a (c : ℤ) = dedekindSum d (c : ℤ) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have : NeZero c := ⟨hc0⟩
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  rw [dedekindSum_def, dedekindSum_def, Int.natAbs_natCast]
  have hd_zmod : (a : ZMod c) * (d : ZMod c) = 1 := by
    have hc : (a : ZMod c) * (d : ZMod c) = ((a * d : ℤ) : ZMod c) := by push_cast; rfl
    have h1 : (1 : ZMod c) = ((1 : ℤ) : ZMod c) := by simp
    rw [hc, h1]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr had
  let e : ZMod c ≃ ZMod c :=
    { toFun := fun x ↦ (d : ZMod c) * x
      invFun := fun x ↦ (a : ZMod c) * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, hd_zmod, one_mul]
      right_inv := fun x ↦ by
        dsimp only; rw [← mul_assoc, mul_comm (d : ZMod c), hd_zmod, one_mul] }
  rw [← ZMod.sum_val_eq_sum_range
      (fun k ↦ Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ))),
    ← ZMod.sum_val_eq_sum_range
      (fun k ↦ Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli 1 ((d : ℚ) * (k : ℚ) / (c : ℚ))),
    ← e.sum_comp]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  have he_val : ((e x).val : ℤ) ≡ d * (x.val : ℤ) [ZMOD (c : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have hcast1 : (((e x).val : ℤ) : ZMod c) = e x := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hcast2 : ((d * (x.val : ℤ) : ℤ) : ZMod c) = (d : ZMod c) * x := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast1, hcast2]
    rfl
  obtain ⟨q1, hq1⟩ := he_val.symm.dvd
  have hval1 : ((e x).val : ℚ) / (c : ℚ) = (d : ℚ) * (x.val : ℚ) / (c : ℚ) + (q1 : ℤ) := by
    have hZ : ((e x).val : ℤ) = d * (x.val : ℤ) + (c : ℤ) * q1 := by linarith
    have hQ : ((e x).val : ℚ) = (d : ℚ) * (x.val : ℚ) + (c : ℚ) * (q1 : ℚ) := by exact_mod_cast hZ
    rw [hQ]; field_simp
  obtain ⟨q2, hq2⟩ := had.symm.dvd
  have hval2 : (a : ℚ) * ((e x).val : ℚ) / (c : ℚ) =
      (x.val : ℚ) / (c : ℚ) + ((a * q1 + q2 * (x.val : ℤ)) : ℤ) := by
    have hZ : a * ((e x).val : ℤ) = (x.val : ℤ) + (c : ℤ) * (a * q1 + q2 * (x.val : ℤ)) := by
      have h1 : ((e x).val : ℤ) = d * (x.val : ℤ) + (c : ℤ) * q1 := by linarith
      have h2 : a * d = 1 + (c : ℤ) * q2 := by linarith
      calc a * ((e x).val : ℤ)
        _ = a * (d * (x.val : ℤ) + (c : ℤ) * q1) := by rw [h1]
        _ = (a * d) * (x.val : ℤ) + (c : ℤ) * (a * q1) := by ring
        _ = (1 + (c : ℤ) * q2) * (x.val : ℤ) + (c : ℤ) * (a * q1) := by rw [h2]
        _ = (x.val : ℤ) + (c : ℤ) * (a * q1 + q2 * (x.val : ℤ)) := by ring
    have hQ : (a : ℚ) * ((e x).val : ℚ) =
        (x.val : ℚ) + (c : ℚ) * ((a * q1 + q2 * (x.val : ℤ) : ℤ) : ℚ) := by exact_mod_cast hZ
    rw [hQ]; push_cast; field_simp
  rw [hval1, hval2, Rat.periodicBernoulli_add_intCast, Rat.periodicBernoulli_add_intCast, mul_comm]

/-! ### Dedekind's reciprocity law -/

section ReciprocityHelpers

private lemma sum_div_mul_periodicBernoulli {a c : ℕ} (ha : 0 < a) (hcop : Nat.Coprime c a) :
    ∑ j ∈ range a, ((j : ℚ) / (a : ℚ)) * Rat.periodicBernoulli 1 ((c : ℚ) * (j : ℚ) / (a : ℚ)) =
      dedekindSum (c : ℤ) (a : ℤ) := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  rw [dedekindSum_def, Int.natAbs_natCast, Int.cast_natCast]
  have hterm : ∀ j ∈ range a,
      ((j : ℚ) / (a : ℚ)) * Rat.periodicBernoulli 1 ((c : ℚ) * (j : ℚ) / (a : ℚ)) =
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ)) *
          Rat.periodicBernoulli 1 ((c : ℚ) * (j : ℚ) / (a : ℚ)) +
        (1 / 2 : ℚ) * Rat.periodicBernoulli 1 ((c : ℚ) * (j : ℚ) / (a : ℚ)) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
    · have hj_lt : j < a := mem_range.mp hj
      have hpos : (0 : ℚ) < (j : ℚ) / (a : ℚ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) ha_pos
      have hlt : (j : ℚ) / (a : ℚ) < 1 := (div_lt_one ha_pos).mpr (Nat.cast_lt.mpr hj_lt)
      have hfr : Int.fract ((j : ℚ) / (a : ℚ)) = (j : ℚ) / (a : ℚ) :=
        Int.fract_eq_self.mpr ⟨le_of_lt hpos, hlt⟩
      have hne : Int.fract ((j : ℚ) / (a : ℚ)) ≠ 0 := by rw [hfr]; exact hpos.ne'
      rw [Rat.periodicBernoulli_one ((j : ℚ) / (a : ℚ)), ite_eq_right hne, hfr]
      ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
  have hcop_sum : ∑ j ∈ range a, Rat.periodicBernoulli 1 ((c : ℚ) * (j : ℚ) / (a : ℚ)) = 0 := by
    rw [sum_mul_div_periodic ha hcop (Rat.periodicBernoulli 1)
        (Rat.periodicBernoulli_add_intCast 1),
      Rat.periodicBernoulli_raabe_zero 1 a ha, Rat.periodicBernoulli_zero_of_odd odd_one, mul_zero]
  rw [hcop_sum, mul_zero, add_zero]

private lemma double_sum_mul_periodicBernoulli {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    ∑ j ∈ range a, ∑ k ∈ range c,
      ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
      dedekindSum (a : ℤ) (c : ℤ) + dedekindSum (c : ℤ) (a : ℤ) := by
  have hsplit : ∀ j : ℕ, ∀ k : ℕ,
      ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
      ((j : ℚ) / (a : ℚ)) * Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) +
        ((k : ℚ) / (c : ℚ)) * Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ) - (j : ℚ) / (a : ℚ)) := by
    intro j k
    have hneg : (j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ) =
        -((k : ℚ) / (c : ℚ) - (j : ℚ) / (a : ℚ)) := by ring
    have h2 : -(((k : ℚ) / (c : ℚ)) *
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) =
      ((k : ℚ) / (c : ℚ)) * Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ) - (j : ℚ) / (a : ℚ)) := by
      rw [hneg, Rat.periodicBernoulli_neg]; ring
    linarith [sub_mul ((j : ℚ) / (a : ℚ)) ((k : ℚ) / (c : ℚ))
      (Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)))]
  simp_rw [hsplit, sum_add_distrib]
  have hpart1 : ∑ j ∈ range a, ∑ k ∈ range c,
        ((j : ℚ) / (a : ℚ)) * Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
      dedekindSum (c : ℤ) (a : ℤ) := by
    have hin : ∀ j ∈ range a,
        ∑ k ∈ range c, ((j : ℚ) / (a : ℚ)) *
          Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) =
        ((j : ℚ) / (a : ℚ)) * Rat.periodicBernoulli 1 ((c : ℚ) * (j : ℚ) / (a : ℚ)) := by
      intro j _
      rw [← mul_sum, sum_neg_div_periodic hc (Rat.periodicBernoulli 1)
          (Rat.periodicBernoulli_add_intCast 1) ((j : ℚ) / (a : ℚ)),
        Rat.periodicBernoulli_raabe 1 c hc ((j : ℚ) / (a : ℚ))]
      simp [mul_div_assoc]
    rw [sum_congr rfl hin, sum_div_mul_periodicBernoulli ha hcop.symm]
  have hpart2 : ∑ j ∈ range a, ∑ k ∈ range c,
        ((k : ℚ) / (c : ℚ)) * Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ) - (j : ℚ) / (a : ℚ)) =
      dedekindSum (a : ℤ) (c : ℤ) := by
    rw [sum_comm]
    have hin : ∀ k ∈ range c,
        ∑ j ∈ range a, ((k : ℚ) / (c : ℚ)) *
          Rat.periodicBernoulli 1 ((k : ℚ) / (c : ℚ) - (j : ℚ) / (a : ℚ)) =
        ((k : ℚ) / (c : ℚ)) * Rat.periodicBernoulli 1 ((a : ℚ) * (k : ℚ) / (c : ℚ)) := by
      intro k _
      rw [← mul_sum, sum_neg_div_periodic ha (Rat.periodicBernoulli 1)
          (Rat.periodicBernoulli_add_intCast 1) ((k : ℚ) / (c : ℚ)),
        Rat.periodicBernoulli_raabe 1 a ha ((k : ℚ) / (c : ℚ))]
      simp [mul_div_assoc]
    rw [sum_congr rfl hin, sum_div_mul_periodicBernoulli hc hcop]
  rw [hpart1, hpart2, add_comm]

private lemma double_sum_periodicBernoulli_sq {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    ∑ j ∈ range a, ∑ k ∈ range c,
      Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2 =
      (((a : ℚ) * (c : ℚ)) - 1) * (((a : ℚ) * (c : ℚ)) - 2) / (12 * (a : ℚ) * (c : ℚ)) := by
  have hac_pos : 0 < a * c := mul_pos ha hc
  have hcrt := sum_crt_sub_periodic ha hc hcop (fun t ↦ Rat.periodicBernoulli 1 t ^ 2)
    (fun x z ↦ by rw [Rat.periodicBernoulli_add_intCast])
  rw [hcrt]
  have hs1 := dedekindSum_one_left hac_pos
  rw [dedekindSum_def, Int.natAbs_natCast, Int.cast_one] at hs1
  have hsq : ∑ r ∈ range (a * c),
      Rat.periodicBernoulli 1 ((r : ℚ) / ((a * c : ℕ) : ℚ)) ^ 2 =
    ∑ r ∈ range (a * c),
      Rat.periodicBernoulli 1 ((r : ℚ) / ((a * c : ℕ) : ℚ)) *
        Rat.periodicBernoulli 1 (1 * (r : ℚ) / ((a * c : ℕ) : ℚ)) :=
    sum_congr rfl fun r _ ↦ by rw [one_mul, sq]
  rw [hsq, hs1]
  push_cast
  ring

end ReciprocityHelpers

/-- Dedekind's reciprocity law in cleared-denominator form: for positive coprime natural numbers
$a, c > 0$,
$12 a c\,\bigl(s(a, c) + s(c, a)\bigr) = a^2 + c^2 + 1 - 3 a c$. -/
theorem dedekindSum_reciprocity_nat (a c : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hcop : Nat.Coprime a c) :
    12 * (a : ℚ) * (c : ℚ) * (dedekindSum (a : ℤ) (c : ℤ) + dedekindSum (c : ℤ) (a : ℤ)) =
      (a : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1 - 3 * (a : ℚ) * (c : ℚ) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hSigma := double_sum_sub_periodicBernoulli_sq ha hc hcop
  have hexpand : ∑ j ∈ range a, ∑ k ∈ range c,
      (((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) -
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) ^ 2 =
    (∑ j ∈ range a, ∑ k ∈ range c, ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2) -
      2 * (∑ j ∈ range a, ∑ k ∈ range c,
        ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) *
          Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) +
      (∑ j ∈ range a, ∑ k ∈ range c,
        Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2) := by
    have hsq : ∀ j k : ℕ,
        (((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) -
          Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) ^ 2 =
        ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2 -
          2 * (((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) *
            Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ))) +
          Rat.periodicBernoulli 1 ((j : ℚ) / (a : ℚ) - (k : ℚ) / (c : ℚ)) ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [double_sum_sub_sq ha hc, double_sum_mul_periodicBernoulli ha hc hcop,
    double_sum_periodicBernoulli_sq ha hc hcop] at hexpand
  have hrel : ((a : ℚ) * (c : ℚ) - 1) / 4 =
      (c : ℚ) * ((a : ℚ) - 1) * (2 * (a : ℚ) - 1) / (6 * (a : ℚ)) -
        ((a : ℚ) - 1) * ((c : ℚ) - 1) / 2 +
        (a : ℚ) * ((c : ℚ) - 1) * (2 * (c : ℚ) - 1) / (6 * (c : ℚ)) -
      2 * (dedekindSum (a : ℤ) (c : ℤ) + dedekindSum (c : ℤ) (a : ℤ)) +
      ((a : ℚ) * (c : ℚ) - 1) * ((a : ℚ) * (c : ℚ) - 2) / (12 * (a : ℚ) * (c : ℚ)) :=
    hSigma.symm.trans hexpand
  field_simp at hrel
  linear_combination (1 / 96 : ℚ) * hrel

/-- Dedekind's reciprocity law: for positive coprime natural numbers $a, c > 0$,
$s(a, c) + s(c, a) = -\frac{1}{4} + \frac{a^2 + c^2 + 1}{12 a c}$. -/
theorem dedekindSum_reciprocity {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    dedekindSum (a : ℤ) (c : ℤ) + dedekindSum (c : ℤ) (a : ℤ) =
      -1 / 4 + ((a : ℚ) ^ 2 + (c : ℚ) ^ 2 + 1) / (12 * (a : ℚ) * (c : ℚ)) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hrec := dedekindSum_reciprocity_nat a c ha hc hcop
  field_simp
  linear_combination 4 * hrec

end GaussSum
