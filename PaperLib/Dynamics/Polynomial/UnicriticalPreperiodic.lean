/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.CubicModuli

import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Unicritical Preperiodic Polynomials and Milnor's Quadratic Conjecture

For integers $d \ge 2$, $k \ge 0$, and $n > 0$, this module constructs the monic primitive
$(k, n)$-preperiodic polynomial `PaperLib.Polynomial.unicriticalPrimPreperPoly d k n`
($h_{d,k,n}^{\mathrm{uni}}$) in $\mathbb{Z}[X]$ governing the parameters $b$ for which the critical
point $0$ is strictly $(k, n)$-preperiodic under the monic reduced unicritical polynomial
$f_b(z) = z^d + b$, proves its exact root locus over any characteristic-zero field, the
$(k, n) = (0, 1)$ base identity `unicriticalPrimPreperPoly d 0 1 = X`, and the $k = 1$ coalescence
identity `unicriticalPrimPreperPoly d 1 n = 1`, and states Milnor's quadratic preperiodic
irreducibility conjecture (`PaperLib.Polynomial.MilnorUnicriticalPreperiodicConjecture`) for
$d = 2$ ($z \mapsto z^2 + c$). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.unicriticalIterPoly`: the $m$-th critical-orbit iterate of $0$ under
  $z \mapsto z^d + X$ in $\mathbb{Z}[X]$.
* `PaperLib.Polynomial.unicriticalPreperPoly`: the raw $(k, n)$-preperiodic polynomial
  $F_{d, k, n}(X) = u_{d, k + n}(X) - u_{d, k}(X) \in \mathbb{Z}[X]$.
* `PaperLib.Polynomial.unicriticalPrimPreperPoly`: the canonical monic primitive
  $(k, n)$-preperiodic polynomial $h_{d, k, n}^{\mathrm{uni}} \in \mathbb{Z}[X]$.
* `PaperLib.Polynomial.MilnorUnicriticalPreperiodicConjecture`: Milnor's preperiodic
  irreducibility conjecture for the quadratic family $z \mapsto z^2 + c$ ($d = 2$).

## Main results

* `PaperLib.Polynomial.aeval_unicriticalIterPoly`,
  `PaperLib.Polynomial.aeval_unicriticalPreperPoly`,
  `PaperLib.Polynomial.monic_and_natDegree_unicriticalPreperPoly`: specialization at $b \in R$ and
  monicity with exact degree $d^{k + n - 1}$ for $d \ge 2$ and $n > 0$.
* `PaperLib.Polynomial.unicriticalPrimPreperPoly_spec`: UFD cofactor factorization and coprimality
  with all strictly lower preperiodic polynomials.
* `PaperLib.Polynomial.aeval_unicriticalPrimPreperPoly_eq_zero_iff`: exact strict
  $(k, n)$-preperiodic root locus over any field of characteristic zero.
* `PaperLib.Polynomial.unicriticalPrimPreperPoly_zero_one`: base identity
  `unicriticalPrimPreperPoly d 0 1 = X` for $d \ge 2$.
* `PaperLib.Polynomial.unicriticalPrimPreperPoly_one_left`: $k = 1$ coalescence identity
  `unicriticalPrimPreperPoly d 1 n = 1` for $d \ge 2$ and $n > 0$.

## References

* J. Milnor, *Frontiers in Complex Dynamics* (A. Bonifant, M. Lyubich, and S. Sutherland, eds.),
  Princeton Mathematical Series **51**, Princeton Univ. Press, 2014, pp. 15--24.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, New York, 2007, Ch. 4.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. IV, Sections 1--3, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.

## Tags

unicritical polynomial, preperiodic point, critical orbit, Milnor conjecture, Gauss lemma
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The `m`-th critical-orbit iterate of `0` under `z ↦ z^d + X` in `ℤ[X]`. -/
noncomputable def unicriticalIterPoly (d m : ℕ) : ℤ[X] := (fun p : ℤ[X] ↦ p ^ d + X)^[m] 0

/-- Definitional unfolding of `PaperLib.Polynomial.unicriticalIterPoly`. -/
theorem unicriticalIterPoly_def (d m : ℕ) :
    unicriticalIterPoly d m = (fun p : ℤ[X] ↦ p ^ d + X)^[m] 0 := by
  rfl

/-- The `0`-th critical-orbit iterate is `0`. -/
@[simp, grind =]
theorem unicriticalIterPoly_zero (d : ℕ) : unicriticalIterPoly d 0 = 0 := by
  rfl

/-- For `d ≠ 0`, the `1`-st critical-orbit iterate of `0` under `z ↦ z^d + X` is `X`. -/
@[simp, grind =]
theorem unicriticalIterPoly_one {d : ℕ} (hd : d ≠ 0) : unicriticalIterPoly d 1 = X := by
  simp [unicriticalIterPoly_def, zero_pow hd]

/-- Recurrence `unicriticalIterPoly d (m + 1) = (unicriticalIterPoly d m)^d + X`. -/
theorem unicriticalIterPoly_succ (d m : ℕ) :
    unicriticalIterPoly d (m + 1) = unicriticalIterPoly d m ^ d + X := by
  rw [unicriticalIterPoly_def, unicriticalIterPoly_def, Function.iterate_succ_apply']

/-- Evaluating `unicriticalIterPoly d m` at `b ∈ R` computes `(z ↦ z^d + b)^[m] 0`. -/
@[simp, grind =]
theorem aeval_unicriticalIterPoly {R : Type*} [CommRing R] (d m : ℕ) (b : R) :
    aeval b (unicriticalIterPoly d m) = (fun z : R ↦ z ^ d + b)^[m] 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [unicriticalIterPoly_succ, Function.iterate_succ_apply', map_add, map_pow, aeval_X, ih]

private lemma monic_and_natDegree_unicriticalIterPoly {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (unicriticalIterPoly d m).Monic ∧ (unicriticalIterPoly d m).natDegree = d ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [unicriticalIterPoly_one (by omega)]
    exact ⟨monic_X, natDegree_X⟩
  | succ m hm ih =>
    rcases ih with ⟨ih_m, ih_d⟩
    rw [unicriticalIterPoly_succ]
    have hpow_m : (unicriticalIterPoly d m ^ d).Monic := ih_m.pow d
    have hdeg_pow : (unicriticalIterPoly d m ^ d).natDegree = d ^ m := by
      rw [ih_m.natDegree_pow, ih_d, ← pow_succ', Nat.sub_add_cancel hm]
    have hdm : 1 < d ^ m := by
      calc 1 < 2 := by decide
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ d ^ 1 := Nat.pow_le_pow_left hd 1
        _ ≤ d ^ m := Nat.pow_le_pow_right (by omega) hm
    have hlt : (X : ℤ[X]).degree < (unicriticalIterPoly d m ^ d).degree := by
      rw [degree_X, degree_eq_natDegree hpow_m.ne_zero, hdeg_pow, ← WithBot.coe_one,
        Nat.cast_withBot]
      exact WithBot.coe_lt_coe.mpr hdm
    refine ⟨hpow_m.add_of_left hlt, natDegree_eq_of_degree_eq_some ?_⟩
    rw [degree_add_eq_left_of_degree_lt hlt, degree_eq_natDegree hpow_m.ne_zero, hdeg_pow,
      Nat.add_sub_cancel]

/-- The raw `(k, n)`-preperiodic polynomial `f_X^[k + n](0) - f_X^[k](0) ∈ ℤ[X]` for
`z ↦ z^d + X`. -/
noncomputable def unicriticalPreperPoly (d k n : ℕ) : ℤ[X] :=
  unicriticalIterPoly d (k + n) - unicriticalIterPoly d k

/-- Definitional unfolding of `PaperLib.Polynomial.unicriticalPreperPoly`. -/
theorem unicriticalPreperPoly_def (d k n : ℕ) :
    unicriticalPreperPoly d k n = unicriticalIterPoly d (k + n) - unicriticalIterPoly d k := by
  rfl

/-- Evaluating `unicriticalPreperPoly d k n` at `b ∈ R` computes `f_b^[k + n](0) - f_b^[k](0)`. -/
@[simp, grind =]
theorem aeval_unicriticalPreperPoly {R : Type*} [CommRing R] (d k n : ℕ) (b : R) :
    aeval b (unicriticalPreperPoly d k n) =
      (fun z : R ↦ z ^ d + b)^[k + n] 0 - (fun z : R ↦ z ^ d + b)^[k] 0 := by
  rw [unicriticalPreperPoly_def, map_sub, aeval_unicriticalIterPoly, aeval_unicriticalIterPoly]

/-- For `2 ≤ d` and `0 < n`, `unicriticalPreperPoly d k n` is monic of degree `d^(k + n - 1)`. -/
theorem monic_and_natDegree_unicriticalPreperPoly {d k n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    (unicriticalPreperPoly d k n).Monic ∧
      (unicriticalPreperPoly d k n).natDegree = d ^ (k + n - 1) := by
  rw [unicriticalPreperPoly_def]
  obtain ⟨hkn_m, hkn_d⟩ := monic_and_natDegree_unicriticalIterPoly hd (by omega : 1 ≤ k + n)
  have hlt : (unicriticalIterPoly d k).degree < (unicriticalIterPoly d (k + n)).degree := by
    rw [degree_eq_natDegree hkn_m.ne_zero, hkn_d, Nat.cast_withBot]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · obtain ⟨hk_m, hk_d⟩ := monic_and_natDegree_unicriticalIterPoly hd (Nat.pos_of_ne_zero hk0)
      rw [degree_eq_natDegree hk_m.ne_zero, hk_d, Nat.cast_withBot]
      exact WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (by omega) (by omega))
  refine ⟨hkn_m.sub_of_left hlt, natDegree_eq_of_degree_eq_some ?_⟩
  rw [degree_sub_eq_left_of_degree_lt hlt, degree_eq_natDegree hkn_m.ne_zero, hkn_d]

private def lowerUnicriticalPairs (k n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Iic k) ×ˢ n.divisors).filter fun p ↦ 1 ≤ p.2 ∧ p ≠ (k, n)

private lemma mem_lowerUnicriticalPairs_iff {k n l m : ℕ} (hn : 0 < n) :
    (l, m) ∈ lowerUnicriticalPairs k n ↔ l ≤ k ∧ 1 ≤ m ∧ m ∣ n ∧ (l, m) ≠ (k, n) := by
  simp only [lowerUnicriticalPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic,
    Nat.mem_divisors, ne_eq, hn.ne', not_false_eq_true, and_true]; tauto

private lemma exists_monic_associated_int_poly {f g : ℤ[X]} (hf : f.Monic) (hgf : g ∣ f) :
    ∃ g₀ : ℤ[X], g₀.Monic ∧ Associated g₀ g := by
  obtain ⟨q, hq⟩ := hgf
  have hlc : g.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hq, hf.leadingCoeff]
  have hu : IsUnit (C q.leadingCoeff : ℤ[X]) :=
    (isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, by rw [mul_comm, hlc]⟩).map C
  refine ⟨C q.leadingCoeff * g, ?_, Associated.symm ⟨hu.unit, by simp [mul_comm]⟩⟩
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_comm, hlc]

private lemma exists_irreducible_dvd_of_aeval_eq_zero {K : Type*} [Field K]
    {f : ℤ[X]} (hf : f ≠ 0) {b : K} (hb : aeval b f = 0) :
    ∃ p : ℤ[X], Irreducible p ∧ p ∣ f ∧ aeval b p = 0 := by
  obtain ⟨L, hL_prime, hL_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
  have hL_zero : aeval b L.prod = 0 := by
    obtain ⟨u, hu⟩ := hL_assoc
    have hmul_u : aeval b L.prod * aeval b (u : ℤ[X]) = 0 := by rw [← map_mul, hu, hb]
    exact (mul_eq_zero.mp hmul_u).resolve_right (u.isUnit.map (aeval b).toRingHom).ne_zero
  have hmem_prod : (L.map fun p : ℤ[X] ↦ aeval b p).prod = 0 := by
    rw [← hL_zero]
    clear hL_zero hL_prime hL_assoc
    induction L using Multiset.induction_on with
    | empty => simp
    | cons p s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, map_mul, ih]
  obtain ⟨p, hpL, hpb⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hmem_prod)
  exact ⟨p, (hL_prime p hpL).irreducible, (Multiset.dvd_prod hpL).trans hL_assoc.dvd, hpb⟩

/-- The canonical monic primitive `(k, n)`-preperiodic polynomial `h_{d,k,n}^{uni} ∈ ℤ[X]` for
`z ↦ z^d + X`, obtained for `2 ≤ d` and `0 < n` by dividing `unicriticalPreperPoly d k n` by all
irreducible factors in `ℤ[X]` of strictly lower `unicriticalPreperPoly d l m` (`l ≤ k`, `1 ≤ m`,
`m ∣ n`, `(l, m) ≠ (k, n)`) raised to their highest dividing power, normalized to be monic
(and returning `0` when `d < 2` or `n = 0`). -/
noncomputable def unicriticalPrimPreperPoly (d k n : ℕ) : ℤ[X] :=
  if d < 2 ∨ n = 0 then 0
  else
    let _ := UniqueFactorizationMonoid.toGCDMonoid ℤ[X]
    let P := ∏ lm ∈ ((Finset.Iic k) ×ˢ n.divisors).filter fun p ↦ 1 ≤ p.2 ∧ p ≠ (k, n),
      unicriticalPreperPoly d lm.1 lm.2
    let g := GCDMonoid.gcd (unicriticalPreperPoly d k n) (P ^ d ^ (k + n))
    let q := Classical.choose
      (GCDMonoid.gcd_dvd_left (unicriticalPreperPoly d k n) (P ^ d ^ (k + n)))
    C g.leadingCoeff * q

/-- Definitional unfolding of `PaperLib.Polynomial.unicriticalPrimPreperPoly`. -/
theorem unicriticalPrimPreperPoly_def (d k n : ℕ) :
    unicriticalPrimPreperPoly d k n =
      if d < 2 ∨ n = 0 then 0
      else
        let _ := UniqueFactorizationMonoid.toGCDMonoid ℤ[X]
        let P := ∏ lm ∈ ((Finset.Iic k) ×ˢ n.divisors).filter fun p ↦ 1 ≤ p.2 ∧ p ≠ (k, n),
          unicriticalPreperPoly d lm.1 lm.2
        let g := GCDMonoid.gcd (unicriticalPreperPoly d k n) (P ^ d ^ (k + n))
        let q := Classical.choose
          (GCDMonoid.gcd_dvd_left (unicriticalPreperPoly d k n) (P ^ d ^ (k + n)))
        C g.leadingCoeff * q := by
  rfl

/-- Universal specification of `unicriticalPrimPreperPoly d k n` for `2 ≤ d` and `0 < n`. -/
theorem unicriticalPrimPreperPoly_spec {d k n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    (unicriticalPrimPreperPoly d k n).Monic ∧
      ∃ r : ℤ[X], r.Monic ∧
        unicriticalPreperPoly d k n = unicriticalPrimPreperPoly d k n * r ∧
        (∀ p : ℤ[X], Irreducible p → p ∣ r →
          ∃ l m, l ≤ k ∧ 1 ≤ m ∧ m ∣ n ∧ (l, m) ≠ (k, n) ∧ p ∣ unicriticalPreperPoly d l m) ∧
        (∀ p : ℤ[X], Irreducible p →
          (∃ l m, l ≤ k ∧ 1 ≤ m ∧ m ∣ n ∧ (l, m) ≠ (k, n) ∧ p ∣ unicriticalPreperPoly d l m) →
          ¬ p ∣ unicriticalPrimPreperPoly d k n) := by
  -- Step 1: Normalize the UFD cofactor `q` and extract a monic associate `r` of `g0`.
  let _ := UniqueFactorizationMonoid.toGCDMonoid ℤ[X]
  set P := ∏ lm ∈ ((Finset.Iic k) ×ˢ n.divisors).filter fun p ↦ 1 ≤ p.2 ∧ p ≠ (k, n),
    unicriticalPreperPoly d lm.1 lm.2
  set g0 := GCDMonoid.gcd (unicriticalPreperPoly d k n) (P ^ d ^ (k + n))
  have hfq : unicriticalPreperPoly d k n = g0 * Classical.choose
      (GCDMonoid.gcd_dvd_left (unicriticalPreperPoly d k n) (P ^ d ^ (k + n))) :=
    Classical.choose_spec (GCDMonoid.gcd_dvd_left (unicriticalPreperPoly d k n) (P ^ d ^ (k + n)))
  set q := Classical.choose
    (GCDMonoid.gcd_dvd_left (unicriticalPreperPoly d k n) (P ^ d ^ (k + n)))
  have hh_eq : unicriticalPrimPreperPoly d k n = C g0.leadingCoeff * q := by
    rw [unicriticalPrimPreperPoly_def]
    split_ifs with hbad
    · omega
    · rfl
  obtain ⟨hf_monic, hf_deg⟩ := monic_and_natDegree_unicriticalPreperPoly (k := k) hd hn
  have hlc : g0.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hfq, hf_monic.leadingCoeff]
  have hh_monic : (unicriticalPrimPreperPoly d k n).Monic := by
    rw [hh_eq, Monic, leadingCoeff_mul, leadingCoeff_C, hlc]
  obtain ⟨r, hr_monic, hr_assoc⟩ := exists_monic_associated_int_poly hf_monic ⟨q, hfq⟩
  have hu_q : IsUnit (C g0.leadingCoeff : ℤ[X]) :=
    (isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hlc⟩).map C
  have hh_assoc : Associated (unicriticalPrimPreperPoly d k n) q :=
    Associated.symm ⟨hu_q.unit, by rw [hh_eq, mul_comm]; rfl⟩
  have hmul : unicriticalPreperPoly d k n = unicriticalPrimPreperPoly d k n * r := by
    obtain ⟨u, hu⟩ := hr_assoc
    obtain ⟨v, hv⟩ := hh_assoc
    have huv : (unicriticalPrimPreperPoly d k n * r) * ((u : ℤ[X]) * v) =
        unicriticalPreperPoly d k n := by
      calc (unicriticalPrimPreperPoly d k n * r) * ((u : ℤ[X]) * v)
          = (r * u) * (unicriticalPrimPreperPoly d k n * v) := by ring
        _ = unicriticalPreperPoly d k n := by rw [hu, hv, hfq]
    exact (eq_of_monic_of_associated (hh_monic.mul hr_monic) hf_monic ⟨u * v, huv⟩).symm
  refine ⟨hh_monic, r, hr_monic, hmul, fun p hp_irr hpr ↦ ?_, fun p hp_irr hpl hph ↦ ?_⟩
  -- Step 2: Every irreducible factor of `r` divides `P`, hence some strictly lower pair `(l, m)`.
  · have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    obtain ⟨lm, hlm_mem, hplm⟩ := hp_prime.exists_mem_finset_dvd (hp_prime.dvd_of_dvd_pow
      ((hpr.trans hr_assoc.dvd).trans (GCDMonoid.gcd_dvd_right _ _)))
    obtain ⟨hl, hm_pos, hm_dvd, hne⟩ := (mem_lowerUnicriticalPairs_iff hn).mp hlm_mem
    exact ⟨lm.1, lm.2, hl, hm_pos, hm_dvd, hne, hplm⟩
  -- Step 3: Any irreducible divisor `p` of a lower monic polynomial has `0 < p.natDegree`, so its
  -- multiplicity in `unicriticalPreperPoly d k n` is at most `d ^ (k + n)`.
  · rcases hpl with ⟨l, m, hl, hm_pos, hm_dvd, hne, hplm⟩
    have hpP : p ∣ P := hplm.trans (Finset.dvd_prod_of_mem _
      ((mem_lowerUnicriticalPairs_iff hn).mpr ⟨hl, hm_pos, hm_dvd, hne⟩))
    obtain ⟨hflm_monic, _⟩ := monic_and_natDegree_unicriticalPreperPoly (k := l) hd hm_pos
    have hp_deg_pos : 0 < p.natDegree := by
      rcases Nat.eq_zero_or_pos p.natDegree with hd0 | hd_pos
      · have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd0
        obtain ⟨w, hw⟩ := hplm
        have h1 : p.coeff 0 * w.leadingCoeff = 1 := by
          rw [← hd0, ← leadingCoeff, ← leadingCoeff_mul, ← hw, hflm_monic.leadingCoeff]
        exact absurd (hp_eq ▸ (isUnit_iff_exists_inv.mpr ⟨w.leadingCoeff, h1⟩).map C)
          hp_irr.not_isUnit
      · exact hd_pos
    -- Step 4: By `max_power_factor`, `p` cannot divide the remaining cofactor `q`.
    obtain ⟨α, s, hns, hfs⟩ := WfDvdMonoid.max_power_factor hf_monic.ne_zero hp_irr
    have hα_le : α ≤ d ^ (k + n) := by
      have hdeg_le := natDegree_le_of_dvd ⟨s, hfs⟩ hf_monic.ne_zero
      rw [natDegree_pow, hf_deg] at hdeg_le
      have hpow_le : d ^ (k + n - 1) ≤ d ^ (k + n) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hp_succ : p ^ (α + 1) ∣ unicriticalPreperPoly d k n := by
      rw [pow_succ, hfq]
      exact mul_dvd_mul (GCDMonoid.dvd_gcd ⟨s, hfs⟩ ((pow_dvd_pow p hα_le).trans
        (pow_dvd_pow_of_dvd hpP _))) (hph.trans hh_assoc.dvd)
    rw [hfs, pow_succ] at hp_succ
    exact hns ((mul_dvd_mul_iff_left (pow_ne_zero α hp_irr.ne_zero)).mp hp_succ)

/-- Over any field `K` of characteristic zero, for `2 ≤ d` and `0 < n`, `b ∈ K` is a root of
`unicriticalPrimPreperPoly d k n` if and only if `0` is strictly `(k, n)`-preperiodic under
`z ↦ z^d + b`. -/
theorem aeval_unicriticalPrimPreperPoly_eq_zero_iff
    {K : Type*} [Field K] [CharZero K] {d k n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (b : K) :
    aeval b (unicriticalPrimPreperPoly d k n) = 0 ↔
      Function.IsStrictlyPreperiodicPt (fun z : K ↦ z ^ d + b) k n 0 := by
  obtain ⟨hh_monic, r, hr_monic, hmul, hr_lower, hh_coprime⟩ :=
    unicriticalPrimPreperPoly_spec (k := k) hd hn
  let ιQ : ℤ →+* ℚ := Int.castRingHom ℚ
  let ιK : ℚ →+* K := Rat.castHom K
  have hcomp : ιK.comp ιQ = algebraMap ℤ K :=
    RingHom.ext fun z ↦ by simp [ιQ, ιK]
  have haeval_eq (q : ℤ[X]) : aeval b q = ((q.map ιQ).map ιK).eval b := by
    rw [_root_.Polynomial.map_map, hcomp, aeval_def, eval_map]
  constructor
  -- Step 1: A root of `unicriticalPrimPreperPoly` is a root of `unicriticalPreperPoly`, and
  -- Gauss's lemma + Bézout in `ℚ[X]` exclude any common root with a lower pair.
  · intro hb
    have hf_zero : aeval b (unicriticalPreperPoly d k n) = 0 := by
      rw [hmul, map_mul, hb, zero_mul]
    rw [aeval_unicriticalPreperPoly, sub_eq_zero] at hf_zero
    rw [Function.isStrictlyPreperiodicPt_iff_dvd]
    refine ⟨hn, hf_zero, fun l m hl hm_pos hm_dvd hne hflm ↦ ?_⟩
    have hflm_zero : aeval b (unicriticalPreperPoly d l m) = 0 := by
      rw [aeval_unicriticalPreperPoly, sub_eq_zero]
      exact hflm
    obtain ⟨hflm_m, _⟩ := monic_and_natDegree_unicriticalPreperPoly (k := l) hd hm_pos
    obtain ⟨p, hp_irr, hplm, hpb⟩ :=
      exists_irreducible_dvd_of_aeval_eq_zero hflm_m.ne_zero hflm_zero
    obtain ⟨p₀, hp₀_monic, hp₀_assoc⟩ := exists_monic_associated_int_poly hflm_m hplm
    have hp₀_irr : Irreducible p₀ := hp₀_assoc.symm.irreducible hp_irr
    have hndvd : ¬ p₀ ∣ unicriticalPrimPreperPoly d k n :=
      hh_coprime p₀ hp₀_irr ⟨l, m, hl, hm_pos, hm_dvd, hne, hp₀_assoc.dvd.trans hplm⟩
    have hp₀Q_irr : Irreducible (p₀.map ιQ) :=
      (hp₀_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hp₀_irr
    have hndvdQ : ¬ p₀.map ιQ ∣ (unicriticalPrimPreperPoly d k n).map ιQ := fun hdvdQ ↦
      hndvd (hp₀_monic.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hdvdQ)
    obtain ⟨A, B, hAB⟩ := hp₀Q_irr.coprime_iff_not_dvd.mpr hndvdQ
    have hp₀b : ((p₀.map ιQ).map ιK).eval b = 0 := by
      rw [← haeval_eq]
      obtain ⟨u, hu⟩ := hp₀_assoc.symm
      rw [← hu, map_mul, hpb, zero_mul]
    have hhb : (((unicriticalPrimPreperPoly d k n).map ιQ).map ιK).eval b = 0 := by
      rwa [← haeval_eq]
    have h1 := congrArg (fun q : ℚ[X] ↦ (q.map ιK).eval b) hAB
    simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_mul, _root_.Polynomial.map_one,
      eval_add, eval_mul, hp₀b, hhb, mul_zero, add_zero, eval_one] at h1
    exact zero_ne_one h1
  -- Step 2: Conversely, strict `(k, n)`-preperiodicity forces `aeval b r ≠ 0`, hence
  -- `aeval b (unicriticalPrimPreperPoly d k n) = 0`.
  · rw [Function.isStrictlyPreperiodicPt_iff]
    rintro ⟨_, heq, hmin⟩
    have hf_zero : aeval b (unicriticalPreperPoly d k n) = 0 := by
      rw [aeval_unicriticalPreperPoly, heq, sub_self]
    rw [hmul, map_mul, mul_eq_zero] at hf_zero
    refine hf_zero.resolve_right fun hr_zero ↦ ?_
    obtain ⟨p, hp_irr, hpr, hpb⟩ :=
      exists_irreducible_dvd_of_aeval_eq_zero hr_monic.ne_zero hr_zero
    obtain ⟨l, m, hl, hm_pos, hm_dvd, hne, hplm⟩ := hr_lower p hp_irr hpr
    have hflm_zero : aeval b (unicriticalPreperPoly d l m) = 0 := by
      obtain ⟨w, hw⟩ := hplm
      rw [hw, map_mul, hpb, zero_mul]
    rw [aeval_unicriticalPreperPoly, sub_eq_zero] at hflm_zero
    exact hmin l m hl hm_pos (Nat.le_of_dvd hn hm_dvd) hne hflm_zero

/-- Base case at `(k, n) = (0, 1)`: for every `2 ≤ d`, `unicriticalPrimPreperPoly d 0 1 = X`. -/
theorem unicriticalPrimPreperPoly_zero_one {d : ℕ} (hd : 2 ≤ d) :
    unicriticalPrimPreperPoly d 0 1 = X := by
  obtain ⟨_, r, hr_monic, hmul, hr_lower, _⟩ :=
    unicriticalPrimPreperPoly_spec (d := d) (k := 0) (n := 1) hd one_pos
  have h01 : unicriticalPreperPoly d 0 1 = X := by
    rw [unicriticalPreperPoly_def, zero_add, unicriticalIterPoly_one (by omega),
      unicriticalIterPoly_zero, sub_zero]
  have hr_unit : IsUnit r := by
    by_contra hnu
    obtain ⟨p, hp_irr, hpr⟩ := WfDvdMonoid.exists_irreducible_factor hnu hr_monic.ne_zero
    obtain ⟨l, m, hl, hm_pos, hm_dvd, hne, _⟩ := hr_lower p hp_irr hpr
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hm_dvd
    exact hne (Prod.ext hl0 hm1)
  have hr_one : r = 1 := hr_monic.natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit hr_unit)
  rw [hr_one, mul_one] at hmul
  rw [← hmul, h01]

/-- Coalescence at `k = 1`: for every `2 ≤ d` and `0 < n`, `unicriticalPrimPreperPoly d 1 n = 1`
because `f_b^[1 + n](0) = f_b(0) ↔ (f_b^[n](0))^d = 0 ↔ f_b^[n](0) = 0`. -/
theorem unicriticalPrimPreperPoly_one_left {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    unicriticalPrimPreperPoly d 1 n = 1 := by
  obtain ⟨hh_monic, r, _, hmul, _, hh_coprime⟩ :=
    unicriticalPrimPreperPoly_spec (d := d) (k := 1) (n := n) hd hn
  have h1n : unicriticalPreperPoly d 1 n = unicriticalPreperPoly d 0 n ^ d := by
    rw [unicriticalPreperPoly_def, unicriticalPreperPoly_def, add_comm 1 n,
      unicriticalIterPoly_succ, unicriticalIterPoly_one (by omega), zero_add,
      unicriticalIterPoly_zero, sub_zero, add_sub_cancel_right]
  by_contra hne1
  have hnu : ¬ IsUnit (unicriticalPrimPreperPoly d 1 n) := fun hu ↦
    hne1 (hh_monic.natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit hu))
  obtain ⟨p, hp_irr, hph⟩ := WfDvdMonoid.exists_irreducible_factor hnu hh_monic.ne_zero
  have hp_dvd_pow : p ∣ unicriticalPreperPoly d 0 n ^ d :=
    h1n ▸ hph.trans ⟨r, hmul⟩
  have hp_dvd_0n : p ∣ unicriticalPreperPoly d 0 n :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr).dvd_of_dvd_pow hp_dvd_pow
  exact hh_coprime p hp_irr
    ⟨0, n, by omega, hn, dvd_rfl, fun heq ↦ by simpa using congrArg Prod.fst heq, hp_dvd_0n⟩ hph

/-- **Milnor's quadratic preperiodic irreducibility conjecture** (Milnor, *Frontiers in Complex
Dynamics*, Princeton Univ. Press, 2014, pp. 15–24): for every `k ≥ 0` and `n > 0`, the primitive
`(k, n)`-preperiodic polynomial `unicriticalPrimPreperPoly 2 k n` for `z ↦ z^2 + c` is either
constant (which occurs at `k = 1`) or irreducible over `ℚ`. -/
def MilnorUnicriticalPreperiodicConjecture : Prop :=
  ∀ k n : ℕ, 0 < n →
    ((unicriticalPrimPreperPoly 2 k n).map (Int.castRingHom ℚ)).natDegree = 0 ∨
      Irreducible ((unicriticalPrimPreperPoly 2 k n).map (Int.castRingHom ℚ))

/-- Equivalence characterization of `PaperLib.Polynomial.MilnorUnicriticalPreperiodicConjecture`. -/
theorem milnorUnicriticalPreperiodicConjecture_iff :
    MilnorUnicriticalPreperiodicConjecture ↔
      ∀ k n : ℕ, 0 < n →
        ((unicriticalPrimPreperPoly 2 k n).map (Int.castRingHom ℚ)).natDegree = 0 ∨
          Irreducible ((unicriticalPrimPreperPoly 2 k n).map (Int.castRingHom ℚ)) :=
  Iff.rfl

-- Base-case witness: at `(k, n) = (0, 1)`, `unicriticalPrimPreperPoly 2 0 1` is irreducible
-- over `ℚ`.
example : Irreducible ((unicriticalPrimPreperPoly 2 0 1).map (Int.castRingHom ℚ)) := by
  rw [unicriticalPrimPreperPoly_zero_one (by decide), _root_.Polynomial.map_X]
  exact irreducible_X

-- Higher-degree sharpness: for `d = 4` and `(k, n) = (0, 2)`, `unicriticalPrimPreperPoly 4 0 2`
-- equals `X^3 + 1 = (X + 1)(X^2 - X + 1)`, so it is reducible over `ℚ`.
example : ¬ Irreducible ((unicriticalPrimPreperPoly 4 0 2).map (Int.castRingHom ℚ)) := by
  obtain ⟨_, r, hr_monic, hmul, hr_lower, hh_coprime⟩ :=
    unicriticalPrimPreperPoly_spec (d := 4) (k := 0) (n := 2) (by decide) (by decide)
  have hf : unicriticalPreperPoly 4 0 2 = X * (X ^ 3 + 1) := by
    rw [unicriticalPreperPoly_def, zero_add, unicriticalIterPoly_succ,
      unicriticalIterPoly_one (by decide), unicriticalIterPoly_zero, sub_zero]
    ring
  have hX_ndvd : ¬ (X : ℤ[X]) ∣ unicriticalPrimPreperPoly 4 0 2 := by
    refine hh_coprime X irreducible_X ⟨0, 1, le_rfl, le_rfl, one_dvd 2, by decide, ?_⟩
    rw [unicriticalPreperPoly_def, zero_add, unicriticalIterPoly_one (by decide),
      unicriticalIterPoly_zero, sub_zero]
  have hr_dvd_Xpow : ∀ p : ℤ[X], Irreducible p → p ∣ r → p ∣ X := by
    intro p hp_irr hpr
    obtain ⟨l, m, hl, hm_pos, hm_dvd, hne, hplm⟩ := hr_lower p hp_irr hpr
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    have hm_le : m ≤ 2 := Nat.le_of_dvd (by decide) hm_dvd
    have hm1 : m = 1 := by
      rcases Nat.eq_or_lt_of_le hm_le with rfl | hlt
      · exact absurd rfl hne
      · omega
    subst hm1
    rwa [unicriticalPreperPoly_def, zero_add, unicriticalIterPoly_one (by decide),
      unicriticalIterPoly_zero, sub_zero] at hplm
  have hX_prime : Prime (X : ℤ[X]) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_X
  have hX_dvd_r : (X : ℤ[X]) ∣ r := by
    have hX_dvd : (X : ℤ[X]) ∣ unicriticalPrimPreperPoly 4 0 2 * r := by
      rw [← hmul, hf]
      exact dvd_mul_right _ _
    exact (hX_prime.dvd_or_dvd hX_dvd).resolve_left hX_ndvd
  have hr_eq_X : r = X := by
    obtain ⟨s, hs⟩ := hX_dvd_r
    have hs_unit : IsUnit s := by
      by_contra hnu
      obtain ⟨p, hp_irr, hps⟩ := WfDvdMonoid.exists_irreducible_factor hnu (by
        rintro rfl; rw [mul_zero] at hs; exact hr_monic.ne_zero hs)
      have hp_dvd_X : p ∣ X := hr_dvd_Xpow p hp_irr (hps.trans ⟨X, by rw [hs, mul_comm]⟩)
      have hp_assoc : Associated p X := hp_irr.associated_of_dvd irreducible_X hp_dvd_X
      have hX_dvd_s : X ∣ s := hp_assoc.symm.dvd.trans hps
      obtain ⟨t, ht⟩ := hX_dvd_s
      have hX_dvd_cub : (X : ℤ[X]) ∣ X ^ 3 + 1 := by
        refine ⟨unicriticalPrimPreperPoly 4 0 2 * t, mul_left_cancel₀ X_ne_zero ?_⟩
        calc X * (X ^ 3 + 1) = unicriticalPreperPoly 4 0 2 := hf.symm
          _ = unicriticalPrimPreperPoly 4 0 2 * (X * (X * t)) := by rw [hmul, hs, ht]
          _ = X * (X * (unicriticalPrimPreperPoly 4 0 2 * t)) := by ring
      have h0 := congrArg (eval 0) hX_dvd_cub.choose_spec
      simp at h0
    have hs_monic : s.Monic := by
      have hxs : (X * s).Monic := hs ▸ hr_monic
      rwa [Monic, leadingCoeff_mul, leadingCoeff_X, one_mul] at hxs
    have hs_one : s = 1 := hs_monic.natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit hs_unit)
    rw [hs, hs_one, mul_one]
  have hh_eq : unicriticalPrimPreperPoly 4 0 2 = X ^ 3 + 1 := by
    have hmul' : X * (X ^ 3 + 1) = X * unicriticalPrimPreperPoly 4 0 2 := by
      calc X * (X ^ 3 + 1) = unicriticalPreperPoly 4 0 2 := hf.symm
        _ = unicriticalPrimPreperPoly 4 0 2 * X := by rw [hmul, hr_eq_X]
        _ = X * unicriticalPrimPreperPoly 4 0 2 := mul_comm _ _
    exact (mul_left_cancel₀ X_ne_zero hmul').symm
  rw [hh_eq, _root_.Polynomial.map_add, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
    _root_.Polynomial.map_one]
  have hfac : (X ^ 3 + 1 : ℚ[X]) = (X + 1) * (X ^ 2 - X + 1) := by ring
  rw [hfac]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hdeg := natDegree_eq_zero_of_isUnit hu
    have hdeg1 : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
    omega
  · have hdeg := natDegree_eq_zero_of_isUnit hu
    have hdeg2 : (X ^ 2 - X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega

end PaperLib.Polynomial
