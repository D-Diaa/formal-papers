/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution

import Mathlib.Tactic.Positivity

/-!
# Two-Parameter Raney and Fuss–Catalan Numbers

This module develops the two-parameter Raney–Fuss–Catalan numbers
$$A_m(q, r) := \frac{r}{m q + r} \binom{m q + r}{m} \in \mathbb{N} \qquad (m, q, r \in \mathbb{N})$$
and their ordinary generating series
$G_{q, r}(X) := \sum_{m=0}^\infty A_m(q, r) X^m \in \mathbb{N}\llbracket X \rrbracket$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Applying division-free Lagrange–Bürmann inversion to $\phi_q(X) = (1 + X)^q$ and
$g_r(X) = (1 + X)^r$ over $\mathbb{Z}\llbracket X \rrbracket$, we establish exact divisibility
$(m q + r) \mid r \binom{m q + r}{m}$ for $r > 0$, identify $G_{q, r}(X) = G_q(X)^r$ as the
$r$-th power of the Raney $q$-Fuss–Catalan generating series, and deduce Raney's two-fold and
multi-fold convolution identities.

## Main definitions

- `PaperLib.Nat.raneyFussCatalan`: two-parameter Raney–Fuss–Catalan numbers $A_m(q, r)$.
- `PaperLib.PowerSeries.raneyFussCatalanSeries`: ordinary generating series $G_{q, r}(X)$.

## Main results

- `PaperLib.Nat.raneyFussCatalan_def`, `PaperLib.Nat.raneyFussCatalan_zero_right`,
  `PaperLib.Nat.raneyFussCatalan_zero_left_succ`, `PaperLib.Nat.raneyFussCatalan_zero_left`,
  `PaperLib.Nat.raneyFussCatalan_one_right`, `PaperLib.Nat.raneyFussCatalan_succ_one_right`,
  `PaperLib.Nat.raneyFussCatalan_two_one`, `PaperLib.Nat.raneyFussCatalan_one_left_succ`,
  `PaperLib.Nat.raneyFussCatalan_one_left_one`: unfolding formula, boundary values, and
  specializations to Raney, Fuss–Catalan, Catalan, and binomial coefficients.
- `PaperLib.Nat.dvd_mul_choose_raneyFussCatalan`,
  `PaperLib.Nat.mul_raneyFussCatalan_eq_mul_choose`, `PaperLib.Nat.raneyFussCatalan_pos_iff`,
  `PaperLib.Nat.raneyFussCatalan_pos`: exact divisibility, product identity, and positivity
  characterization.
- `PaperLib.Nat.sum_raneyFussCatalan_mul`, `PaperLib.Nat.sum_range_raneyFussCatalan_mul`,
  `PaperLib.Nat.raneyFussCatalan_succ_one`, `PaperLib.Nat.sum_raneyFussCatalan_prod`,
  `PaperLib.Nat.raneyFussCatalan_succ_one_eq_sum_prod`: Raney convolution identities, shift
  recurrence, and $q$-fold tree convolution.
- `PaperLib.Nat.raneyFussCatalan_two_three_one`, `PaperLib.Nat.raneyFussCatalan_three_three_one`,
  `PaperLib.Nat.raneyFussCatalan_two_four_one`, `PaperLib.Nat.raneyFussCatalan_three_four_one`:
  concrete small evaluations.
- `PaperLib.PowerSeries.raneyFussCatalanSeries_def`,
  `PaperLib.PowerSeries.coeff_raneyFussCatalanSeries`,
  `PaperLib.PowerSeries.constantCoeff_raneyFussCatalanSeries`,
  `PaperLib.PowerSeries.raneyFussCatalanSeries_zero_right`,
  `PaperLib.PowerSeries.raneyFussCatalanSeries_one_right`,
  `PaperLib.PowerSeries.raneyFussCatalanSeries_eq_raneyCatalanSeries_pow`,
  `PaperLib.PowerSeries.raneyFussCatalanSeries_mul`: generating series coefficients, power law,
  and multiplicative identity.

## References

- G. N. Raney, *Functional composition patterns and power series reversion*, Trans. Amer. Math.
  Soc. **94** (1960), 441–451, `doi:10.1090/s0002-9947-1960-0114765-9`.
- R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley,
  1994, §7.5, ISBN 9780201558029.
- C. Krattenthaler, *Permutations with restricted patterns and Dyck paths*, Adv. in Appl. Math.
  **27** (2001), no. 2–3, 510–530, `doi:10.1006/aama.2001.0747`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
- R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015,
  `doi:10.1017/cbo9781139871495`.
-/

public section

open scoped PowerSeries

private theorem coeff_one_add_X_pow_int (N k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : ℤ⟦X⟧) ^ N) = (N.choose k : ℤ) := by
  have hpoly : (((1 + Polynomial.X : Polynomial ℤ) ^ N : Polynomial ℤ) : ℤ⟦X⟧) =
      (1 + PowerSeries.X : ℤ⟦X⟧) ^ N := by simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial ℤ), Polynomial.coeff_X_add_one_pow]

private theorem mul_coeff_raneyCatalanSeries_pow (m q r : ℕ) (hr : 0 < r) :
    (m * q + r) * PowerSeries.coeff m (PowerSeries.raneyCatalanSeries q ^ r) =
      r * (m * q + r).choose m := by
  cases m with
  | zero =>
    rw [zero_mul, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      PowerSeries.constantCoeff_raneyCatalanSeries, one_pow, mul_one, Nat.choose_zero_right,
      mul_one]
  | succ k =>
    obtain ⟨r₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    -- Step 1: Identify `1 + T` with `raneyCatalanSeries q` via Lagrange reversion.
    let φ : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ q
    have hφ : IsUnit (PowerSeries.constantCoeff φ) := by simp [φ]
    let T : ℤ⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
    have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
    have hφT : φ.subst T = (1 + T) ^ q := by
      rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs]
    have h1T : 1 + T = (PowerSeries.raneyCatalanSeries q).map (Nat.castRingHom ℤ) := by
      refine (PowerSeries.eq_map_raneyCatalanSeries_iff q).mpr ?_
      rw [← hφT, ← PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ]
    -- Step 2: Apply division-free Lagrange–Bürmann inversion to `g(X) = (1 + X)^(r₀ + 1)`.
    let g : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ (r₀ + 1)
    have hgT : g.subst T =
        ((PowerSeries.raneyCatalanSeries q ^ (r₀ + 1)).map (Nat.castRingHom ℤ)) := by
      rw [← PowerSeries.coe_substAlgHom hTs, map_pow, map_add, map_one,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hTs, h1T, ← map_pow]
    have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ g hφ k
    have hdg : PowerSeries.derivative g =
        (r₀ + 1) • (1 + PowerSeries.X : ℤ⟦X⟧) ^ r₀ := by
      rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
        PowerSeries.derivative_X, zero_add, mul_one, Nat.add_sub_cancel, ← nsmul_eq_mul]
    have hprod : PowerSeries.derivative g * φ ^ (k + 1) =
        (r₀ + 1) • (1 + PowerSeries.X : ℤ⟦X⟧) ^ (r₀ + q * (k + 1)) := by
      rw [hdg, smul_mul_assoc, ← pow_mul, ← pow_add]
    let c : ℕ := PowerSeries.coeff (k + 1) (PowerSeries.raneyCatalanSeries q ^ (r₀ + 1))
    change (k + 1) • PowerSeries.coeff (k + 1) (g.subst T) =
      PowerSeries.coeff k (PowerSeries.derivative g * φ ^ (k + 1)) at hlag
    rw [hgT, PowerSeries.coeff_map, Nat.coe_castRingHom, hprod, map_nsmul,
      coeff_one_add_X_pow_int, nsmul_eq_mul, nsmul_eq_mul] at hlag
    -- Step 3: Absorb the binomial coefficient and cancel `k + 1` in `ℤ`.
    have habs : ((k + 1) * q + (r₀ + 1)) * (r₀ + q * (k + 1)).choose k =
        (k + 1) * ((k + 1) * q + (r₀ + 1)).choose (k + 1) := by
      have hidx : r₀ + q * (k + 1) + 1 = (k + 1) * q + (r₀ + 1) := by ring
      simpa [hidx] using
        (Nat.add_one_mul_choose_eq (r₀ + q * (k + 1)) k).trans (mul_comm _ _)
    have habsZ := congrArg (Nat.cast (R := ℤ)) habs
    rw [Nat.cast_mul, Nat.cast_mul] at habsZ
    have hmul : ((k + 1 : ℕ) : ℤ) * (((k + 1) * q + (r₀ + 1) : ℕ) : ℤ) * (c : ℤ) =
        ((k + 1 : ℕ) : ℤ) * (((r₀ + 1 : ℕ) : ℤ) *
          ((((k + 1) * q + (r₀ + 1)).choose (k + 1) : ℕ) : ℤ)) := by
      calc
        ((k + 1 : ℕ) : ℤ) * (((k + 1) * q + (r₀ + 1) : ℕ) : ℤ) * (c : ℤ)
          = (((k + 1) * q + (r₀ + 1) : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (c : ℤ)) := by ring
        _ = (((k + 1) * q + (r₀ + 1) : ℕ) : ℤ) *
              (((r₀ + 1 : ℕ) : ℤ) * (((r₀ + q * (k + 1)).choose k : ℕ) : ℤ)) := by
            rw [hlag]
        _ = ((r₀ + 1 : ℕ) : ℤ) *
              ((((k + 1) * q + (r₀ + 1) : ℕ) : ℤ) *
                (((r₀ + q * (k + 1)).choose k : ℕ) : ℤ)) := by
            ring
        _ = ((k + 1 : ℕ) : ℤ) * (((r₀ + 1 : ℕ) : ℤ) *
              ((((k + 1) * q + (r₀ + 1)).choose (k + 1) : ℕ) : ℤ)) := by
            rw [habsZ]; ring
    have hZ : (((k + 1) * q + (r₀ + 1) : ℕ) : ℤ) * (c : ℤ) =
        ((r₀ + 1 : ℕ) : ℤ) * ((((k + 1) * q + (r₀ + 1)).choose (k + 1) : ℕ) : ℤ) := by
      rw [mul_assoc] at hmul
      exact mul_left_cancel₀ (by positivity) hmul
    exact Nat.cast_injective (R := ℤ) (by simpa only [Nat.cast_mul] using hZ)

section

open Nat (choose choose_pos choose_eq_zero_of_lt add_one_mul_choose_eq
  choose_mul_succ_eq choose_symm_of_eq_add exists_eq_succ_of_ne_zero mul_div_cancel'
  mul_div_right succ_pos succ_ne_zero eq_of_mul_eq_mul_left raneyCatalan raneyCatalan_def
  mul_raneyCatalan_eq_choose raneyCatalan_two)

namespace PaperLib

namespace Nat

/-- The two-parameter Raney–Fuss–Catalan number
$A_m(q, r) := \frac{r}{m q + r} \binom{m q + r}{m} \in \mathbb{N}$ for $m, q, r \in \mathbb{N}$. -/
@[expose]
def raneyFussCatalan (m q r : ℕ) : ℕ := r * (m * q + r).choose m / (m * q + r)

/-- Explicit unfolding formula for `PaperLib.Nat.raneyFussCatalan`. -/
theorem raneyFussCatalan_def (m q r : ℕ) :
    raneyFussCatalan m q r = r * (m * q + r).choose m / (m * q + r) := rfl

/-- At $r = 0$, every two-parameter Raney–Fuss–Catalan number $A_m(q, 0)$ equals $0$. -/
@[simp, grind =]
theorem raneyFussCatalan_zero_right (m q : ℕ) : raneyFussCatalan m q 0 = 0 := by
  simp [raneyFussCatalan]

/-- At $m = 0$ and positive shift $r + 1$, every two-parameter Raney–Fuss–Catalan number
$A_0(q, r + 1)$ equals $1$. -/
@[simp, grind =]
theorem raneyFussCatalan_zero_left_succ (q r : ℕ) : raneyFussCatalan 0 q (r + 1) = 1 := by
  simp [raneyFussCatalan]

/-- At $m = 0$, `PaperLib.Nat.raneyFussCatalan 0 q r` is `0` when `r = 0` and `1` otherwise. -/
theorem raneyFussCatalan_zero_left (q r : ℕ) :
    raneyFussCatalan 0 q r = if r = 0 then 0 else 1 := by
  cases r <;> simp

/-- At $r = 1$, `PaperLib.Nat.raneyFussCatalan m q 1` reduces to the one-parameter Raney number
`Nat.raneyCatalan q m`. -/
@[simp, grind =]
theorem raneyFussCatalan_one_right (m q : ℕ) : raneyFussCatalan m q 1 = raneyCatalan q m := by
  rw [raneyFussCatalan_def, raneyCatalan_def, one_mul, mul_comm m q]

/-- At $q = k + 1$ and $r = 1$, `PaperLib.Nat.raneyFussCatalan m (k + 1) 1` equals
`PaperLib.Nat.fussCatalan k m`. -/
theorem raneyFussCatalan_succ_one_right (m k : ℕ) :
    raneyFussCatalan m (k + 1) 1 = fussCatalan k m := by
  rw [raneyFussCatalan_one_right]
  have hpos : 0 < (k * m + 1) * ((k + 1) * m + 1) := by positivity
  apply eq_of_mul_eq_mul_left hpos
  have hbinom := choose_mul_succ_eq ((k + 1) * m) m
  have hsub : (k + 1) * m + 1 - m = k * m + 1 := by
    rw [_root_.Nat.succ_mul]
    omega
  rw [hsub] at hbinom
  calc
    (k * m + 1) * ((k + 1) * m + 1) * raneyCatalan (k + 1) m
      = (k * m + 1) * (((k + 1) * m + 1) * raneyCatalan (k + 1) m) := by ring
    _ = ((k + 1) * m + 1).choose m * (k * m + 1) := by
      rw [mul_raneyCatalan_eq_choose, mul_comm]
    _ = ((k + 1) * m + 1) * ((k + 1) * m).choose m := hbinom.symm.trans (mul_comm _ _)
    _ = ((k + 1) * m + 1) * ((k * m + 1) * fussCatalan k m) := by
      rw [mul_fussCatalan_eq_choose]
    _ = (k * m + 1) * ((k + 1) * m + 1) * fussCatalan k m := by ring

/-- At $q = 2$ and $r = 1$, `PaperLib.Nat.raneyFussCatalan m 2 1` equals the $m$-th Catalan number
`catalan m`. -/
theorem raneyFussCatalan_two_one (m : ℕ) : raneyFussCatalan m 2 1 = catalan m := by
  rw [raneyFussCatalan_one_right, raneyCatalan_two]

/-- At $q = 1$ and positive shift $r + 1$, `PaperLib.Nat.raneyFussCatalan m 1 (r + 1)` equals
$\binom{m + r}{r}$. -/
@[simp]
theorem raneyFussCatalan_one_left_succ (m r : ℕ) :
    raneyFussCatalan m 1 (r + 1) = (m + r).choose r := by
  rw [raneyFussCatalan_def, mul_one]
  have hsymm : (m + (r + 1)).choose m = (m + (r + 1)).choose (r + 1) :=
    choose_symm_of_eq_add rfl
  have habs : (m + r + 1) * (m + r).choose r = (m + r + 1).choose (r + 1) * (r + 1) :=
    add_one_mul_choose_eq (m + r) r
  rw [hsymm, ← _root_.Nat.add_assoc, mul_comm (r + 1), ← habs, mul_div_right _ (succ_pos _)]

/-- At $q = 1$ and $r = 1$, `PaperLib.Nat.raneyFussCatalan m 1 1` equals $1$. -/
theorem raneyFussCatalan_one_left_one (m : ℕ) : raneyFussCatalan m 1 1 = 1 := by
  simp

/-- For all $m, q, r \in \mathbb{N}$ with $r > 0$, $m q + r$ divides $r \binom{m q + r}{m}$. -/
theorem dvd_mul_choose_raneyFussCatalan (m q r : ℕ) (hr : 0 < r) :
    m * q + r ∣ r * (m * q + r).choose m :=
  ⟨_root_.PowerSeries.coeff m (_root_.PowerSeries.raneyCatalanSeries q ^ r),
    (mul_coeff_raneyCatalanSeries_pow m q r hr).symm⟩

/-- Exact division identity $(m q + r) A_m(q, r) = r \binom{m q + r}{m}$ for all $m, q, r \in
\mathbb{N}$. -/
theorem mul_raneyFussCatalan_eq_mul_choose (m q r : ℕ) :
    (m * q + r) * raneyFussCatalan m q r = r * (m * q + r).choose m := by
  cases r with
  | zero => simp
  | succ r =>
    exact mul_div_cancel' (dvd_mul_choose_raneyFussCatalan m q (r + 1) (succ_pos r))

private theorem coeff_raneyCatalanSeries_pow (m q r : ℕ) (hr : 0 < r) :
    _root_.PowerSeries.coeff m (_root_.PowerSeries.raneyCatalanSeries q ^ r) =
      raneyFussCatalan m q r := by
  rw [raneyFussCatalan_def, ← mul_coeff_raneyCatalanSeries_pow m q r hr,
    mul_div_right _ (by positivity)]

/-- Positivity characterization: `0 < raneyFussCatalan m q r` holds if and only if `0 < r` and
`m ≤ m * q + r`. -/
theorem raneyFussCatalan_pos_iff (m q r : ℕ) :
    0 < raneyFussCatalan m q r ↔ 0 < r ∧ m ≤ m * q + r := by
  constructor
  · intro hpos
    by_contra! hle
    rcases eq_or_ne r 0 with rfl | hr0
    · simp at hpos
    · have hlt : m * q + r < m := hle (pos_of_ne_zero hr0)
      have hch : (m * q + r).choose m = 0 := choose_eq_zero_of_lt hlt
      have hm := mul_raneyFussCatalan_eq_mul_choose m q r
      rw [hch, mul_zero] at hm
      rcases mul_eq_zero.mp hm with hmqr | h0
      · omega
      · omega
  · rintro ⟨hr, hm⟩
    have hch : 0 < (m * q + r).choose m := choose_pos hm
    have hmul : 0 < (m * q + r) * raneyFussCatalan m q r := by
      rw [mul_raneyFussCatalan_eq_mul_choose]
      exact mul_pos hr hch
    exact pos_of_mul_pos_right hmul (_root_.Nat.zero_le _)

/-- For positive slope $q > 0$ and positive shift $r > 0$, every two-parameter Raney–Fuss–Catalan
number `PaperLib.Nat.raneyFussCatalan m q r` is strictly positive. -/
theorem raneyFussCatalan_pos (m q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    0 < raneyFussCatalan m q r := by
  refine (raneyFussCatalan_pos_iff m q r).mpr ⟨hr, ?_⟩
  exact le_trans (le_mul_of_one_le_right (_root_.Nat.zero_le m) hq) (_root_.Nat.le_add_right _ _)

/-- **Raney's convolution identity** (antidiagonal form): for all $m, q \in \mathbb{N}$ and $r, s >
0$, $\sum_{i + j = m} A_i(q, r) A_j(q, s) = A_m(q, r + s)$. -/
theorem sum_raneyFussCatalan_mul (m q r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    ∑ ij ∈ Finset.antidiagonal m, raneyFussCatalan ij.1 q r * raneyFussCatalan ij.2 q s =
      raneyFussCatalan m q (r + s) := by
  have hpow : _root_.PowerSeries.coeff m
      (_root_.PowerSeries.raneyCatalanSeries q ^ r *
        _root_.PowerSeries.raneyCatalanSeries q ^ s) =
      _root_.PowerSeries.coeff m (_root_.PowerSeries.raneyCatalanSeries q ^ (r + s)) := by
    rw [← pow_add]
  rw [_root_.PowerSeries.coeff_mul, coeff_raneyCatalanSeries_pow m q (r + s) (add_pos hr hs)]
    at hpow
  refine Eq.trans ?_ hpow
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeff_raneyCatalanSeries_pow ij.1 q r hr, coeff_raneyCatalanSeries_pow ij.2 q s hs]

/-- **Raney's convolution identity** (range form): for all $m, q \in \mathbb{N}$ and $r, s > 0$,
$\sum_{i = 0}^m A_i(q, r) A_{m - i}(q, s) = A_m(q, r + s)$. -/
theorem sum_range_raneyFussCatalan_mul (m q r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    ∑ i ∈ Finset.range (m + 1), raneyFussCatalan i q r * raneyFussCatalan (m - i) q s =
      raneyFussCatalan m q (r + s) := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ raneyFussCatalan i q r * raneyFussCatalan j q s)]
  exact sum_raneyFussCatalan_mul m q r s hr hs

/-- Recurrence relating $A_{m+1}(q, 1)$ and $A_m(q, q)$ for positive slope $q > 0$. -/
theorem raneyFussCatalan_succ_one (m q : ℕ) (hq : 0 < q) :
    raneyFussCatalan (m + 1) q 1 = raneyFussCatalan m q q := by
  rw [raneyFussCatalan_one_right, ← _root_.PowerSeries.coeff_raneyCatalanSeries,
    _root_.PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow q, map_add,
    _root_.PowerSeries.coeff_one, ite_eq_right (succ_ne_zero m), zero_add,
    _root_.PowerSeries.coeff_succ_X_mul, coeff_raneyCatalanSeries_pow m q q hq]

/-- **Multi-fold Raney convolution**: for $r > 0$ and all $m, q \in \mathbb{N}$, summing
$\prod_{j = 0}^{r - 1} A_{f(j)}(q, 1)$ over all weak compositions $f : \mathrm{Fin}\,r \to
\mathrm{Fin}(m + 1)$ of total sum $m$ yields $A_m(q, r)$. -/
theorem sum_raneyFussCatalan_prod (q r : ℕ) (hr : 0 < r) :
    ∀ m : ℕ,
      ∑ f ∈ (Finset.univ : Finset (Fin r → Fin (m + 1))).filter
          (fun f ↦ ∑ j, (f j).val = m),
        ∏ j, raneyFussCatalan (f j).val q 1 = raneyFussCatalan m q r := by
  obtain ⟨r₀, rfl⟩ := exists_eq_succ_of_ne_zero hr.ne'
  clear hr
  induction r₀ with
  | zero =>
    intro m
    have hfilt :
        (Finset.univ : Finset (Fin 1 → Fin (m + 1))).filter (fun f ↦ ∑ j, (f j).val = m) =
          {fun _ ↦ ⟨m, _root_.Nat.lt_succ_self m⟩} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_one]
      constructor
      · intro h; funext j; fin_cases j; exact Fin.ext h
      · rintro rfl; rfl
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one]
  | succ r₀ ih =>
    intro m
    -- Step 1: Partition `(r₀ + 2)`-tuples of sum `m` by first entry `i ∈ [0, m]`.
    let S := (Finset.univ : Finset (Fin (r₀ + 2) → Fin (m + 1))).filter
      (fun f ↦ ∑ j, (f j).val = m)
    let T (i : ℕ) := (Finset.univ : Finset (Fin (r₀ + 1) → Fin (m - i + 1))).filter
      (fun g ↦ ∑ j, (g j).val = m - i)
    let Φ (p : Σ i : ℕ, Fin (r₀ + 1) → Fin (m - i + 1))
        (hp : p ∈ (Finset.range (m + 1)).sigma T) : Fin (r₀ + 2) → Fin (m + 1) :=
      Fin.cons ⟨p.1, Finset.mem_range.mp (Finset.mem_sigma.mp hp).1⟩
        (fun j ↦ ⟨(p.2 j).val, by
          have := (p.2 j).isLt; have := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1; omega⟩)
    have hsum :
        ∑ f ∈ S, ∏ j, raneyFussCatalan (f j).val q 1 =
          ∑ i ∈ Finset.range (m + 1),
            ∑ g ∈ T i, raneyFussCatalan i q 1 * ∏ j, raneyFussCatalan (g j).val q 1 := by
      rw [← Finset.sum_sigma (Finset.range (m + 1)) T
        (fun p ↦ raneyFussCatalan p.1 q 1 * ∏ j, raneyFussCatalan (p.2 j).val q 1)]
      refine (Finset.sum_bij Φ ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases p with ⟨i, g⟩
        have hmem := Finset.mem_sigma.mp hp
        have hi : i < m + 1 := Finset.mem_range.mp hmem.1
        have hg : ∑ j, (g j).val = m - i := (Finset.mem_filter.mp hmem.2).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Φ, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ] at hg ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        rcases p₁ with ⟨i₁, g₁⟩; rcases p₂ with ⟨i₂, g₂⟩
        have h0 := congrFun hEq 0
        simp only [Φ, Fin.cons_zero] at h0
        have hi : i₁ = i₂ := congrArg Fin.val h0
        subst hi
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext j
        have hj : (g₁ j).val = (g₂ j).val := by
          simpa only [Φ, Fin.cons_succ] using congrArg Fin.val (congrFun hEq j.succ)
        exact Fin.ext hj
      · intro f hf
        have hfs := (Finset.mem_filter.mp hf).2
        rw [Fin.sum_univ_succ] at hfs
        have hi : (f 0).val ∈ Finset.range (m + 1) := Finset.mem_range.mpr (f 0).isLt
        let g : Fin (r₀ + 1) → Fin (m - (f 0).val + 1) := fun j ↦
          ⟨(f j.succ).val, by
            have hle : (f j.succ).val ≤ ∑ k : Fin (r₀ + 1), (f k.succ).val :=
              Finset.single_le_sum (f := fun k : Fin (r₀ + 1) ↦ (f k.succ).val)
                (fun _ _ ↦ _root_.Nat.zero_le _) (Finset.mem_univ j)
            omega⟩
        have hg : g ∈ T (f 0).val := by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, g]
          omega
        refine ⟨⟨(f 0).val, g⟩, Finset.mem_sigma.mpr ⟨hi, hg⟩, ?_⟩
        funext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [Φ]
        · simp [Φ, g]
      · intro p hp
        simp [Φ, Fin.prod_univ_succ]
    -- Step 2: Apply the induction hypothesis and Raney's two-fold convolution.
    rw [hsum]
    calc
      ∑ i ∈ Finset.range (m + 1),
          ∑ g ∈ T i, raneyFussCatalan i q 1 * ∏ j, raneyFussCatalan (g j).val q 1
        = ∑ i ∈ Finset.range (m + 1),
            raneyFussCatalan i q 1 * ∑ g ∈ T i, ∏ j, raneyFussCatalan (g j).val q 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ Finset.range (m + 1),
            raneyFussCatalan i q 1 * raneyFussCatalan (m - i) q (r₀ + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [ih (m - i)]
      _ = raneyFussCatalan m q (1 + (r₀ + 1)) :=
          sum_range_raneyFussCatalan_mul m q 1 (r₀ + 1) one_pos (succ_pos r₀)
      _ = raneyFussCatalan m q (r₀ + 2) := by rw [_root_.Nat.add_comm]

/-- **$q$-fold tree convolution**: for $q > 0$ and all $m \in \mathbb{N}$,
$A_{m + 1}(q, 1) = \sum_{i_0 + \dots + i_{q - 1} = m} \prod_{j = 0}^{q - 1} A_{i_j}(q, 1)$. -/
theorem raneyFussCatalan_succ_one_eq_sum_prod (m q : ℕ) (hq : 0 < q) :
    raneyFussCatalan (m + 1) q 1 =
      ∑ f ∈ (Finset.univ : Finset (Fin q → Fin (m + 1))).filter
          (fun f ↦ ∑ j, (f j).val = m),
        ∏ j, raneyFussCatalan (f j).val q 1 := by
  rw [raneyFussCatalan_succ_one m q hq, sum_raneyFussCatalan_prod q q hq m]

/-- Concrete evaluation: $A_2(3, 1) = 3$. -/
theorem raneyFussCatalan_two_three_one : raneyFussCatalan 2 3 1 = 3 := by decide

/-- Concrete evaluation: $A_3(3, 1) = 12$. -/
theorem raneyFussCatalan_three_three_one : raneyFussCatalan 3 3 1 = 12 := by decide

/-- Concrete evaluation: $A_2(4, 1) = 4$. -/
theorem raneyFussCatalan_two_four_one : raneyFussCatalan 2 4 1 = 4 := by decide

/-- Concrete evaluation: $A_3(4, 1) = 22$. -/
theorem raneyFussCatalan_three_four_one : raneyFussCatalan 3 4 1 = 22 := by decide

end Nat

end PaperLib

section

open PowerSeries (coeff constantCoeff mk raneyCatalanSeries coeff_mk
  coeff_zero_eq_constantCoeff_apply)

namespace PaperLib

namespace PowerSeries

/-- The ordinary generating series $G_{q, r}(X) := \sum_{m=0}^\infty A_m(q, r) X^m \in
\mathbb{N}\llbracket X \rrbracket$ of the two-parameter Raney–Fuss–Catalan numbers. -/
@[expose]
def raneyFussCatalanSeries (q r : ℕ) : _root_.PowerSeries ℕ :=
  mk (fun m ↦ Nat.raneyFussCatalan m q r)

/-- Explicit unfolding formula for `PaperLib.PowerSeries.raneyFussCatalanSeries`. -/
theorem raneyFussCatalanSeries_def (q r : ℕ) :
    raneyFussCatalanSeries q r = mk (fun m ↦ Nat.raneyFussCatalan m q r) := rfl

/-- The `m`-th coefficient of `PaperLib.PowerSeries.raneyFussCatalanSeries q r` is
`PaperLib.Nat.raneyFussCatalan m q r`. -/
@[simp, grind =]
theorem coeff_raneyFussCatalanSeries (m q r : ℕ) :
    coeff m (raneyFussCatalanSeries q r) = Nat.raneyFussCatalan m q r :=
  coeff_mk m (fun m ↦ Nat.raneyFussCatalan m q r)

/-- The constant coefficient of `PaperLib.PowerSeries.raneyFussCatalanSeries q r` is `0` when
`r = 0` and `1` when `r > 0`. -/
@[simp, grind =]
theorem constantCoeff_raneyFussCatalanSeries (q r : ℕ) :
    constantCoeff (raneyFussCatalanSeries q r) = if r = 0 then 0 else 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_raneyFussCatalanSeries,
    Nat.raneyFussCatalan_zero_left]

/-- At $r = 0$, the two-parameter Raney–Fuss–Catalan generating series vanishes identically. -/
@[simp]
theorem raneyFussCatalanSeries_zero_right (q : ℕ) : raneyFussCatalanSeries q 0 = 0 := by
  ext m
  simp

/-- At $r = 1$, `PaperLib.PowerSeries.raneyFussCatalanSeries q 1` equals
`PowerSeries.raneyCatalanSeries q`. -/
theorem raneyFussCatalanSeries_one_right (q : ℕ) :
    raneyFussCatalanSeries q 1 = raneyCatalanSeries q := by
  ext m
  simp

/-- For $r > 0$, `PaperLib.PowerSeries.raneyFussCatalanSeries q r` equals the $r$-th power
`PowerSeries.raneyCatalanSeries q ^ r`. -/
theorem raneyFussCatalanSeries_eq_raneyCatalanSeries_pow (q r : ℕ) (hr : 0 < r) :
    raneyFussCatalanSeries q r = raneyCatalanSeries q ^ r := by
  ext m
  rw [coeff_raneyFussCatalanSeries, Nat.coeff_raneyCatalanSeries_pow m q r hr]

/-- Multiplicative law $G_{q, r}(X) \cdot G_{q, s}(X) = G_{q, r + s}(X)$ for $r, s > 0$. -/
theorem raneyFussCatalanSeries_mul (q r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    raneyFussCatalanSeries q r * raneyFussCatalanSeries q s = raneyFussCatalanSeries q (r + s) := by
  rw [raneyFussCatalanSeries_eq_raneyCatalanSeries_pow q r hr,
    raneyFussCatalanSeries_eq_raneyCatalanSeries_pow q s hs,
    raneyFussCatalanSeries_eq_raneyCatalanSeries_pow q (r + s) (_root_.Nat.add_pos_left hr s),
    pow_add]

end PowerSeries

end PaperLib

end
