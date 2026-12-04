module

public import PaperLib.NumberTheory.Sieve.SelbergSieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Selberg $\Lambda^2$ Sieve, Brun--Titchmarsh Inequality, and Brun's Twin-Prime Convergence

This module provides a standard Lean axioms treatment of three pillars of classical sieve theory
directly on canonical `PaperLib.NumberTheory.Sieve` and `PaperLib.NumberTheory.Prime.GoldbachTwin`
carriers:

1. **Selberg $\Lambda^2$ Sieve and Exact Quadratic Minimization** (on
   `BoundingSieve.selbergStrictSum` and `BoundingSieve.selbergDiagWeight`):
   - Product-over-primes expansion `selbergStrictSum_eq_sum_prod_nu` and `selbergTerms_eq_prod_nu`.
   - Pointwise upper-bound sieve inequality $1_{(a, P) = 1} \le (\sum_{d \mid (a, P)} w_d)^2$,
     Möbius diagonalization of the quadratic main term, the exact completion-of-the-square
     identity, exact minimum attainment $1 / V(z)$, uniqueness of the optimal Möbius coordinates
     and optimal weights `s.selbergDiagWeight z` on $d \mid P$, strict excess for suboptimal
     weights, and the master Selberg upper bound with explicit remainder control.
   - A concrete witness on $P = 6$, $z = 4$ achieving $V(4) = 5 / 2$ and minimum $2 / 5$.
2. **Brun--Titchmarsh Upper Bound in Arithmetic Progressions** (on `Nat.primeCountingMod`):
   - Sharp $(2 + \varepsilon)$ Brun--Titchmarsh upper bound on $\pi(x; q, a)$ for $x \ge C q$.
3. **Twin-Prime Upper Bound and Brun's Convergence Theorem** (on `Nat.primeShiftCount 2`,
   `PaperLib.Nat.IsLowerTwinPrime`, and `PaperLib.Nat.IsTwinPrimeMember`):
   - Unconditional Selberg bound $\pi_2(x) \le C x / (\log x)^2$ for $x \ge 3$, convergence of the
     twin-prime pair-reciprocal and member-reciprocal series (Brun's theorem), the exact identity
     $B_{\mathrm{pair}} = B_2 + 1 / 5$ arising from the unique prime triple $(3, 5, 7)$, explicit
     lower bounds $B_2 > 1$ and $B_{\mathrm{pair}} > 1$, and a quantitative $O(1 / \log N)$ dyadic
     tail bound.

## Namespace and import design

- Declarations live in `namespace PaperLib.NumberTheory.SelbergStieltjesApery` while consuming
  canonical `BoundingSieve`, `Nat.primeCountingMod`, `Nat.primeShiftCount`,
  `PaperLib.Nat.IsLowerTwinPrime`, and `PaperLib.Nat.IsTwinPrimeMember` APIs exposed via
  `public import PaperLib.NumberTheory.Sieve.SelbergSieve`.
- `PaperLib.NumberTheory.Sieve.BrunCombinatorial.BrunParitySieve` is intentionally not imported
  here (no prebuilt `.olean` dependency is needed): `brunMemberReciprocal_summable` derives
  directly from `SelbergSieve`'s `Nat.summable_inv_isLowerTwinPrime` by shifting the upper twin
  prime series and splitting `PaperLib.Nat.IsTwinPrimeMember` into lower and upper twin primes.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.NumberTheory.SelbergStieltjesApery

open scoped ArithmeticFunction.Moebius

/-! ### Part 1: Selberg $\Lambda^2$ Sieve, Diagonalization, Exact Minimum, and Master Bound -/

/-- Explicit product formula $h(d) = \prod_{p \mid d} \nu(p) / (1 - \nu(p))$ for $d \mid P$. -/
theorem selbergTerms_eq_prod_nu (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.selbergTerms d = ∏ p ∈ d.primeFactors, s.nu p / (1 - s.nu p) := by
  rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Product-over-primes expansion of `BoundingSieve.selbergStrictSum`. -/
theorem selbergStrictSum_eq_sum_prod_nu (s : BoundingSieve) (z : ℝ) :
    s.selbergStrictSum z =
      ∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ (d : ℝ) < z,
        ∏ p ∈ d.primeFactors, s.nu p / (1 - s.nu p) := by
  rw [BoundingSieve.selbergStrictSum_def]
  exact Finset.sum_congr rfl fun d hd ↦
    selbergTerms_eq_prod_nu s (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)

/-- Pointwise Selberg upper-bound sieve inequality: for any sequence $w$ with $w(1) = 1$,
$1_{(a, P) = 1} \le (\sum_{d \mid (a, P)} w(d))^2$. -/
theorem selberg_indicator_le_sq {P a : ℕ} {w : ℕ → ℝ} (hw1 : w 1 = 1) :
    (if Nat.gcd P a = 1 then (1 : ℝ) else 0) ≤
      (∑ d ∈ (Nat.gcd P a).divisors, w d) ^ 2 := by
  split_ifs with h
  · rw [h, Nat.divisors_one, Finset.sum_singleton, hw1, one_pow]
  · exact sq_nonneg _

/-- Explicit Möbius diagonalization of the Selberg $\Lambda^2$ quadratic form:
$\mathrm{mainSum}(\Lambda^2 w) = \sum_{l \mid P} h(l)^{-1} (\sum_{d \mid P,\, l \mid d}
\nu(d)\,w(d))^2$. -/
theorem selberg_quadraticForm_diagonalization (s : BoundingSieve) (w : ℕ → ℝ) :
    s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ l ∈ s.prodPrimes.divisors,
        (s.selbergTerms l)⁻¹ *
          (∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) ^ 2 := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_filter]

/-- Auxiliary Möbius linear constraint: if $w(1) = 1$ and $w(d) = 0$ for $d \mid P$ with
$z \le d$, then $\sum_{l \mid P,\, l < z} \mu(l)\,\xi_l(w) = 1$. -/
private theorem sum_moebius_mul_coord_eq_one (s : BoundingSieve) {z : ℝ} {w : ℕ → ℝ}
    (hw1 : w 1 = 1) (hsupp : ∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0) :
    ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < z,
      (μ l : ℝ) * (∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) = 1 := by
  have hzero : ∀ l ∈ s.prodPrimes.divisors,
      l ∉ s.prodPrimes.divisors.filter (fun l : ℕ ↦ (l : ℝ) < z) →
        (μ l : ℝ) * (∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) = 0 := by
    intro l hl hnl
    have hzl : z ≤ (l : ℝ) := not_lt.mp fun hlt ↦ hnl (Finset.mem_filter.mpr ⟨hl, hlt⟩)
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd ↦ ?_)
    rcases Finset.mem_filter.mp hd with ⟨hdP, hld⟩
    have hld_le : (l : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hdP) hld
    rw [hsupp d (Nat.dvd_of_mem_divisors hdP) (hzl.trans hld_le), mul_zero]
  rw [Finset.sum_subset (Finset.filter_subset _ _) hzero]
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ s.prodPrimes.divisors,
      (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * if l ∣ d then s.nu d * w d else 0) =
        if d = 1 then 1 else 0 := fun d hd ↦ by
    have hm := ArithmeticFunction.sum_moebius_divisors_dvd_dvd (l := 1)
      s.prodPrimes_squarefree hd
    simp only [one_dvd, true_and, ArithmeticFunction.moebius_apply_one, Int.cast_one] at hm
    have hfac :
        (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * if l ∣ d then s.nu d * w d else 0) =
          (s.nu d * w d) * ∑ l ∈ s.prodPrimes.divisors, if l ∣ d then (μ l : ℝ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hfac, hm]
    split_ifs with hd1 <;> simp [hd1, s.nu_mult.map_one, hw1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [s.prodPrimes_ne_zero]

/-- Exact completion-of-the-square identity for the Selberg quadratic form: for every admissible
weight $w$ ($w(1) = 1$ and $w(d) = 0$ for $d \mid P$ with $z \le d$), the excess over the
minimum $1 / V(z)$ is an exact sum of weighted squares. -/
theorem selbergSieve_quadraticForm_sub_min_eq (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    {w : ℕ → ℝ} (hw1 : w 1 = 1)
    (hsupp : ∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0) :
    s.mainSum (BoundingSieve.lambdaSquared w) - 1 / s.selbergStrictSum z =
      ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < z,
        (s.selbergTerms l)⁻¹ *
          ((∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) -
            (μ l : ℝ) * s.selbergTerms l / s.selbergStrictSum z) ^ 2 := by
  let D := s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < z
  let ξ (l : ℕ) : ℝ := ∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d
  have hJpos : 0 < s.selbergStrictSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergStrictSum hz)
  have hJne : s.selbergStrictSum z ≠ 0 := hJpos.ne'
  have hlin : ∑ l ∈ D, (μ l : ℝ) * ξ l = 1 := sum_moebius_mul_coord_eq_one s hw1 hsupp
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ l ∈ D, (s.selbergTerms l)⁻¹ * (ξ l) ^ 2 := by
    rw [selberg_quadraticForm_diagonalization]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hnl ↦ ?_
    have hzl : z ≤ (l : ℝ) := not_lt.mp fun hlt ↦ hnl (Finset.mem_filter.mpr ⟨hl, hlt⟩)
    have hξ0 : ξ l = 0 := Finset.sum_eq_zero fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdP, hld⟩
      have hld_le : (l : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hdP) hld
      rw [hsupp d (Nat.dvd_of_mem_divisors hdP) (hzl.trans hld_le), mul_zero]
    rw [hξ0, zero_pow two_ne_zero, mul_zero]
  have hexpand :
      ∑ l ∈ D, (s.selbergTerms l)⁻¹ *
          (ξ l - (μ l : ℝ) * s.selbergTerms l / s.selbergStrictSum z) ^ 2 =
        ∑ l ∈ D, ((s.selbergTerms l)⁻¹ * (ξ l) ^ 2 -
          (2 / s.selbergStrictSum z) * ((μ l : ℝ) * ξ l) +
          s.selbergTerms l / (s.selbergStrictSum z) ^ 2) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
    have hh_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
    have hmu_sq : (μ l : ℝ) ^ 2 = 1 := by
      rw [← sq_abs, ← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP)]
      norm_num
    field_simp [hh_ne, hJne]
    linear_combination (s.selbergTerms l) ^ 2 * hmu_sq
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, ← BoundingSieve.selbergStrictSum_def, hlin, ← hmain]
  field_simp [hJne]
  ring

/-- **Exact quadratic minimization for the Selberg $\Lambda^2$ sieve**: for every $z > 1$, the
quadratic main term has sharp lower bound $1 / V(z)$ over all admissible weights ($w(1) = 1$,
$w(d) = 0$ for $d \mid P$ with $z \le d$), and `s.selbergDiagWeight z` attains $1 / V(z)$
exactly. -/
theorem selbergSieve_quadraticMin_exact (s : BoundingSieve) {z : ℝ} (hz : 1 < z) :
    (∀ w : ℕ → ℝ, w 1 = 1 →
        (∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0) →
        1 / s.selbergStrictSum z ≤ s.mainSum (BoundingSieve.lambdaSquared w)) ∧
      s.mainSum (BoundingSieve.lambdaSquared (s.selbergDiagWeight z)) =
        1 / s.selbergStrictSum z := by
  refine ⟨fun w hw1 hsupp ↦ ?_, ?_⟩
  · rw [← BoundingSieve.selbergQuadForm_eq_mainSum_lambdaSquared]
    exact s.inv_selbergStrictSum_le_selbergQuadForm hz hw1 hsupp
  · rw [← BoundingSieve.selbergQuadForm_eq_mainSum_lambdaSquared,
      s.selbergQuadForm_selbergDiagWeight_eq]

/-- Characterization of minimizers in Möbius coordinates: an admissible weight $w$ attains the
minimum $1 / V(z)$ if and only if its Möbius-transformed coordinates satisfy
$\xi_l(w) = \mu(l) h(l) / V(z)$ for $l < z$ and $\xi_l(w) = 0$ for $l \ge z$. -/
theorem selbergSieve_quadraticMin_coords_iff (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    {w : ℕ → ℝ} (hw1 : w 1 = 1)
    (hsupp : ∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0) :
    s.mainSum (BoundingSieve.lambdaSquared w) = 1 / s.selbergStrictSum z ↔
      ∀ l : ℕ, l ∣ s.prodPrimes →
        (∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) =
          if (l : ℝ) < z then (μ l : ℝ) * s.selbergTerms l / s.selbergStrictSum z else 0 := by
  have hsub := selbergSieve_quadraticForm_sub_min_eq s hz hw1 hsupp
  constructor
  · intro hmin l hlP
    have hsum0 :
        ∑ m ∈ s.prodPrimes.divisors.filter fun m : ℕ ↦ (m : ℝ) < z,
          (s.selbergTerms m)⁻¹ *
            ((∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ m ∣ d, s.nu d * w d) -
              (μ m : ℝ) * s.selbergTerms m / s.selbergStrictSum z) ^ 2 = 0 := by
      linarith only [hsub, hmin]
    split_ifs with hlz
    · have hmem : l ∈ s.prodPrimes.divisors.filter (fun m : ℕ ↦ (m : ℝ) < z) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hlP, s.prodPrimes_ne_zero⟩, hlz⟩
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m hm ↦
        mul_nonneg (inv_nonneg.mpr (s.selbergTerms_pos
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le) (sq_nonneg _))).mp
        hsum0 l hmem
      have hpos : 0 < (s.selbergTerms l)⁻¹ := inv_pos.mpr (s.selbergTerms_pos hlP)
      have hsq0 : ((∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) -
          (μ l : ℝ) * s.selbergTerms l / s.selbergStrictSum z) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · have hzl : z ≤ (l : ℝ) := not_lt.mp hlz
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rcases Finset.mem_filter.mp hd with ⟨hdP, hld⟩
      have hld_le : (l : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hdP) hld
      rw [hsupp d (Nat.dvd_of_mem_divisors hdP) (hzl.trans hld_le), mul_zero]
  · intro hcoords
    have hsum0 :
        ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ (l : ℝ) < z,
          (s.selbergTerms l)⁻¹ *
            ((∑ d ∈ s.prodPrimes.divisors.filter fun d : ℕ ↦ l ∣ d, s.nu d * w d) -
              (μ l : ℝ) * s.selbergTerms l / s.selbergStrictSum z) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rcases Finset.mem_filter.mp hl with ⟨hlP, hlz⟩
      rw [hcoords l (Nat.dvd_of_mem_divisors hlP)]
      simp only [hlz, ↓reduceIte, sub_self, zero_pow two_ne_zero, mul_zero]
    linarith only [hsub, hsum0]

/-- Uniqueness of the optimal Selberg weights on divisors of $P$: any admissible minimizer agrees
with `s.selbergDiagWeight z` on every $d \mid P$. -/
theorem selbergSieve_quadraticMin_unique_of_dvd (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    {w : ℕ → ℝ} (hw1 : w 1 = 1)
    (hsupp : ∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0)
    (hmin : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / s.selbergStrictSum z)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    w d = s.selbergDiagWeight z d := by
  have hcoords := (selbergSieve_quadraticMin_coords_iff s hz hw1 hsupp).mp hmin
  have hJne : s.selbergStrictSum z ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (s.one_le_selbergStrictSum hz)).ne'
  have hinv :
      ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ d ∣ l,
        (μ (l / d) : ℝ) *
          (∑ m ∈ s.prodPrimes.divisors.filter fun m : ℕ ↦ l ∣ m, s.nu m * w m) =
        s.nu d * w d := by
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    have hpush : ∀ l : ℕ,
        (if d ∣ l then
          ∑ m ∈ s.prodPrimes.divisors, (μ (l / d) : ℝ) * if l ∣ m then s.nu m * w m else 0
        else 0) =
          ∑ m ∈ s.prodPrimes.divisors,
            if d ∣ l then (μ (l / d) : ℝ) * if l ∣ m then s.nu m * w m else 0 else 0 :=
      fun l ↦ by split_ifs <;> simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ s.prodPrimes.divisors,
        (∑ l ∈ s.prodPrimes.divisors,
          if d ∣ l then (μ (l / d) : ℝ) * if l ∣ m then s.nu m * w m else 0 else 0) =
          if m = d then s.nu d * w d else 0 := fun m hm ↦ by
      have hm_eq :
          (∑ l ∈ s.prodPrimes.divisors,
            if d ∣ l then (μ (l / d) : ℝ) * if l ∣ m then s.nu m * w m else 0 else 0) =
            (s.nu m * w m) *
              ∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ∣ m then (μ (l / d) : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases h1 : d ∣ l <;> by_cases h2 : l ∣ m <;> simp [h1, h2]
        ring
      have hmu_sum :
          (∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ∣ m then (μ (l / d) : ℝ) else 0) =
            if m = d then 1 else 0 := by
        have hmoeb := ArithmeticFunction.sum_moebius_divisors_dvd_dvd (l := d)
          s.prodPrimes_squarefree hm
        have hmu_d_sq : (μ d : ℝ) ^ 2 = 1 := by
          rw [← sq_abs, ← Int.cast_abs,
            ArithmeticFunction.abs_moebius_eq_one_of_squarefree
              (s.squarefree_of_dvd_prodPrimes hd)]
          norm_num
        have hmul :
            (μ d : ℝ) *
              (∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ∣ m then (μ (l / d) : ℝ) else 0) =
              ∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ∣ m then (μ l : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          split_ifs with hdlm
          · have hl_sq : Squarefree l :=
              s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hl)
            have hcop : d.Coprime (l / d) :=
              (Nat.squarefree_mul_iff.mp (by rwa [Nat.mul_div_cancel' hdlm.1])).1
            have hmul_mu : μ l = μ d * μ (l / d) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hdlm.1]
              exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
            rw [hmul_mu, Int.cast_mul]
          · rw [mul_zero]
        have hres : (μ d : ℝ) *
            (∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ∣ m then (μ (l / d) : ℝ) else 0) =
            (μ d : ℝ) * (if m = d then 1 else 0) := by
          rw [hmul, hmoeb]
          split_ifs <;> simp
        have hmu_ne : (μ d : ℝ) ≠ 0 := by
          intro h0; rw [h0] at hmu_d_sq; norm_num at hmu_d_sq
        exact mul_left_cancel₀ hmu_ne hres
      rw [hm_eq, hmu_sum]
      split_ifs with hmd <;> simp [hmd]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [Nat.mem_divisors.mpr ⟨hd, s.prodPrimes_ne_zero⟩]
  have hrhs :
      ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ d ∣ l,
        (μ (l / d) : ℝ) *
          (∑ m ∈ s.prodPrimes.divisors.filter fun m : ℕ ↦ l ∣ m, s.nu m * w m) =
        ((μ d : ℝ) / s.selbergStrictSum z) *
          ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ d ∣ l ∧ (l : ℝ) < z,
            s.selbergTerms l := by
    have hfilt :
        (s.prodPrimes.divisors.filter fun l : ℕ ↦ d ∣ l ∧ (l : ℝ) < z) =
          (s.prodPrimes.divisors.filter fun l : ℕ ↦ d ∣ l).filter fun l : ℕ ↦ (l : ℝ) < z := by
      ext l; simp [and_assoc]
    rw [Finset.mul_sum, hfilt]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rcases Finset.mem_filter.mp hl with ⟨hlP, hdl⟩
    rw [hcoords l (Nat.dvd_of_mem_divisors hlP)]
    split_ifs with hlz
    · have hl_sq : Squarefree l :=
        s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hlP)
      have hcop : d.Coprime (l / d) :=
        (Nat.squarefree_mul_iff.mp (by rwa [Nat.mul_div_cancel' hdl])).1
      have hld_sq : Squarefree (l / d) :=
        (Nat.squarefree_mul_iff.mp (by rwa [Nat.mul_div_cancel' hdl])).2.2
      have hmul_mu : μ l = μ d * μ (l / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdl]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have hmu_sq : (μ (l / d) : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree hld_sq]
        norm_num
      rw [hmul_mu, Int.cast_mul]
      field_simp [hJne]
      linear_combination (μ d : ℝ) * s.selbergTerms l * hmu_sq
    · rw [mul_zero]
  have heq : s.nu d * w d =
      ((μ d : ℝ) / s.selbergStrictSum z) *
        ∑ l ∈ s.prodPrimes.divisors.filter fun l : ℕ ↦ d ∣ l ∧ (l : ℝ) < z,
          s.selbergTerms l :=
    hinv.symm.trans hrhs
  have hnu_ne : s.nu d ≠ 0 := s.nu_ne_zero hd
  rw [BoundingSieve.selbergDiagWeight_def]
  simp only [hd, ↓reduceIte]
  apply mul_left_cancel₀ hnu_ne
  rw [heq]
  field_simp [hnu_ne, hJne]

/-- Strict quadratic excess: any admissible weight $w$ differing from `s.selbergDiagWeight z`
at some divisor $d \mid P$ has strictly larger main term than $1 / V(z)$. -/
theorem selbergSieve_quadraticMin_strict_of_ne (s : BoundingSieve) {z : ℝ} (hz : 1 < z)
    {w : ℕ → ℝ} (hw1 : w 1 = 1)
    (hsupp : ∀ d : ℕ, d ∣ s.prodPrimes → z ≤ (d : ℝ) → w d = 0)
    (hne : ∃ d : ℕ, d ∣ s.prodPrimes ∧ w d ≠ s.selbergDiagWeight z d) :
    1 / s.selbergStrictSum z < s.mainSum (BoundingSieve.lambdaSquared w) := by
  have hle := (selbergSieve_quadraticMin_exact s hz).1 w hw1 hsupp
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases hne with ⟨d, hd, hwd⟩
  exact hwd (selbergSieve_quadraticMin_unique_of_dvd s hz hw1 hsupp heq.symm hd)

/-- Uniform remainder bound for the optimal Selberg weights via $|\lambda_d^*(z)| \le 1$. -/
theorem selbergSieve_errSum_optimal_le (s : BoundingSieve) (z : ℝ) :
    s.errSum (BoundingSieve.lambdaSquared (s.selbergDiagWeight z)) ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter fun d₁ : ℕ ↦ (d₁ : ℝ) < z,
        ∑ d₂ ∈ s.prodPrimes.divisors.filter fun d₂ : ℕ ↦ (d₂ : ℝ) < z,
          |s.rem (d₁.lcm d₂)| := by
  let w := s.selbergDiagWeight z
  let D := s.prodPrimes.divisors.filter fun d : ℕ ↦ (d : ℝ) < z
  have hpt : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then |s.rem d| else 0 := by
    intro d hd
    have hlam :
        |BoundingSieve.lambdaSquared w d| ≤
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
      rw [BoundingSieve.lambdaSquared]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun d₁ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
        Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd)
      have hstep :
          (∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
            |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0|) ≤
            ∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
              |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| :=
        (Finset.sum_le_sum fun d₁ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      refine hstep.trans ?_
      have hcut :
          (∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
            |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0|) =
            ∑ d₁ ∈ D, ∑ d₂ ∈ D, |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| := by
        have houter :
            (∑ d₁ ∈ s.prodPrimes.divisors, ∑ d₂ ∈ s.prodPrimes.divisors,
              |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0|) =
              ∑ d₁ ∈ D, ∑ d₂ ∈ s.prodPrimes.divisors,
                |if d = d₁.lcm d₂ then w d₁ * w d₂ else 0| := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hnd₁ ↦ ?_
          have hzd₁ : z ≤ (d₁ : ℝ) :=
            not_lt.mp fun hlt ↦ hnd₁ (Finset.mem_filter.mpr ⟨hd₁, hlt⟩)
          refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
          dsimp only [w]
          rw [s.selbergDiagWeight_of_le hzd₁, zero_mul]
          split_ifs <;> simp
        rw [houter]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d₂ hd₂ hnd₂ ↦ ?_
        have hzd₂ : z ≤ (d₂ : ℝ) :=
          not_lt.mp fun hlt ↦ hnd₂ (Finset.mem_filter.mpr ⟨hd₂, hlt⟩)
        dsimp only [w]
        rw [s.selbergDiagWeight_of_le hzd₂, mul_zero]
        split_ifs <;> simp
      rw [hcut]
      refine Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum fun d₂ _ ↦ ?_
      split_ifs
      · rw [abs_mul]
        nlinarith [abs_nonneg (w d₁), abs_nonneg (w d₂),
          s.abs_selbergDiagWeight_le_one z d₁, s.abs_selbergDiagWeight_le_one z d₂]
      · simp
    calc |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then |s.rem d| else 0 := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          split_ifs <;> simp
  calc s.errSum (BoundingSieve.lambdaSquared w)
      = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d| := rfl
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then |s.rem d| else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          ∑ d ∈ s.prodPrimes.divisors, if d = d₁.lcm d₂ then |s.rem d| else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_comm
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)| := by
        refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
        have hlcm_mem : d₁.lcm d₂ ∈ s.prodPrimes.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.lcm_dvd
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1), s.prodPrimes_ne_zero⟩
        rw [Finset.sum_ite_eq']
        simp only [hlcm_mem, ↓reduceIte]

/-- **Master Selberg $\Lambda^2$ sieve upper bound**: for any $z > 1$, the sifted sum satisfies
$S(A, P) \le X / V(z) + \mathrm{errSum}(\Lambda^2 \lambda^*(z))$ and the error sum is bounded
by $\sum_{d_1, d_2 \mid P,\, d_i < z} |R_{[d_1, d_2]}|$. -/
theorem selbergSieve_upperBound_master (s : BoundingSieve) {z : ℝ} (hz : 1 < z) :
    s.siftedSum ≤
        s.totalMass / s.selbergStrictSum z +
          s.errSum (BoundingSieve.lambdaSquared (s.selbergDiagWeight z)) ∧
      s.siftedSum ≤
        s.totalMass / s.selbergStrictSum z +
          ∑ d₁ ∈ s.prodPrimes.divisors.filter fun d₁ : ℕ ↦ (d₁ : ℝ) < z,
            ∑ d₂ ∈ s.prodPrimes.divisors.filter fun d₂ : ℕ ↦ (d₂ : ℝ) < z,
              |s.rem (d₁.lcm d₂)| := by
  have h1 :
      s.siftedSum ≤
        s.totalMass / s.selbergStrictSum z +
          s.errSum (BoundingSieve.lambdaSquared (s.selbergDiagWeight z)) := by
    have hupper := BoundingSieve.upperMoebius_lambdaSquared (s.selbergDiagWeight z)
      (s.selbergDiagWeight_one hz)
    have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
    rw [(selbergSieve_quadraticMin_exact s hz).2, mul_one_div] at hbase
    exact hbase
  exact ⟨h1, by linarith only [h1, selbergSieve_errSum_optimal_le s z]⟩

/-- Concrete non-vacuity witness on $P = 6$, $z = 4$: $V(4) = 5 / 2$, the optimal weight
attains the exact minimum $2 / 5$, and the trivial admissible weight $w_0 = \mathbf{1}_{d=1}$
has strictly larger quadratic form $1 > 2 / 5$. -/
theorem exists_selbergSieve_witness_six :
    ∃ s : BoundingSieve,
      s.prodPrimes = 6 ∧
      s.selbergStrictSum 4 = 5 / 2 ∧
      s.mainSum (BoundingSieve.lambdaSquared (s.selbergDiagWeight 4)) = 2 / 5 ∧
      s.mainSum (BoundingSieve.lambdaSquared (fun d : ℕ ↦ if d = 1 then 1 else 0)) = 1 ∧
      2 / 5 < s.mainSum (BoundingSieve.lambdaSquared (fun d : ℕ ↦ if d = 1 then 1 else 0)) := by
  obtain ⟨s, hP, hV, _, _, _, _⟩ := BoundingSieve.exists_selbergQuadForm_witness_six
  have hopt : s.mainSum (BoundingSieve.lambdaSquared (s.selbergDiagWeight 4)) = 2 / 5 := by
    rw [(selbergSieve_quadraticMin_exact s (by norm_num)).2, hV]
    norm_num
  have htriv :
      s.mainSum (BoundingSieve.lambdaSquared (fun d : ℕ ↦ if d = 1 then 1 else 0)) = 1 := by
    rw [BoundingSieve.mainSum]
    have hlam : ∀ d : ℕ,
        BoundingSieve.lambdaSquared (fun n : ℕ ↦ if n = 1 then 1 else 0) d =
          if d = 1 then 1 else 0 := fun d ↦ by
      rw [BoundingSieve.lambdaSquared]
      split_ifs with hd1
      · subst hd1; simp
      · refine Finset.sum_eq_zero fun d₁ _ ↦ Finset.sum_eq_zero fun d₂ _ ↦ ?_
        split_ifs with h1 h2 h3
        · subst h2 h3; exact absurd (by simpa using h1) hd1
        · simp
        · simp
        · simp
        · rfl
    simp_rw [hlam]
    have hite : ∀ d ∈ s.prodPrimes.divisors,
        (if d = 1 then (1 : ℝ) else 0) * s.nu d = if d = 1 then 1 else 0 := fun d _ ↦ by
      split_ifs with hd1
      · subst hd1; simp [s.nu_mult.map_one]
      · simp
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    simp [s.prodPrimes_ne_zero]
  exact ⟨s, hP, hV, hopt, htriv, by rw [htriv]; norm_num⟩

/-! ### Part 2: Brun--Titchmarsh Upper Bound in Arithmetic Progressions -/

/-- **Brun--Titchmarsh upper bound in arithmetic progressions**: for every $\varepsilon > 0$,
there exists $C \ge 2$ such that for all $q \ge 1$, $a \in \mathbb{Z}$, and $x \ge C q$,
$$\pi(x; q, a) \le \frac{(2 + \varepsilon) x}{\varphi(q) \log(x / q)}.$$ -/
theorem brunTitchmarsh_arithmeticProg_upperBound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 2 ≤ C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ) (x : ℝ),
      C * (q : ℝ) ≤ x →
        (Nat.primeCountingMod x q a : ℝ) ≤
          (2 + ε) * x / ((q.totient : ℝ) * Real.log (x / (q : ℝ))) :=
  Nat.primeCountingMod_le_two_add_mul_div

/-! ### Part 3: Twin-Prime Upper Bound and Brun's Convergence Theorem -/

/-- **Selberg twin-prime upper bound**: there exists $C > 0$ such that
$\pi_2(x) \le C x / (\log x)^2$ for all $x \ge 3$. -/
theorem selberg_twinPrimeCount_upperBound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      (Nat.primeShiftCount 2 x : ℝ) ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := Nat.exists_twin_prime_count_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [Nat.primeShiftCount_two_eq_count_isLowerTwinPrime, mul_div_assoc]
  exact hbound x hx

/-- The pair-reciprocal summand for Brun's series: $1 / p + 1 / (p + 2)$ when
`PaperLib.Nat.IsLowerTwinPrime p` holds, and $0$ otherwise. -/
noncomputable def brunTwinPrimeTerm (p : ℕ) : ℝ :=
  if PaperLib.Nat.IsLowerTwinPrime p then (1 : ℝ) / (p : ℝ) + 1 / ((p + 2 : ℕ) : ℝ) else 0

/-- Definitional unfolding of `brunTwinPrimeTerm`. -/
theorem brunTwinPrimeTerm_def (p : ℕ) :
    brunTwinPrimeTerm p =
      if PaperLib.Nat.IsLowerTwinPrime p then
        (1 : ℝ) / (p : ℝ) + 1 / ((p + 2 : ℕ) : ℝ)
      else 0 := by rfl

/-- Vanishing of `brunTwinPrimeTerm` below `3`. -/
@[simp]
theorem brunTwinPrimeTerm_of_lt_three {p : ℕ} (hp : p < 3) : brunTwinPrimeTerm p = 0 := by
  rw [brunTwinPrimeTerm_def]
  split_ifs with h
  · exact absurd h.three_le (not_le_of_gt hp)
  · rfl

/-- At `p = 0`, `brunTwinPrimeTerm` vanishes. -/
theorem brunTwinPrimeTerm_zero : brunTwinPrimeTerm 0 = 0 :=
  brunTwinPrimeTerm_of_lt_three (by norm_num)

/-- Nonnegativity of every term in Brun's twin-prime series. -/
theorem brunTwinPrimeTerm_nonneg (p : ℕ) : 0 ≤ brunTwinPrimeTerm p := by
  rw [brunTwinPrimeTerm_def]
  split_ifs <;> positivity

/-- Positivity characterization of `brunTwinPrimeTerm`. -/
theorem brunTwinPrimeTerm_pos_iff (p : ℕ) :
    0 < brunTwinPrimeTerm p ↔ PaperLib.Nat.IsLowerTwinPrime p := by
  rw [brunTwinPrimeTerm_def]
  split_ifs with hp
  · refine ⟨fun _ ↦ hp, fun _ ↦ ?_⟩
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.prime.pos
    have hp2 : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by exact_mod_cast hp.add_two_prime.pos
    positivity
  · simp only [lt_self_iff_false, false_iff]
    exact hp

/-- Explicit value of `brunTwinPrimeTerm` at $p = 3$. -/
theorem brunTwinPrimeTerm_three : brunTwinPrimeTerm 3 = 1 / 3 + 1 / 5 := by
  simp only [brunTwinPrimeTerm_def, PaperLib.Nat.isLowerTwinPrime_three, ↓reduceIte]
  norm_num

/-- Explicit value of `brunTwinPrimeTerm` at $p = 5$. -/
theorem brunTwinPrimeTerm_five : brunTwinPrimeTerm 5 = 1 / 5 + 1 / 7 := by
  simp only [brunTwinPrimeTerm_def, PaperLib.Nat.isLowerTwinPrime_five, ↓reduceIte]
  norm_num

/-- Explicit value of `brunTwinPrimeTerm` at $p = 11$. -/
theorem brunTwinPrimeTerm_eleven : brunTwinPrimeTerm 11 = 1 / 11 + 1 / 13 := by
  rw [brunTwinPrimeTerm_def]
  split_ifs with h
  · norm_num
  · exfalso; exact h (PaperLib.Nat.isLowerTwinPrime_iff.mpr ⟨by norm_num, by norm_num⟩)

private theorem summable_lowerTwinRecip :
    Summable (fun p : ℕ ↦ if PaperLib.Nat.IsLowerTwinPrime p then (1 : ℝ) / (p : ℝ) else 0) := by
  simpa only [one_div] using Nat.summable_inv_isLowerTwinPrime

private theorem summable_upperTwinShiftRecip :
    Summable (fun p : ℕ ↦
      if PaperLib.Nat.IsLowerTwinPrime p then (1 : ℝ) / ((p + 2 : ℕ) : ℝ) else 0) := by
  refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
    summable_lowerTwinRecip
  split_ifs with hp
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.prime.pos
    exact one_div_le_one_div_of_le hp_pos (by exact_mod_cast Nat.le_add_right p 2)
  · exact le_rfl

/-- **Brun's convergence theorem**: the series of reciprocals of twin-prime pairs
$\sum_{(p, p+2)} (1 / p + 1 / (p + 2))$ converges in $\mathbb{R}$. -/
theorem brunConstant_twinPrimeReciprocal_summable : Summable brunTwinPrimeTerm := by
  have hsum := summable_lowerTwinRecip.add summable_upperTwinShiftRecip
  refine hsum.congr fun p ↦ ?_
  rw [brunTwinPrimeTerm_def]
  split_ifs <;> simp

/-- Brun's twin-prime pair sum $B_{\mathrm{pair}} = \sum_{(p, p+2)} (1 / p + 1 / (p + 2))$,
which counts the prime $5$ twice (once in $(3, 5)$ and once in $(5, 7)$). -/
noncomputable def brunTwinPairSum : ℝ :=
  ∑' p : ℕ, brunTwinPrimeTerm p

/-- Definitional unfolding of `brunTwinPairSum`. -/
theorem brunTwinPairSum_def : brunTwinPairSum = ∑' p : ℕ, brunTwinPrimeTerm p := by rfl

/-- Brun's constant $B_2 = \sum_{p \text{ twin prime}} 1 / p$, summing each twin-prime member
(`PaperLib.Nat.IsTwinPrimeMember p`) once without double-counting $5$. -/
noncomputable def brunMemberConstant : ℝ :=
  ∑' p : ℕ, if PaperLib.Nat.IsTwinPrimeMember p then (1 : ℝ) / (p : ℝ) else 0

/-- Definitional unfolding of `brunMemberConstant`. -/
theorem brunMemberConstant_def :
    brunMemberConstant =
      ∑' p : ℕ, if PaperLib.Nat.IsTwinPrimeMember p then (1 : ℝ) / (p : ℝ) else 0 := by rfl

private theorem summable_upperTwinRecip :
    Summable (fun q : ℕ ↦ if PaperLib.Nat.IsUpperTwinPrime q then (1 : ℝ) / (q : ℝ) else 0) := by
  rw [← summable_nat_add_iff 2]
  simpa only [PaperLib.Nat.isUpperTwinPrime_add_two_iff] using summable_upperTwinShiftRecip

/-- Summability of the reciprocals of distinct twin-prime members. -/
theorem brunMemberReciprocal_summable :
    Summable (fun p : ℕ ↦ if PaperLib.Nat.IsTwinPrimeMember p then (1 : ℝ) / (p : ℝ) else 0) := by
  refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
    (summable_lowerTwinRecip.add summable_upperTwinRecip)
  by_cases hM : PaperLib.Nat.IsTwinPrimeMember p
  · simp only [hM, ↓reduceIte]
    rcases (PaperLib.Nat.isTwinPrimeMember_def p ▸ hM) with hL | hU
    · by_cases hU : PaperLib.Nat.IsUpperTwinPrime p
      · simp only [hL, hU, ↓reduceIte]; linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
      · simp only [hL, hU, ↓reduceIte, add_zero, le_rfl]
    · by_cases hL : PaperLib.Nat.IsLowerTwinPrime p
      · simp only [hL, hU, ↓reduceIte]; linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
      · simp only [hL, hU, ↓reduceIte, zero_add, le_rfl]
  · simp only [hM, ↓reduceIte]; positivity

/-- **Unique prime-triple theorem**: the only prime $p$ for which both $p - 2$ and $p + 2$ are
prime is $p = 5$ (corresponding to $(3, 5, 7)$). -/
theorem eq_five_of_twinPrime_both {p : ℕ} (hp : p.Prime) (hm : (p - 2).Prime)
    (hpl : (p + 2).Prime) : p = 5 := by
  have hm2 : 2 ≤ p - 2 := hm.two_le
  have hp4 : 4 ≤ p := by omega
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq := (hp.dvd_iff_eq (by norm_num)).mp hdvd
    omega
  · have hdvd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (hpl.dvd_iff_eq (by norm_num)).mp hdvd
    omega
  · have hdvd : 3 ∣ p - 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (hm.dvd_iff_eq (by norm_num)).mp hdvd
    omega

/-- Exact double-counting identity relating the twin-pair reciprocal sum to Brun's constant:
$B_{\mathrm{pair}} = B_2 + 1 / 5$. -/
theorem brunTwinPairSum_eq_brunMemberConstant_add_fifth :
    brunTwinPairSum = brunMemberConstant + 1 / 5 := by
  let fL : ℕ → ℝ := fun p ↦ if PaperLib.Nat.IsLowerTwinPrime p then (1 : ℝ) / (p : ℝ) else 0
  let fUS : ℕ → ℝ := fun p ↦
    if PaperLib.Nat.IsLowerTwinPrime p then (1 : ℝ) / ((p + 2 : ℕ) : ℝ) else 0
  let fU : ℕ → ℝ := fun q ↦ if PaperLib.Nat.IsUpperTwinPrime q then (1 : ℝ) / (q : ℝ) else 0
  let fM : ℕ → ℝ := fun p ↦ if PaperLib.Nat.IsTwinPrimeMember p then (1 : ℝ) / (p : ℝ) else 0
  let f5 : ℕ → ℝ := fun p ↦ if p = 5 then (1 : ℝ) / 5 else 0
  have hpair_split : brunTwinPairSum = (∑' p, fL p) + ∑' p, fUS p := by
    rw [brunTwinPairSum_def, ← summable_lowerTwinRecip.tsum_add summable_upperTwinShiftRecip]
    refine tsum_congr fun p ↦ ?_
    rw [brunTwinPrimeTerm_def]
    split_ifs <;> simp
  have hshift_eq : ∑' p, fUS p = ∑' q, fU q := by
    have htsum_add := summable_upperTwinRecip.sum_add_tsum_nat_add 2
    have h01 : ∑ i ∈ Finset.range 2, fU i = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [fU]
      simp only [PaperLib.Nat.isUpperTwinPrime_iff]
      norm_num
    have hfn : (fun p ↦ fU (p + 2)) = fUS := by
      funext p
      dsimp only [fU, fUS]
      simp only [PaperLib.Nat.isUpperTwinPrime_add_two_iff]
    rw [h01, zero_add, hfn] at htsum_add
    exact htsum_add
  have hpt : ∀ p : ℕ, fL p + fU p = fM p + f5 p := fun p ↦ by
    dsimp only [fL, fU, fM, f5]
    by_cases h1 : PaperLib.Nat.IsLowerTwinPrime p
    · by_cases h2 : PaperLib.Nat.IsUpperTwinPrime p
      · have hp5 : p = 5 := eq_five_of_twinPrime_both h1.prime h2.sub_two_prime h1.add_two_prime
        subst hp5
        simp only [h1, h2, PaperLib.Nat.isTwinPrimeMember_five, ↓reduceIte]
        norm_num
      · have hne5 : p ≠ 5 := fun h5 ↦ by subst h5; exact h2 PaperLib.Nat.isUpperTwinPrime_five
        simp only [h1, h2, h1.isTwinPrimeMember, hne5, ↓reduceIte, add_zero]
    · by_cases h2 : PaperLib.Nat.IsUpperTwinPrime p
      · have hne5 : p ≠ 5 := fun h5 ↦ by subst h5; exact h1 PaperLib.Nat.isLowerTwinPrime_five
        simp only [h1, h2, h2.isTwinPrimeMember, hne5, ↓reduceIte, zero_add, add_zero]
      · have hnotM : ¬ PaperLib.Nat.IsTwinPrimeMember p := by
          rw [PaperLib.Nat.isTwinPrimeMember_def]; tauto
        have hne5 : p ≠ 5 := fun h5 ↦ by subst h5; exact h1 PaperLib.Nat.isLowerTwinPrime_five
        simp only [h1, h2, hnotM, hne5, ↓reduceIte, add_zero]
  have hf5_sum : Summable f5 := summable_of_ne_finset_zero (s := {5}) fun p hp ↦ by
    dsimp only [f5]
    have hne : p ≠ 5 := by simpa using hp
    simp only [hne, ↓reduceIte]
  have hf5_val : ∑' p, f5 p = 1 / 5 := by
    rw [tsum_eq_single 5 (fun p hp ↦ by dsimp only [f5]; simp only [hp, ↓reduceIte])]
    dsimp only [f5]
    simp only [↓reduceIte]
  rw [hpair_split, hshift_eq, ← summable_lowerTwinRecip.tsum_add summable_upperTwinRecip,
    tsum_congr hpt, brunMemberReciprocal_summable.tsum_add hf5_sum, brunMemberConstant_def,
    hf5_val]

/-- Quantitative lower bound $B_2 > 1$, witnessed by the first five twin-prime pairs
$(3, 5), (5, 7), (11, 13), (17, 19), (29, 31)$. -/
theorem one_lt_brunMemberConstant : 1 < brunMemberConstant := by
  let fM : ℕ → ℝ := fun p ↦ if PaperLib.Nat.IsTwinPrimeMember p then (1 : ℝ) / (p : ℝ) else 0
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 29, 31}
  have hle : ∑ p ∈ S, fM p ≤ brunMemberConstant := by
    rw [brunMemberConstant_def]
    exact brunMemberReciprocal_summable.sum_le_tsum S (fun p _ ↦ by
      dsimp only [fM]; split_ifs <;> positivity)
  have hf : ∀ p ∈ S, fM p = (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    dsimp only [fM]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [PaperLib.Nat.isTwinPrimeMember_iff] <;>
      split_ifs with h <;> first | rfl | (exfalso; exact h (by decide))
  have hval : 1 < ∑ p ∈ S, fM p := by
    rw [Finset.sum_congr rfl hf]
    norm_num [S]
  linarith only [hle, hval]

/-- Quantitative lower bound $B_{\mathrm{pair}} > 1$. -/
theorem one_lt_brunTwinPairSum : 1 < brunTwinPairSum := by
  rw [brunTwinPairSum_eq_brunMemberConstant_add_fifth]
  linarith only [one_lt_brunMemberConstant]

/-- **Quantitative dyadic tail bound for Brun's series**: there exists $C > 0$ such that for
every $N \ge 3$,
$$\sum_{p \ge N} \mathrm{brunTwinPrimeTerm}(p) \le \frac{C}{\log N}.$$ -/
theorem brunTwinPrime_tail_upperBound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      (∑' p : ℕ, if N ≤ p then brunTwinPrimeTerm p else 0) ≤ C / Real.log (N : ℝ) := by
  obtain ⟨C₀, hC₀, hcount⟩ := selberg_twinPrimeCount_upperBound
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  refine ⟨8 * C₀ / Real.log 2, by positivity, fun N hN ↦ ?_⟩
  let g : ℕ → ℝ := fun p ↦ if N ≤ p then brunTwinPrimeTerm p else 0
  have hg_nn : ∀ p : ℕ, 0 ≤ g p := fun p ↦ by
    dsimp only [g]; split_ifs
    · exact brunTwinPrimeTerm_nonneg p
    · exact le_rfl
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le hg_nn (fun p ↦ by
      dsimp only [g]; split_ifs
      · exact le_rfl
      · exact brunTwinPrimeTerm_nonneg p) brunConstant_twinPrimeReciprocal_summable
  let m : ℕ := Nat.log 2 N
  have hm_ge : 1 ≤ m :=
    (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by norm_num; omega)
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * (m : ℝ) * Real.log 2 := by
    have hlt_real : (N : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hN_lt
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hlt_real.le
    have h2 : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith only [hm_r]
    calc Real.log (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := h2 ▸ h1
      _ ≤ 2 * (m : ℝ) * Real.log 2 := by nlinarith only [hm1, hlog2]
  have hblock : ∀ k : ℕ,
      ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)), g p ≤
        4 * C₀ / (Real.log 2) ^ 2 *
          (((m + k : ℕ) : ℝ)⁻¹ - ((m + (k + 1) : ℕ) : ℝ)⁻¹) := fun k ↦ by
    let S := (Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1))).filter PaperLib.Nat.IsLowerTwinPrime
    have hsum_le :
        ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)), g p ≤
          ∑ p ∈ S, (2 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      dsimp only [g]
      split_ifs with hNp hpr hpr
      · rw [brunTwinPrimeTerm_def]
        split_ifs
        · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.prime.pos
          have hle : (p : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right p 2
          have h1 : (1 : ℝ) / ((p + 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
            one_div_le_one_div_of_le hp_pos hle
          have h2 : (1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
          linarith only [h1, h2]
      · rw [brunTwinPrimeTerm_def]
        split_ifs
        exact le_rfl
      · positivity
      · exact le_rfl
    have hterm : ∑ p ∈ S, (2 : ℝ) / (p : ℝ) ≤
        (S.card : ℝ) * (2 / ((2 ^ (m + k) : ℕ) : ℝ)) := by
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hp_ge : ((2 ^ (m + k) : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have h2pos : (0 : ℝ) < ((2 ^ (m + k) : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_left (by norm_num) h2pos hp_ge
    have hcard : (S.card : ℝ) ≤
        C₀ * ((2 ^ (m + k + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (m + k + 1) : ℕ) : ℝ)) ^ 2 := by
      have hsubS : S ⊆ (Finset.Icc 1 ⌊((2 ^ (m + k + 1) : ℕ) : ℝ)⌋₊).filter
          fun p : ℕ ↦ p.Prime ∧ (p + 2).Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
        have hlt : p < 2 ^ (m + k + 1) := (Finset.mem_Ico.mp hpI).2
        have h1p : 1 ≤ p := hpr.prime.one_le
        have hfl : ⌊((2 ^ (m + k + 1) : ℕ) : ℝ)⌋₊ = 2 ^ (m + k + 1) := Nat.floor_natCast _
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h1p, by omega⟩, PaperLib.Nat.isLowerTwinPrime_iff.mp hpr⟩
      have hS_le : S.card ≤ Nat.primeShiftCount 2 ((2 ^ (m + k + 1) : ℕ) : ℝ) := by
        rw [Nat.primeShiftCount_def]
        exact Finset.card_le_card hsubS
      refine (Nat.cast_le.mpr hS_le).trans (hcount _ ?_)
      have h4 : 4 ≤ 2 ^ (m + k + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + k + 1) := Nat.pow_le_pow_right two_pos (by omega)
      exact_mod_cast (by omega : 3 ≤ 2 ^ (m + k + 1))
    have hlog_eq : Real.log ((2 ^ (m + k + 1) : ℕ) : ℝ) =
        ((m + k + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow_ratio :
        ((2 ^ (m + k + 1) : ℕ) : ℝ) * (2 / ((2 ^ (m + k) : ℕ) : ℝ)) = 4 := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      have hne : ((2 : ℝ) ^ (m + k)) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have htele : (1 : ℝ) / ((m + k + 1 : ℕ) : ℝ) ^ 2 ≤
        ((m + k : ℕ) : ℝ)⁻¹ - ((m + (k + 1) : ℕ) : ℝ)⁻¹ := by
      have ha : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
      have hb : (0 : ℝ) < ((m + (k + 1) : ℕ) : ℝ) := by positivity
      rw [inv_sub_inv ha.ne' hb.ne',
        show ((m + (k + 1) : ℕ) : ℝ) - ((m + k : ℕ) : ℝ) = 1 by push_cast; ring]
      exact one_div_le_one_div_of_le (mul_pos ha hb) (by push_cast; nlinarith)
    calc ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)), g p
        ≤ ∑ p ∈ S, (2 : ℝ) / (p : ℝ) := hsum_le
      _ ≤ (S.card : ℝ) * (2 / ((2 ^ (m + k) : ℕ) : ℝ)) := hterm
      _ ≤ (C₀ * ((2 ^ (m + k + 1) : ℕ) : ℝ) /
            (Real.log ((2 ^ (m + k + 1) : ℕ) : ℝ)) ^ 2) *
            (2 / ((2 ^ (m + k) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * C₀ / (Real.log 2) ^ 2 * (1 / ((m + k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hlog_eq, mul_pow]
          calc (C₀ * ((2 ^ (m + k + 1) : ℕ) : ℝ) /
                (((m + k + 1 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2)) *
                (2 / ((2 ^ (m + k) : ℕ) : ℝ))
              = C₀ / (((m + k + 1 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2) *
                  (((2 ^ (m + k + 1) : ℕ) : ℝ) * (2 / ((2 ^ (m + k) : ℕ) : ℝ))) := by ring
            _ = C₀ / (((m + k + 1 : ℕ) : ℝ) ^ 2 * (Real.log 2) ^ 2) * 4 := by rw [hpow_ratio]
            _ = 4 * C₀ / (Real.log 2) ^ 2 * (1 / ((m + k + 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ 4 * C₀ / (Real.log 2) ^ 2 *
            (((m + k : ℕ) : ℝ)⁻¹ - ((m + (k + 1) : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
  refine hg_sum.tsum_le_of_sum_range_le (fun M ↦ ?_)
  have hcover : (Finset.range M).filter (fun p : ℕ ↦ N ≤ p) ⊆
      (Finset.range M).biUnion (fun k ↦ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpM, hNp⟩
    rw [Finset.mem_range] at hpM
    have hlog_ge : m ≤ Nat.log 2 p := Nat.log_mono_right hNp
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p - m, ?_, ?_⟩
    · have hlt : Nat.log 2 p - m < M := by
        have h1 : Nat.log 2 p < p := Nat.log_lt_self 2 (by omega)
        omega
      exact Finset.mem_range.mpr hlt
    · rw [Finset.mem_Ico, Nat.add_sub_cancel' hlog_ge]
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two p⟩
  have hbi_le : ∀ T : Finset ℕ,
      ∑ p ∈ T.biUnion (fun k ↦ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1))), g p ≤
        ∑ k ∈ T, ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)), g p := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k T hk ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hk]
      have hu := Finset.sum_union_inter (s₁ := Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)))
        (s₂ := T.biUnion (fun k ↦ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)))) (f := g)
      have hint_nn : 0 ≤ ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)) ∩
          T.biUnion (fun k ↦ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1))), g p :=
        Finset.sum_nonneg fun p _ ↦ hg_nn p
      linarith only [hu, hint_nn, ih]
  have hsum_eq : ∑ p ∈ Finset.range M, g p =
      ∑ p ∈ (Finset.range M).filter (fun p : ℕ ↦ N ≤ p), g p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [g]
    split_ifs <;> rfl
  have htele_sum :
      ∑ k ∈ Finset.range M, ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)), g p ≤
        4 * C₀ / (Real.log 2) ^ 2 * ((m : ℝ)⁻¹) := by
    refine (Finset.sum_le_sum fun k _ ↦ hblock k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ ↦ ((m + k : ℕ) : ℝ)⁻¹) M]
    have hnn : (0 : ℝ) ≤ ((m + M : ℕ) : ℝ)⁻¹ := by positivity
    have hsub : ((m + 0 : ℕ) : ℝ)⁻¹ - ((m + M : ℕ) : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := by
      simp only [add_zero]; linarith only [hnn]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  have hm_inv_le : (m : ℝ)⁻¹ ≤ 2 * Real.log 2 / Real.log (N : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge
    rw [inv_eq_one_div, div_le_div_iff₀ hm_pos hlogN_pos]
    linarith only [hlogN_le]
  calc ∑ p ∈ Finset.range M, g p
      = ∑ p ∈ (Finset.range M).filter (fun p : ℕ ↦ N ≤ p), g p := hsum_eq
    _ ≤ ∑ p ∈ (Finset.range M).biUnion
          (fun k ↦ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1))), g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ ↦ hg_nn p
    _ ≤ ∑ k ∈ Finset.range M, ∑ p ∈ Finset.Ico (2 ^ (m + k)) (2 ^ (m + k + 1)), g p :=
        hbi_le (Finset.range M)
    _ ≤ 4 * C₀ / (Real.log 2) ^ 2 * (m : ℝ)⁻¹ := htele_sum
    _ ≤ 4 * C₀ / (Real.log 2) ^ 2 * (2 * Real.log 2 / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_inv_le (by positivity)
    _ = 8 * C₀ / Real.log 2 / Real.log (N : ℝ) := by
        field_simp [hlog2.ne', hlogN_pos.ne']
        ring

end PaperLib.NumberTheory.SelbergStieltjesApery
