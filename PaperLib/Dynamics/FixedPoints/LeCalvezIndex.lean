module

public import PaperLib.Dynamics.FixedPoints.DoldCongruence
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Le Calvez's Surface Fixed-Point Index Sequence, Zeta Polynomial, and Dold Congruences

This module formalizes Patrice Le Calvez's two-step periodic local fixed-point index sequence
$i_{q, r}(n) = 1 - r q$ ($q \mid n$) and $1$ ($q \nmid n$) governing isolated fixed points of
orientation-preserving surface homeomorphisms (`Dynamics.leCalvezIndexSeq`,
`Dynamics.IsLeCalvezSurfaceIndexSeq`), its formal logarithmic generating series in
$\mathbb{Q}⟦X⟧$ (`Dynamics.leCalvezLogSeries`), its rational zeta numerator polynomial
$P_{q, m}(X) = \left(\sum_{j=0}^{q-1} X^j\right)(1 - X^q)^m \in \mathbb{Q}[X]$ of exact degree
$(m + 1) q - 1$ (`Dynamics.leCalvezPoly`, `Dynamics.one_sub_X_mul_leCalvezPoly`,
`Dynamics.natDegree_leCalvezPoly`), the formal logarithmic-derivative ODE and formal exponential
identity $\exp(L_{q, m+1}(X)) = P_{q, m}(X)$ in $\mathbb{Q}⟦X⟧$
(`PowerSeries.derivative_coe_leCalvezPoly`, `PowerSeries.subst_exp_leCalvezLogSeries`), and its
explicit Dold exponent decomposition and Dold congruences (`Dynamics.leCalvezDoldExponents`,
`Dynamics.divisorLinearSum_leCalvezDoldExponents`, `Dynamics.isDoldCongruent_leCalvezIndexSeq`,
`Dynamics.IsLeCalvezSurfaceIndexSeq.isDoldCongruent`).

## Main declarations

- `Dynamics.leCalvezIndexSeq`, `Dynamics.leCalvezLogSeries`, `Dynamics.leCalvezPoly`,
  `Dynamics.leCalvezDoldExponents`, `Dynamics.IsLeCalvezSurfaceIndexSeq`: Le Calvez surface index
  sequence, formal logarithmic series, rational zeta polynomial, and Dold exponent sequence.
- `Dynamics.one_sub_X_mul_leCalvezPoly`, `Dynamics.natDegree_leCalvezPoly`,
  `PowerSeries.derivative_coe_leCalvezPoly`, `PowerSeries.subst_exp_leCalvezLogSeries`:
  cyclotomic-type factorization $(1 - X) P_{q, m}(X) = (1 - X^q)^{m+1}$, exact degree
  $(m + 1) q - 1$, formal ODE, and formal exponential identity $\exp(L_{q, m+1}) = P_{q, m}$.
- `Dynamics.divisorLinearSum_leCalvezDoldExponents`, `Dynamics.isDoldCongruent_leCalvezIndexSeq`,
  `Dynamics.IsLeCalvezSurfaceIndexSeq.isDoldCongruent`: divisor-sum decomposition and Dold
  congruences.
-/

@[expose] public section

namespace Dynamics

open PowerSeries

section LeCalvezIndex

/-- Le Calvez's surface fixed-point index sequence:
$i_{q, r}(n) = 1 - r q$ if $q \mid n$ and $1$ if $q \nmid n$. -/
def leCalvezIndexSeq (q : ℕ) (r : ℤ) (n : ℕ) : ℤ := if q ∣ n then 1 - r * (q : ℤ) else 1

/-- Definitional equality for `Dynamics.leCalvezIndexSeq`. -/
theorem leCalvezIndexSeq_def (q : ℕ) (r : ℤ) :
    leCalvezIndexSeq q r = fun n ↦ if q ∣ n then 1 - r * (q : ℤ) else 1 := rfl

/-- Pointwise evaluation formula for `Dynamics.leCalvezIndexSeq`. -/
@[grind =]
theorem leCalvezIndexSeq_apply (q : ℕ) (r : ℤ) (n : ℕ) :
    leCalvezIndexSeq q r n = if q ∣ n then 1 - r * (q : ℤ) else 1 := rfl

/-- Evaluation of `leCalvezIndexSeq` when $q \mid n$. -/
@[simp, grind =]
theorem leCalvezIndexSeq_of_dvd {q n : ℕ} (r : ℤ) (h : q ∣ n) :
    leCalvezIndexSeq q r n = 1 - r * (q : ℤ) := ite_eq_left h

/-- Evaluation of `leCalvezIndexSeq` when $q \nmid n$. -/
@[simp, grind =]
theorem leCalvezIndexSeq_of_not_dvd {q n : ℕ} (r : ℤ) (h : ¬ q ∣ n) :
    leCalvezIndexSeq q r n = 1 := ite_eq_right h

/-- When $r = 0$, `leCalvezIndexSeq q 0 n = 1` for all $n$. -/
@[simp, grind =]
theorem leCalvezIndexSeq_zero_right (q n : ℕ) : leCalvezIndexSeq q 0 n = 1 := by
  simp [leCalvezIndexSeq_apply]

/-- When $q = 1$ and $r = 2$, `leCalvezIndexSeq 1 2 n = -1` for all $n$. -/
theorem leCalvezIndexSeq_one_two (n : ℕ) : leCalvezIndexSeq 1 2 n = -1 := by simp

/-- The formal logarithmic generating series $\sum_{n \ge 1} \frac{i_{q,r}(n)}{n} X^n \in
\mathbb{Q}⟦X⟧$ of `leCalvezIndexSeq q r`. -/
noncomputable def leCalvezLogSeries (q : ℕ) (r : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (leCalvezIndexSeq q r n : ℚ) / (n : ℚ)

/-- Definitional equality for `Dynamics.leCalvezLogSeries`. -/
theorem leCalvezLogSeries_def (q : ℕ) (r : ℤ) :
    leCalvezLogSeries q r =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (leCalvezIndexSeq q r n : ℚ) / (n : ℚ) := rfl

/-- Degree-$n$ coefficient of `leCalvezLogSeries q r`. -/
@[simp, grind =]
theorem _root_.PowerSeries.coeff_leCalvezLogSeries (q : ℕ) (r : ℤ) (n : ℕ) :
    PowerSeries.coeff n (leCalvezLogSeries q r) =
      if n = 0 then 0 else (leCalvezIndexSeq q r n : ℚ) / (n : ℚ) := by
  simp [leCalvezLogSeries_def]

/-- The constant coefficient of `leCalvezLogSeries q r` is $0$. -/
@[simp, grind =]
theorem constantCoeff_leCalvezLogSeries (q : ℕ) (r : ℤ) :
    PowerSeries.constantCoeff (leCalvezLogSeries q r) = 0 := by simp [leCalvezLogSeries_def]

/-- For a positive integer $r = m + 1$, the rational zeta numerator polynomial
$P_{q, m}(X) = \left(\sum_{j=0}^{q-1} X^j\right)(1 - X^q)^m \in \mathbb{Q}[X]$. -/
noncomputable def leCalvezPoly (q m : ℕ) : Polynomial ℚ :=
  (∑ j ∈ Finset.range q, Polynomial.X ^ j) * (1 - Polynomial.X ^ q) ^ m

/-- Definitional equality for `Dynamics.leCalvezPoly`. -/
theorem leCalvezPoly_def (q m : ℕ) :
    leCalvezPoly q m = (∑ j ∈ Finset.range q, Polynomial.X ^ j) * (1 - Polynomial.X ^ q) ^ m := rfl

/-- Algebraic factorization `(1 - X) * leCalvezPoly q m = (1 - X ^ q) ^ (m + 1)` in $\mathbb{Q}[X]$.
-/
theorem one_sub_X_mul_leCalvezPoly (q m : ℕ) :
    (1 - Polynomial.X : Polynomial ℚ) * leCalvezPoly q m =
      (1 - Polynomial.X ^ q) ^ (m + 1) := by
  have hgeom : (1 - Polynomial.X : Polynomial ℚ) * (∑ j ∈ Finset.range q, Polynomial.X ^ j) =
      1 - Polynomial.X ^ q := by
    simpa [sub_eq_neg_add] using mul_neg_geom_sum (Polynomial.X : Polynomial ℚ) q
  rw [leCalvezPoly_def, ← mul_assoc, hgeom, pow_succ']

/-- Degree upper bound: for $q \ne 0$, `(leCalvezPoly q m).natDegree ≤ (m + 1) * q - 1`. -/
theorem natDegree_leCalvezPoly_le {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (leCalvezPoly q m).natDegree ≤ (m + 1) * q - 1 := by
  rw [leCalvezPoly_def]; refine Polynomial.natDegree_mul_le.trans ?_
  have hsum : (∑ j ∈ Finset.range q, (Polynomial.X : Polynomial ℚ) ^ j).natDegree ≤ q - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    dsimp only [Function.comp_apply]; rw [Polynomial.natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  have hpow : ((1 - (Polynomial.X : Polynomial ℚ) ^ q) ^ m).natDegree ≤ m * q := by
    refine Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left m ?_)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
  calc (∑ j ∈ Finset.range q, (Polynomial.X : Polynomial ℚ) ^ j).natDegree +
        ((1 - (Polynomial.X : Polynomial ℚ) ^ q) ^ m).natDegree
      ≤ (q - 1) + m * q := Nat.add_le_add hsum hpow
    _ = (m + 1) * q - 1 := by rw [Nat.succ_mul, Nat.add_comm (m * q) q, Nat.sub_add_comm hq1]

/-- Exact degree of `leCalvezPoly q m`: for $q \ne 0$, `(leCalvezPoly q m).natDegree` equals
$(m + 1) q - 1$. -/
@[simp, grind =]
theorem natDegree_leCalvezPoly {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (leCalvezPoly q m).natDegree = (m + 1) * q - 1 := by
  have hle := natDegree_leCalvezPoly_le hq m
  have hdeg1 : (1 - (Polynomial.X : Polynomial ℚ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdegq : (1 - (Polynomial.X : Polynomial ℚ) ^ q).natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;> simp [Nat.pos_of_ne_zero hq]
  have hpow : ((1 - (Polynomial.X : Polynomial ℚ) ^ q) ^ (m + 1)).natDegree = (m + 1) * q := by
    rw [Polynomial.natDegree_pow, hdegq]
  have hmul : (m + 1) * q ≤ 1 + (leCalvezPoly q m).natDegree := by
    rw [← hpow, ← one_sub_X_mul_leCalvezPoly]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right hdeg1 _)
  omega

/-- Logarithmic-derivative differential equation in $\mathbb{Q}⟦X⟧$: for $q \ne 0$,
$\frac{\mathrm{d}}{\mathrm{d}X} P_{q, m} =
P_{q, m} \cdot \frac{\mathrm{d}}{\mathrm{d}X} L_{q, m+1}$. -/
theorem _root_.PowerSeries.derivative_coe_leCalvezPoly {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    d⁄dX (leCalvezPoly q m : PowerSeries ℚ) =
      (leCalvezPoly q m : PowerSeries ℚ) * d⁄dX (leCalvezLogSeries q (m + 1)) := by
  have hdvd : (mk fun n ↦ if q ∣ n + 1 then (1 : ℚ) else 0) * (1 - X ^ q) = X ^ (q - 1) := by
    ext n; rw [mul_sub, mul_one, mul_comm _ (X ^ q), map_sub, coeff_X_pow_mul', coeff_mk,
      coeff_X_pow]
    by_cases hqn : q ≤ n
    · rw [ite_eq_left hqn, coeff_mk, ite_eq_right (by omega : ¬ n = q - 1)]
      have hd : q ∣ n + 1 ↔ q ∣ n - q + 1 := by
        rw [show n + 1 = (n - q + 1) + q by omega]; exact Nat.dvd_add_self_right
      by_cases h : q ∣ n + 1 <;> simp [h, hd.mp, mt hd.mpr]
    · rw [ite_eq_right hqn]
      by_cases heq : n = q - 1
      · subst heq; simp [show q - 1 + 1 = q by omega]
      · have hnd : ¬ q ∣ n + 1 := fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
        simp [heq, hnd]
  have hL : d⁄dX (leCalvezLogSeries q (m + 1)) * (1 - X) * (1 - X ^ q) =
      (1 - X ^ q) - C ((((m + 1 : ℤ) * q : ℤ) : ℚ)) * (1 - X) * X ^ (q - 1) := by
    have hd : d⁄dX (leCalvezLogSeries q (m + 1)) = mk 1 -
        C ((((m + 1 : ℤ) * q : ℤ) : ℚ)) * mk fun n ↦ if q ∣ n + 1 then (1 : ℚ) else 0 := by
      ext n
      rw [coeff_derivative, coeff_leCalvezLogSeries, ite_eq_right (Nat.succ_ne_zero n)]
      have hn0 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [Nat.cast_succ, div_mul_cancel₀ _ hn0, map_sub, coeff_mk, Pi.one_apply, coeff_C_mul,
        coeff_mk, leCalvezIndexSeq_apply]
      by_cases h : q ∣ n + 1 <;> simp [h]
    calc d⁄dX (leCalvezLogSeries q (m + 1)) * (1 - X) * (1 - X ^ q)
        = mk 1 * (1 - X) * (1 - X ^ q) - C ((((m + 1 : ℤ) * q : ℤ) : ℚ)) * (1 - X) *
            ((mk fun n ↦ if q ∣ n + 1 then (1 : ℚ) else 0) * (1 - X ^ q)) := by rw [hd]; ring
      _ = (1 - X ^ q) - C ((((m + 1 : ℤ) * q : ℤ) : ℚ)) * (1 - X) * X ^ (q - 1) := by
          rw [mk_one_mul_one_sub_eq_one, one_mul, hdvd]
  let P : PowerSeries ℚ := leCalvezPoly q m
  have hpoly : (1 - X : PowerSeries ℚ) * P = (1 - X ^ q) ^ (m + 1) := by
    simpa [P, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow] using
      congrArg (fun p : Polynomial ℚ ↦ (p : PowerSeries ℚ)) (one_sub_X_mul_leCalvezPoly q m)
  have hd_both := congrArg (d⁄dX) hpoly
  rw [Derivation.leibniz, derivative_pow, map_sub, derivative_one, derivative_X, zero_sub,
    map_sub, derivative_one, derivative_pow, derivative_X, mul_one, zero_sub,
    Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul] at hd_both
  refine ((isUnit_iff_constantCoeff.mpr (by simp)).pow 2 : IsUnit ((1 - X : PowerSeries ℚ) ^ 2)
    ).mul_left_cancel ?_
  have hcast : C ((((m + 1 : ℤ) * (q : ℤ) : ℤ) : ℚ)) =
      ((m + 1 : ℕ) : PowerSeries ℚ) * (q : PowerSeries ℚ) := by simp
  calc (1 - X : PowerSeries ℚ) ^ 2 * d⁄dX P
      = (1 - X) * ((1 - X) * d⁄dX P + P * -1) + (1 - X) * P := by ring
    _ = (1 - X) * (↑(m + 1) * (1 - X ^ q) ^ m * -(↑q * X ^ (q - 1))) + (1 - X ^ q) ^ (m + 1) := by
          rw [hd_both, hpoly]
    _ = (1 - X ^ q) ^ m *
          ((1 - X ^ q) - C ((((m + 1 : ℤ) * q : ℤ) : ℚ)) * (1 - X) * X ^ (q - 1)) := by
          rw [hcast, pow_succ]; ring
    _ = (1 - X ^ q) ^ m * (d⁄dX (leCalvezLogSeries q (m + 1)) * (1 - X) * (1 - X ^ q)) := by
          rw [← hL]
    _ = (1 - X ^ q) ^ (m + 1) * (1 - X) * d⁄dX (leCalvezLogSeries q (m + 1)) := by
          rw [pow_succ]; ring
    _ = (1 - X : PowerSeries ℚ) ^ 2 * (P * d⁄dX (leCalvezLogSeries q (m + 1))) := by
          rw [← hpoly]; ring

/-- Exponential-polynomial identity: for $q \ne 0$ and $r = m + 1$, substituting
`leCalvezLogSeries q (m + 1)` into `PowerSeries.exp ℚ` yields `(leCalvezPoly q m : PowerSeries ℚ)`.
-/
theorem _root_.PowerSeries.subst_exp_leCalvezLogSeries {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (exp ℚ).subst (leCalvezLogSeries q (m + 1)) = (leCalvezPoly q m : PowerSeries ℚ) := by
  let L := leCalvezLogSeries q (m + 1)
  let P : PowerSeries ℚ := leCalvezPoly q m
  let E : PowerSeries ℚ := (exp ℚ).subst L
  have hL0 : constantCoeff L = 0 := constantCoeff_leCalvezLogSeries q (m + 1)
  have hsub : HasSubst L := HasSubst.of_constantCoeff_zero' hL0
  have hE0 : constantCoeff E = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hL0, constantCoeff_exp, map_one]
  have hP0 : constantCoeff P = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) (show (1 - X : PowerSeries ℚ) * P =
      (1 - X ^ q) ^ (m + 1) by
        simpa [P, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow] using
          congrArg (fun p : Polynomial ℚ ↦ (p : PowerSeries ℚ)) (one_sub_X_mul_leCalvezPoly q m))
    simpa [hq] using h
  let u : (PowerSeries ℚ)ˣ := (isUnit_iff_constantCoeff.mpr (hE0 ▸ isUnit_one)).unit
  have hu : (u : PowerSeries ℚ) = E := IsUnit.unit_spec _
  have hu_inv0 : constantCoeff (↑u⁻¹ : PowerSeries ℚ) = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) u.mul_inv
    rw [map_mul, hu, hE0, one_mul, map_one] at h; exact h
  have hdE : d⁄dX (u : PowerSeries ℚ) = E * d⁄dX L := by
    rw [hu, derivative_subst hsub, derivative_exp]
  have hkey : P * (↑u⁻¹ : PowerSeries ℚ) = 1 := by
    refine derivative.ext ?_ (by simp [hP0, hu_inv0])
    rw [Derivation.leibniz, derivative_one, derivative_inv, hdE,
      show d⁄dX P = P * d⁄dX L from derivative_coe_leCalvezPoly hq m, smul_eq_mul, smul_eq_mul]
    calc P * (-(↑u⁻¹ : PowerSeries ℚ) ^ 2 * (E * d⁄dX L)) + ↑u⁻¹ * (P * d⁄dX L)
        = P * ↑u⁻¹ * (1 - (u : PowerSeries ℚ) * ↑u⁻¹) * d⁄dX L := by rw [hu]; ring
      _ = 0 := by rw [u.mul_inv, sub_self, mul_zero, zero_mul]
  calc E = (P * ↑u⁻¹) * (u : PowerSeries ℚ) := by rw [hkey, one_mul, hu]
    _ = P := by rw [mul_assoc, u.inv_mul, mul_one]

/-- Explicit Dold exponents $a_{q, r}(k) = \delta_{k, 1} - r \delta_{k, q}$ for `leCalvezIndexSeq`.
-/
def leCalvezDoldExponents (q : ℕ) (r : ℤ) (k : ℕ) : ℤ :=
  (if k = 1 then 1 else 0) + (if k = q then -r else 0)

/-- Definitional equality for `Dynamics.leCalvezDoldExponents`. -/
theorem leCalvezDoldExponents_def (q : ℕ) (r : ℤ) :
    leCalvezDoldExponents q r = fun k ↦
      (if k = 1 then 1 else 0) + (if k = q then -r else 0) := rfl

/-- Pointwise evaluation formula for `Dynamics.leCalvezDoldExponents`. -/
@[grind =]
theorem leCalvezDoldExponents_apply (q : ℕ) (r : ℤ) (k : ℕ) :
    leCalvezDoldExponents q r k =
      (if k = 1 then 1 else 0) + (if k = q then -r else 0) := rfl

/-- At $k = 0$, `leCalvezDoldExponents q r 0` equals $-r$ if $q = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem leCalvezDoldExponents_zero (q : ℕ) (r : ℤ) :
    leCalvezDoldExponents q r 0 = if 0 = q then -r else 0 := by
  simp [leCalvezDoldExponents_apply]

/-- Predicate characterizing sequences $i : \mathbb{N} \to \mathbb{Z}$ of Le Calvez surface
fixed-point index form for some integer period $q \ge 1$ and multiplicity $r \in \mathbb{Z}$. -/
def IsLeCalvezSurfaceIndexSeq (i : ℕ → ℤ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ r : ℤ, ∀ n > 0, i n = leCalvezIndexSeq q r n

/-- Definitional equality for `Dynamics.IsLeCalvezSurfaceIndexSeq`. -/
theorem isLeCalvezSurfaceIndexSeq_def (i : ℕ → ℤ) :
    IsLeCalvezSurfaceIndexSeq i =
      (∃ q : ℕ, 0 < q ∧ ∃ r : ℤ, ∀ n > 0, i n = leCalvezIndexSeq q r n) := rfl

/-- Characterization of `Dynamics.IsLeCalvezSurfaceIndexSeq` via period $q > 0$ and multiplicity
$r \in \mathbb{Z}$. -/
@[simp, grind =]
theorem isLeCalvezSurfaceIndexSeq_iff (i : ℕ → ℤ) :
    IsLeCalvezSurfaceIndexSeq i ↔
      ∃ q : ℕ, 0 < q ∧ ∃ r : ℤ, ∀ n > 0, i n = leCalvezIndexSeq q r n := Iff.rfl

/-- For every $q \in \mathbb{N}$, $r \in \mathbb{Z}$, and $n \ge 1$, the weighted divisor sum of
`leCalvezDoldExponents q r` equals `leCalvezIndexSeq q r n`. -/
theorem divisorLinearSum_leCalvezDoldExponents (q : ℕ) (r : ℤ) {n : ℕ} (hn : 0 < n) :
    divisorLinearSum (leCalvezDoldExponents q r) n = leCalvezIndexSeq q r n := by
  simp only [divisorLinearSum_apply, leCalvezDoldExponents_apply, leCalvezIndexSeq_apply]
  have hsplit :
      (∑ d ∈ n.divisors, (d : ℤ) * ((if d = 1 then 1 else 0) + (if d = q then -r else 0))) =
      (if 1 ∈ n.divisors then (1 : ℤ) else 0) +
      (if q ∈ n.divisors then (q : ℤ) * (-r) else 0) := by
    have hfun : ∀ d ∈ n.divisors,
        (d : ℤ) * ((if d = 1 then 1 else 0) + (if d = q then -r else 0)) =
        (if d = 1 then (1 : ℤ) else 0) + (if d = q then (q : ℤ) * (-r) else 0) := by
      intro d _; rw [mul_add]; congr 1
      · split_ifs with h1 <;> simp [h1]
      · split_ifs with hqd <;> simp [hqd]
    rw [Finset.sum_congr rfl hfun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [hsplit, ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩)]
  by_cases hdvd : q ∣ n
  · rw [ite_eq_left (Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩), ite_eq_left hdvd]; ring
  · rw [ite_eq_right (fun h ↦ hdvd (Nat.mem_divisors.mp h).1), ite_eq_right hdvd, add_zero]

/-- For every $q \ge 1$ and $r \in \mathbb{Z}$, `leCalvezIndexSeq q r` satisfies Dold's
congruences. -/
theorem isDoldCongruent_leCalvezIndexSeq {q : ℕ} (hq : 0 < q) (r : ℤ) :
    IsDoldCongruent (leCalvezIndexSeq q r) := by
  have ha0 : leCalvezDoldExponents q r 0 = 0 := by simp [hq.ne]
  rw [isDoldCongruent_iff_existsUnique_doldExponents]
  refine ⟨leCalvezDoldExponents q r,
    ⟨ha0, fun n hn ↦ divisorLinearSum_leCalvezDoldExponents q r hn⟩, fun a ⟨ha0', han⟩ ↦ ?_⟩
  refine divisorLinearSum_injective ha0' ha0 fun n hn ↦ ?_
  rw [han n hn, divisorLinearSum_leCalvezDoldExponents q r hn]

/-- Every sequence satisfying `IsLeCalvezSurfaceIndexSeq` satisfies Dold's congruences. -/
theorem IsLeCalvezSurfaceIndexSeq.isDoldCongruent {i : ℕ → ℤ} (hi : IsLeCalvezSurfaceIndexSeq i) :
    IsDoldCongruent i := by
  rcases hi with ⟨q, hq, r, hr⟩; intro n hn
  have hmoeb : moebiusDivisorSum i n = moebiusDivisorSum (leCalvezIndexSeq q r) n := by
    rw [moebiusDivisorSum_apply, moebiusDivisorSum_apply]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [hr x.2 (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx))]
  rw [hmoeb]; exact isDoldCongruent_leCalvezIndexSeq hq r n hn

/-- Satisfiability witness: `leCalvezIndexSeq 2 3` satisfies Dold's congruences. -/
theorem isDoldCongruent_leCalvez_two_three : IsDoldCongruent (leCalvezIndexSeq 2 3) :=
  isDoldCongruent_leCalvezIndexSeq (by decide) 3

/-- Satisfiability witness: `leCalvezIndexSeq 2 3` satisfies `IsLeCalvezSurfaceIndexSeq`. -/
theorem isLeCalvezSurfaceIndexSeq_two_three : IsLeCalvezSurfaceIndexSeq (leCalvezIndexSeq 2 3) :=
  ⟨2, by decide, 3, fun _ _ ↦ rfl⟩

/-- Non-tautology witness: $n \mapsto \delta_{n, 2}$ is not a Le Calvez surface index sequence. -/
theorem not_isLeCalvezSurfaceIndexSeq_zero_one :
    ¬ IsLeCalvezSurfaceIndexSeq (fun n : ℕ ↦ if n = 2 then (1 : ℤ) else 0) :=
  fun h ↦ not_isDoldCongruent_zero_one_seq h.isDoldCongruent

end LeCalvezIndex

end Dynamics
