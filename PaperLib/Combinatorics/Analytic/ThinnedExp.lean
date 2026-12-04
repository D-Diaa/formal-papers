/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Analytic.Pringsheim

import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# Thinned Exponential Series and Reciprocal Positivity

This module formalizes *thinned exponential series*
$$F_{A, B}(X) = 1 - \sum_{a \in A} \frac{X^a}{a!} + \sum_{b \in B} \frac{X^b}{b!}$$
over arbitrary commutative $\mathbb{Q}$-algebras $R$, general coefficientwise positivity and
monotonicity criteria for multiplicative unit inverses `PowerSeries.invOfUnit` over partially
ordered commutative rings, and the canonical open reciprocal-positivity conjecture of Engbers,
Galvin, and Smyth together with its reduction to the extremal initial-gap family $(A_m, B_m)$ and
explicit positive and negative boundary witnesses. All theorems are proved unconditionally under
standard Lean axioms; the conjecture itself is stated purely as a `Prop` definition.

## Main definitions

- `PowerSeries.thinnedExp`: thinned exponential generating series over arbitrary commutative
  $\mathbb{Q}$-algebras (`PowerSeries.thinnedExp_def`, `PowerSeries.thinnedExp_eq_egf`).
- `Combinatorics.thinnedExpExtremalOdd`, `Combinatorics.thinnedExpExtremalEven`: extremal
  initial-gap index sets $(A_m, B_m)$ at parameter $m \ge 1$.
- `Combinatorics.ThinnedExpReciprocalConjecture`: canonical open statement of the
  Engbers--Galvin--Smyth initial-gap sufficiency conjecture.

## Main results

- `PowerSeries.constantCoeff_thinnedExp`, `PowerSeries.coeff_thinnedExp_zero`,
  `PowerSeries.coeff_thinnedExp_succ`, `PowerSeries.coeff_thinnedExp_of_disjoint`,
  `PowerSeries.thinnedExp_congr`, `PowerSeries.map_thinnedExp`,
  `PowerSeries.thinnedExp_odds_evens_eq_exp_neg`: coefficient API, ring-homomorphism
  functoriality, and specialization $F_{\mathcal{O}, \mathcal{E}}(X) = \exp(-X)$.
- `PowerSeries.hasNonnegCoeffs_invOfUnit_one_sub`, `PowerSeries.hasNonnegCoeffs_invOfUnit_sub`,
  `PowerSeries.hasNonnegCoeffs_invOfUnit_of_mul_eq_one_sub`,
  `PowerSeries.hasNonnegCoeffs_thinnedExp_sub_thinnedExp`,
  `PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_of_sub_eq`: Neumann quasi-inverse positivity,
  monotone subtraction closure, auxiliary-multiplier positivity, and monotone thinning comparison
  for unit reciprocals.
- `PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real`,
  `Combinatorics.thinnedExpReciprocalConjecture_iff_real`,
  `Combinatorics.thinnedExpReciprocalConjecture_iff_reduced`: rational--real scalar invariance and
  extremal $(A_m, B_m)$ reduction for `Combinatorics.ThinnedExpReciprocalConjecture`.
- `PowerSeries.exists_hasNonnegCoeffs_invOfUnit_thinnedExp`,
  `PowerSeries.exists_not_hasNonnegCoeffs_invOfUnit_thinnedExp`: positive ($A = \{1\}, B =
  \emptyset$) and negative ($A = \{1\}, B = \{2\}$, where $[X^4] F_{\{1\}, \{2\}}^{-1} = -1/4 < 0$)
  boundary witnesses.

## References

* J. Engbers, D. Galvin, and C. Smyth, *Restricted Stirling and Lah number matrices and their
  inverses*, J. Combin. Theory Ser. A **161** (2019), 271–298; see also J. Engbers, D. Galvin, and
  C. Smyth, *Reciprocals of thinned exponential series*, Electron. J. Combin. **31**(1) (2024),
  Paper P1.48.

## Tags

formal power series, exponential generating series, thinned exponential, reciprocal positivity
-/

public section

namespace PowerSeries

/-! ### Thinned Exponential Series and Basic Coefficient Algebra -/

section ThinnedExp

/-- The *thinned exponential series*
`1 - ∑_{a ∈ A, a ≥ 1} X^a / a! + ∑_{b ∈ B, b ≥ 1} X^b / b!`
over a commutative `ℚ`-algebra `R`, defined as the exponential generating series of the signed
indicator sequence assigning `1` at `0` and `(if n ∈ A then -1 else 0) + (if n ∈ B then 1 else 0)`
at every `n ≥ 1`. -/
@[expose]
noncomputable def thinnedExp (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ) :
    PowerSeries R := by
  classical
  exact egf fun n ↦
    if n = 0 then 1 else (if n ∈ A then (-1 : R) else 0) + (if n ∈ B then 1 else 0)

/-- Definitional unfolding of `PowerSeries.thinnedExp`. -/
theorem thinnedExp_def (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ) :
    thinnedExp R A B = by
      classical
      exact egf fun n ↦
        if n = 0 then 1 else (if n ∈ A then (-1 : R) else 0) + (if n ∈ B then 1 else 0) :=
  rfl

/-- Unfolding of `PowerSeries.thinnedExp` under arbitrary `[DecidablePred]` instances on `A` and
`B`. -/
theorem thinnedExp_eq_egf (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    thinnedExp R A B =
      egf fun n ↦
        if n = 0 then 1 else (if n ∈ A then (-1 : R) else 0) + (if n ∈ B then 1 else 0) := by
  unfold thinnedExp
  congr 1
  ext n
  split_ifs <;> rfl

/-- The constant coefficient of `thinnedExp R A B` is `1`. -/
@[simp, grind =]
theorem constantCoeff_thinnedExp (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ) :
    constantCoeff (thinnedExp R A B) = 1 := by
  classical
  rw [thinnedExp_eq_egf, constantCoeff_egf]
  simp

/-- The degree-`0` coefficient of `thinnedExp R A B` is `1`. -/
@[simp, grind =]
theorem coeff_thinnedExp_zero (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ) :
    coeff 0 (thinnedExp R A B) = 1 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_thinnedExp]

/-- Positive-degree coefficient formula for `thinnedExp R A B`. -/
theorem coeff_thinnedExp_succ (R : Type*) [CommRing R] [Algebra ℚ R] (A B : Set ℕ) (n : ℕ) :
    coeff (n + 1) (thinnedExp R A B) = by
      classical
      exact algebraMap ℚ R (1 / (n + 1).factorial) *
        ((if n + 1 ∈ A then (-1 : R) else 0) + (if n + 1 ∈ B then 1 else 0)) := by
  rw [thinnedExp_def]
  classical
  rw [coeff_egf, ite_eq_right (Nat.succ_ne_zero n)]

/-- When `A` and `B` are disjoint, the `n`-th coefficient (`n ≥ 1`) of `thinnedExp R A B` is
`-1 / n!` if `n ∈ A`, `1 / n!` if `n ∈ B`, and `0` otherwise. -/
theorem coeff_thinnedExp_of_disjoint (R : Type*) [CommRing R] [Algebra ℚ R] {A B : Set ℕ}
    (hAB : Disjoint A B) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (thinnedExp R A B) = by
      classical
      exact if n ∈ A then -algebraMap ℚ R (1 / n.factorial)
        else if n ∈ B then algebraMap ℚ R (1 / n.factorial)
        else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coeff_thinnedExp_succ]
  classical
  by_cases hA : k + 1 ∈ A
  · have hB : k + 1 ∉ B := Set.disjoint_left.mp hAB hA
    simp [hA, hB]
  · by_cases hB : k + 1 ∈ B <;> simp [hA, hB]

/-- `thinnedExp R A B` depends only on membership of positive natural numbers `n ≥ 1` in `A` and
`B`. -/
theorem thinnedExp_congr (R : Type*) [CommRing R] [Algebra ℚ R] {A A' B B' : Set ℕ}
    (hA : ∀ n, 1 ≤ n → (n ∈ A ↔ n ∈ A')) (hB : ∀ n, 1 ≤ n → (n ∈ B ↔ n ∈ B')) :
    thinnedExp R A B = thinnedExp R A' B' := by
  ext (_ | n)
  · simp
  · rw [coeff_thinnedExp_succ, coeff_thinnedExp_succ]
    classical
    have hAn := hA (n + 1) (Nat.succ_pos n)
    have hBn := hB (n + 1) (Nat.succ_pos n)
    congr 1
    by_cases h1 : n + 1 ∈ A <;> by_cases h2 : n + 1 ∈ B
    · rw [ite_eq_left h1, ite_eq_left (hAn.mp h1), ite_eq_left h2, ite_eq_left (hBn.mp h2)]
    · rw [ite_eq_left h1, ite_eq_left (hAn.mp h1), ite_eq_right h2,
        ite_eq_right (mt hBn.mpr h2)]
    · rw [ite_eq_right h1, ite_eq_right (mt hAn.mpr h1), ite_eq_left h2,
        ite_eq_left (hBn.mp h2)]
    · rw [ite_eq_right h1, ite_eq_right (mt hAn.mpr h1), ite_eq_right h2,
        ite_eq_right (mt hBn.mpr h2)]

private lemma map_algebraMap_rat {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R →+* S) (q : ℚ) :
    φ (algebraMap ℚ R q) = algebraMap ℚ S q := by
  have hcomp : φ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  exact RingHom.congr_fun hcomp q

/-- Any ring homomorphism between commutative `ℚ`-algebras carries `thinnedExp R A B` to
`thinnedExp S A B`. -/
@[simp]
theorem map_thinnedExp {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (A B : Set ℕ) :
    (thinnedExp R A B).map φ = thinnedExp S A B := by
  ext (_ | n)
  · simp
  · rw [coeff_map, coeff_thinnedExp_succ, coeff_thinnedExp_succ, map_mul, map_algebraMap_rat]
    congr 1
    classical
    rw [map_add]
    split_ifs <;> simp

/-- When `A` is the set of odd natural numbers and `B` is the set of positive even natural numbers,
`thinnedExp R A B` coincides with `evalNegHom (exp R) = exp(-X)`. -/
theorem thinnedExp_odds_evens_eq_exp_neg (R : Type*) [CommRing R] [Algebra ℚ R] :
    thinnedExp R {a : ℕ | Odd a} {b : ℕ | Even b ∧ 0 < b} = evalNegHom (exp R) := by
  ext (_ | n)
  · simp [evalNegHom]
  · rw [coeff_thinnedExp_succ, evalNegHom, coeff_rescale, coeff_exp]
    classical
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · have hnotodd : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hev
      have hB : n + 1 ∈ {b : ℕ | Even b ∧ 0 < b} := ⟨hev, Nat.succ_pos n⟩
      have hA : n + 1 ∉ {a : ℕ | Odd a} := hnotodd
      rw [ite_eq_right hA, ite_eq_left hB, hev.neg_one_pow, one_mul, zero_add, mul_one]
    · have hnotev : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
      have hA : n + 1 ∈ {a : ℕ | Odd a} := hodd
      have hB : n + 1 ∉ {b : ℕ | Even b ∧ 0 < b} := fun h ↦ hnotev h.1
      rw [ite_eq_left hA, ite_eq_right hB, hodd.neg_one_pow, add_zero, mul_neg_one, neg_one_mul]

end ThinnedExp

/-! ### Unit-Inverse Positivity and Monotone Thinning Lemmas -/

private lemma eq_invOfUnit_one_of_mul_eq_one {S : Type*} [CommRing S] {f u : S⟦X⟧}
    (hf : constantCoeff f = 1) (hmul : f * u = 1) : invOfUnit f 1 = u := by
  have hf' : constantCoeff f = ((1 : Sˣ) : S) := by simpa using hf
  calc
    invOfUnit f 1 = invOfUnit f 1 * (f * u) := by rw [hmul, mul_one]
    _ = (invOfUnit f 1 * f) * u := (mul_assoc _ _ _).symm
    _ = u := by rw [invOfUnit_mul f 1 hf', one_mul]

section UnitInvPositivity

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- **Quasi-inverse positivity**: over an ordered commutative ring `R`, if `constantCoeff g = 0`
and `g` has nonnegative coefficients, then `invOfUnit (1 - g) 1` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_invOfUnit_one_sub {g : R⟦X⟧} (hg0 : constantCoeff g = 0)
    (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (invOfUnit (1 - g) 1) := by
  rw [hasNonnegCoeffs_iff]
  let u : R⟦X⟧ := invOfUnit (1 - g) 1
  have hcc : constantCoeff (1 - g) = ((1 : Rˣ) : R) := by simp [hg0]
  have hrec : u = 1 + g * u := by
    have hmul : (1 - g) * u = 1 := mul_invOfUnit (1 - g) 1 hcc
    linear_combination hmul
  intro n
  change 0 ≤ coeff n u
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [coeff_zero_eq_constantCoeff]
      change 0 ≤ constantCoeff (invOfUnit (1 - g) 1)
      rw [constantCoeff_invOfUnit, inv_one, Units.val_one]
      exact zero_le_one
    · have hstep : coeff (m + 1) u = coeff (m + 1) (g * u) := by
        conv_lhs => rw [hrec]
        rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add]
      rw [hstep, coeff_mul]
      refine Finset.sum_nonneg fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.eq_zero_or_pos ij.1 with hi0 | _
      · rw [hi0, coeff_zero_eq_constantCoeff, hg0, zero_mul]
      · exact mul_nonneg (hg.coeff_nonneg ij.1) (ih ij.2 (by omega))

/-- **Monotone subtraction closure for unit reciprocals**: if `constantCoeff f = 1`,
`constantCoeff g = 0`, and both `invOfUnit f 1` and `g` have nonnegative coefficients, then
`invOfUnit (f - g) 1` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_invOfUnit_sub {f g : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hg0 : constantCoeff g = 0) (hfinv : HasNonnegCoeffs (invOfUnit f 1))
    (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (invOfUnit (f - g) 1) := by
  let u : R⟦X⟧ := invOfUnit f 1
  have hf_unit : constantCoeff f = ((1 : Rˣ) : R) := by simpa using hf0
  have hfu : f * u = 1 := mul_invOfUnit f 1 hf_unit
  have hug_cc : constantCoeff (u * g) = 0 := by
    rw [map_mul, constantCoeff_invOfUnit, hg0, mul_zero]
  have hug_nn : HasNonnegCoeffs (u * g) := instHasNonnegCoeffsMul u g
  have hq_nn : HasNonnegCoeffs (invOfUnit (1 - u * g) 1) :=
    hasNonnegCoeffs_invOfUnit_one_sub hug_cc hug_nn
  have hfg_cc : constantCoeff (f - g) = 1 := by rw [map_sub, hf0, hg0, sub_zero]
  have hq_cc : constantCoeff (1 - u * g) = ((1 : Rˣ) : R) := by simp [hug_cc]
  have hmul : (f - g) * (u * invOfUnit (1 - u * g) 1) = 1 := by
    calc
      (f - g) * (u * invOfUnit (1 - u * g) 1)
          = ((f - g) * u) * invOfUnit (1 - u * g) 1 := (mul_assoc _ _ _).symm
      _ = (1 - u * g) * invOfUnit (1 - u * g) 1 := by
          rw [sub_mul, hfu, mul_comm g u]
      _ = 1 := mul_invOfUnit (1 - u * g) 1 hq_cc
  rw [eq_invOfUnit_one_of_mul_eq_one hfg_cc hmul]
  exact instHasNonnegCoeffsMul u (invOfUnit (1 - u * g) 1)

/-- **Auxiliary-multiplier criterion for reciprocal positivity**: if `constantCoeff f = 1`,
`constantCoeff p = 0`, both `g` and `p` have nonnegative coefficients, and `f * g = 1 - p`, then
`invOfUnit f 1` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_invOfUnit_of_mul_eq_one_sub {f g p : R⟦X⟧} (hf0 : constantCoeff f = 1)
    (hp0 : constantCoeff p = 0) (hg : HasNonnegCoeffs g) (hp : HasNonnegCoeffs p)
    (hmul : f * g = 1 - p) : HasNonnegCoeffs (invOfUnit f 1) := by
  have hp_inv : HasNonnegCoeffs (invOfUnit (1 - p) 1) := hasNonnegCoeffs_invOfUnit_one_sub hp0 hp
  have hp_cc : constantCoeff (1 - p) = ((1 : Rˣ) : R) := by simp [hp0]
  have hprod : f * (g * invOfUnit (1 - p) 1) = 1 := by
    rw [← mul_assoc, hmul, mul_invOfUnit (1 - p) 1 hp_cc]
  rw [eq_invOfUnit_one_of_mul_eq_one hf0 hprod]
  exact @instHasNonnegCoeffsMul R _ _ _ g (invOfUnit (1 - p) 1) hg hp_inv

end UnitInvPositivity

section ThinnedExpMonotone

/-- If `A' ⊆ A` and `B ⊆ B'`, then the difference `thinnedExp R A' B' - thinnedExp R A B` has
nonnegative coefficients over any partially ordered commutative `ℚ`-algebra `R` in which
nonnegative rationals map to nonnegative elements. -/
theorem hasNonnegCoeffs_thinnedExp_sub_thinnedExp {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [Algebra ℚ R] (hQ : ∀ q : ℚ, 0 ≤ q → 0 ≤ algebraMap ℚ R q)
    {A B A' B' : Set ℕ} (hA : A' ⊆ A) (hB : B ⊆ B') :
    HasNonnegCoeffs (thinnedExp R A' B' - thinnedExp R A B) := by
  classical
  rw [hasNonnegCoeffs_iff]
  rintro (_ | n)
  · simp
  · rw [map_sub, coeff_thinnedExp_succ, coeff_thinnedExp_succ, ← mul_sub]
    refine mul_nonneg (hQ _ (by positivity)) ?_
    have hodd_diff : 0 ≤ (if n + 1 ∈ A' then (-1 : R) else 0) -
        (if n + 1 ∈ A then (-1 : R) else 0) := by
      by_cases h1 : n + 1 ∈ A'
      · have h2 : n + 1 ∈ A := hA h1
        simp [h1, h2]
      · by_cases h2 : n + 1 ∈ A <;> simp [h1, h2, zero_le_one]
    have heven_diff : 0 ≤ (if n + 1 ∈ B' then (1 : R) else 0) -
        (if n + 1 ∈ B then (1 : R) else 0) := by
      by_cases h1 : n + 1 ∈ B
      · have h2 : n + 1 ∈ B' := hB h1
        simp [h1, h2]
      · by_cases h2 : n + 1 ∈ B' <;> simp [h1, h2, zero_le_one]
    have hrearrange :
        ((if n + 1 ∈ A' then (-1 : R) else 0) + (if n + 1 ∈ B' then 1 else 0)) -
          ((if n + 1 ∈ A then (-1 : R) else 0) + (if n + 1 ∈ B then 1 else 0)) =
        ((if n + 1 ∈ A' then (-1 : R) else 0) - (if n + 1 ∈ A then (-1 : R) else 0)) +
          ((if n + 1 ∈ B' then (1 : R) else 0) - (if n + 1 ∈ B then (1 : R) else 0)) := by
      ring
    rw [hrearrange]
    exact add_nonneg hodd_diff heven_diff

/-- **Monotone thinning comparison for `thinnedExp`**: over any partially ordered commutative
`ℚ`-algebra `R` in which nonnegative rationals map to nonnegative elements, if `A' ⊆ A`, `B ⊆ B'`,
and `invOfUnit (thinnedExp R A' B') 1` has nonnegative coefficients, then
`invOfUnit (thinnedExp R A B) 1` also has nonnegative coefficients. -/
theorem hasNonnegCoeffs_invOfUnit_thinnedExp_of_sub_eq {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [Algebra ℚ R] (hQ : ∀ q : ℚ, 0 ≤ q → 0 ≤ algebraMap ℚ R q)
    {A B A' B' : Set ℕ} (hA : A' ⊆ A) (hB : B ⊆ B')
    (hinv : HasNonnegCoeffs (invOfUnit (thinnedExp R A' B') 1)) :
    HasNonnegCoeffs (invOfUnit (thinnedExp R A B) 1) := by
  let g : R⟦X⟧ := thinnedExp R A' B' - thinnedExp R A B
  have hsub : thinnedExp R A B = thinnedExp R A' B' - g := (sub_sub_cancel _ _).symm
  have hg0 : constantCoeff g = 0 := by simp [g]
  have hg_nn : HasNonnegCoeffs g := hasNonnegCoeffs_thinnedExp_sub_thinnedExp hQ hA hB
  rw [hsub]
  exact hasNonnegCoeffs_invOfUnit_sub (constantCoeff_thinnedExp R A' B') hg0 hinv hg_nn

/-- Scalar invariance between `ℚ` and `ℝ`: `invOfUnit (thinnedExp ℚ A B) 1` has nonnegative
coefficients if and only if `invOfUnit (thinnedExp ℝ A B) 1` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real (A B : Set ℕ) :
    HasNonnegCoeffs (invOfUnit (thinnedExp ℚ A B) 1) ↔
      HasNonnegCoeffs (invOfUnit (thinnedExp ℝ A B) 1) := by
  have hmap : (invOfUnit (thinnedExp ℚ A B) 1).map (algebraMap ℚ ℝ) =
      invOfUnit (thinnedExp ℝ A B) 1 := by
    rw [map_invOfUnit_ringHom, map_thinnedExp, map_one]
  rw [← hmap, hasNonnegCoeffs_iff, hasNonnegCoeffs_iff]
  refine forall_congr' fun n ↦ ?_
  rw [coeff_map]
  exact Rat.cast_nonneg.symm

end ThinnedExpMonotone

/-! ### Positive and Negative Boundary Witnesses -/

section Witnesses

/-- Explicit closed form `thinnedExp R {1} ∅ = 1 - X` over any commutative `ℚ`-algebra `R`. -/
theorem thinnedExp_singleton_one_empty (R : Type*) [CommRing R] [Algebra ℚ R] :
    thinnedExp R {1} ∅ = 1 - X := by
  classical
  ext (_ | _ | n)
  · simp
  · rw [coeff_thinnedExp_succ]
    simp
  · rw [coeff_thinnedExp_succ, map_sub, coeff_one, coeff_X]
    simp

/-- The reciprocal of `thinnedExp ℚ {1} ∅ = 1 - X` has nonnegative rational coefficients. -/
theorem hasNonnegCoeffs_invOfUnit_thinnedExp_singleton_one_empty :
    HasNonnegCoeffs (invOfUnit (thinnedExp ℚ {1} ∅) 1) := by
  rw [thinnedExp_singleton_one_empty]
  exact hasNonnegCoeffs_invOfUnit_one_sub constantCoeff_X inferInstance

/-- Positive intended-domain witness: there exist `A ⊆ {odd}` and `B ⊆ {positive even}` with
`1 ∈ A` for which `invOfUnit (thinnedExp ℚ A B) 1` has nonnegative coefficients. -/
theorem exists_hasNonnegCoeffs_invOfUnit_thinnedExp :
    ∃ A B : Set ℕ, (∀ a ∈ A, Odd a) ∧ (∀ b ∈ B, Even b ∧ 0 < b) ∧ 1 ∈ A ∧
      HasNonnegCoeffs (invOfUnit (thinnedExp ℚ A B) 1) :=
  ⟨{1}, ∅, fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact odd_one,
    fun _ hb ↦ hb.elim, Set.mem_singleton 1,
    hasNonnegCoeffs_invOfUnit_thinnedExp_singleton_one_empty⟩

private lemma thinnedExp_one_two_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    thinnedExp R {1} {2} = 1 - X + C (algebraMap ℚ R (1 / 2)) * X ^ 2 := by
  classical
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · rw [coeff_thinnedExp_succ, map_add, map_sub, coeff_one, coeff_one_X, coeff_C_mul_X_pow]
    simp
  · rw [coeff_thinnedExp_succ, map_add, map_sub, coeff_one, coeff_X, coeff_C_mul_X_pow]
    simp [Nat.factorial_two]
  · rw [coeff_thinnedExp_succ, map_add, map_sub, coeff_one, coeff_X, coeff_C_mul_X_pow]
    have h2 : n + 3 ≠ 2 := by omega
    simp [h2]

/-- For `A = {1}` and `B = {2}`, the degree-`4` coefficient of `invOfUnit (thinnedExp ℚ {1} {2}) 1`
is `-1 / 4`. -/
theorem coeff_four_invOfUnit_thinnedExp_one_two :
    coeff 4 (invOfUnit (thinnedExp ℚ {1} {2}) 1) = -1 / 4 := by
  let F : ℚ⟦X⟧ := thinnedExp ℚ {1} {2}
  let U : ℚ⟦X⟧ := invOfUnit F 1
  let Q : ℚ⟦X⟧ := 1 + X + C (1 / 2 : ℚ) * X ^ 2
  have hF : F = 1 - X + C (1 / 2 : ℚ) * X ^ 2 := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using thinnedExp_one_two_eq ℚ
  have hQF : Q * F = 1 + C (1 / 4 : ℚ) * X ^ 4 := by
    rw [hF]
    have hC2 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = (C (1 / 4 : ℚ) : ℚ⟦X⟧) := by
      rw [← map_mul]; norm_num
    calc
      (1 + X + C (1 / 2 : ℚ) * X ^ 2) * (1 - X + C (1 / 2 : ℚ) * X ^ 2)
          = 1 + (2 * C (1 / 2 : ℚ) - 1) * X ^ 2 +
              (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * X ^ 4 := by ring
      _ = 1 + C (1 / 4 : ℚ) * X ^ 4 := by
          have h2 : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) - 1 = 0 := by
            have hcast : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
            rw [hcast, ← map_mul]; norm_num
          rw [h2, zero_mul, add_zero, hC2]
  have hFU : F * U = 1 := mul_invOfUnit F 1 (by simp [F])
  have hQU : (1 + C (1 / 4 : ℚ) * X ^ 4) * U = Q := by
    rw [← hQF, mul_assoc, hFU, mul_one]
  have hc4 := congrArg (coeff 4) hQU
  have hQ4 : coeff 4 Q = 0 := by simp [Q, coeff_X]
  have hlhs : coeff 4 ((1 + C (1 / 4 : ℚ) * X ^ 4) * U) = coeff 4 U + 1 / 4 := by
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
    have hU0 : constantCoeff U = 1 := by simp [U]
    rw [hU0]; ring
  rw [hlhs, hQ4] at hc4
  change coeff 4 U = -1 / 4
  linarith

/-- For `A = {1}` and `B = {2}`, `invOfUnit (thinnedExp ℚ {1} {2}) 1` does not have nonnegative
coefficients because its degree-`4` coefficient is `-1 / 4 < 0`. -/
theorem not_hasNonnegCoeffs_invOfUnit_thinnedExp_one_two :
    ¬ HasNonnegCoeffs (invOfUnit (thinnedExp ℚ {1} {2}) 1) := by
  rw [hasNonnegCoeffs_iff]
  intro h
  have h4 := h 4
  rw [coeff_four_invOfUnit_thinnedExp_one_two] at h4
  norm_num at h4

/-- Negative hypothesis-sharpness witness: there exist `A ⊆ {odd}` and `B ⊆ {positive even}` with
`1 ∈ A` (having first missing positive integer `3 = 2 * 1 + 1`, odd rather than even) for which
`invOfUnit (thinnedExp ℚ A B) 1` does not have nonnegative coefficients. -/
theorem exists_not_hasNonnegCoeffs_invOfUnit_thinnedExp :
    ∃ A B : Set ℕ, (∀ a ∈ A, Odd a) ∧ (∀ b ∈ B, Even b ∧ 0 < b) ∧ 1 ∈ A ∧
      ¬ HasNonnegCoeffs (invOfUnit (thinnedExp ℚ A B) 1) :=
  ⟨{1}, {2}, fun _ ha ↦ by rw [Set.mem_singleton_iff.mp ha]; exact odd_one,
    fun _ hb ↦ by rw [Set.mem_singleton_iff.mp hb]; exact ⟨even_two, Nat.two_pos⟩,
    Set.mem_singleton 1, not_hasNonnegCoeffs_invOfUnit_thinnedExp_one_two⟩

end Witnesses

end PowerSeries

namespace Combinatorics

/-! ### The Engbers–Galvin–Smyth Thinned-Exponential Reciprocal Conjecture -/

/-- Extremal odd index set `A_m = {a ∈ ℕ | Odd a ∧ a < 2 * m} = {1, 3, ..., 2m - 1}` for the
initial-gap reduction at parameter `m`. -/
@[expose]
def thinnedExpExtremalOdd (m : ℕ) : Set ℕ :=
  {a : ℕ | Odd a ∧ a < 2 * m}

/-- Unfolding identity for `Combinatorics.thinnedExpExtremalOdd`. -/
theorem thinnedExpExtremalOdd_def (m : ℕ) :
    thinnedExpExtremalOdd m = {a : ℕ | Odd a ∧ a < 2 * m} :=
  rfl

/-- Membership characterization for `Combinatorics.thinnedExpExtremalOdd`. -/
@[simp, grind =]
theorem mem_thinnedExpExtremalOdd {m a : ℕ} :
    a ∈ thinnedExpExtremalOdd m ↔ Odd a ∧ a < 2 * m :=
  Iff.rfl

/-- Extremal positive-even index set `B_m = {b ∈ ℕ | Even b ∧ 0 < b ∧ b ≠ 2 * m}` for the
initial-gap reduction at parameter `m`. -/
@[expose]
def thinnedExpExtremalEven (m : ℕ) : Set ℕ :=
  {b : ℕ | Even b ∧ 0 < b ∧ b ≠ 2 * m}

/-- Unfolding identity for `Combinatorics.thinnedExpExtremalEven`. -/
theorem thinnedExpExtremalEven_def (m : ℕ) :
    thinnedExpExtremalEven m = {b : ℕ | Even b ∧ 0 < b ∧ b ≠ 2 * m} :=
  rfl

/-- Membership characterization for `Combinatorics.thinnedExpExtremalEven`. -/
@[simp, grind =]
theorem mem_thinnedExpExtremalEven {m b : ℕ} :
    b ∈ thinnedExpExtremalEven m ↔ Even b ∧ 0 < b ∧ b ≠ 2 * m :=
  Iff.rfl

/-- **Thinned-exponential reciprocal positivity conjecture** (John Engbers, David Galvin, and
Cliff Smyth, *J. Combin. Theory Ser. A* 161 (2019), 271–298; *Electron. J. Combin.* 31(1) (2024),
Paper P1.48): for every subset `A` of odd natural numbers and every subset `B`
of positive even natural numbers with `1 ∈ A`, if the smallest positive integer missing from
`A ∪ B` is even (`2 * m` for some `m ≥ 1`), then the formal power series reciprocal
`PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1` has all nonnegative coefficients. -/
@[expose]
def ThinnedExpReciprocalConjecture : Prop :=
  ∀ (A B : Set ℕ) (m : ℕ),
    (∀ a ∈ A, Odd a) →
    (∀ b ∈ B, Even b ∧ 0 < b) →
    1 ∈ A →
    1 ≤ m →
    (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) →
    2 * m ∉ A ∪ B →
    PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1)

/-- Definitional unfolding of `Combinatorics.ThinnedExpReciprocalConjecture`. -/
theorem thinnedExpReciprocalConjecture_def :
    ThinnedExpReciprocalConjecture ↔
      ∀ (A B : Set ℕ) (m : ℕ),
        (∀ a ∈ A, Odd a) →
        (∀ b ∈ B, Even b ∧ 0 < b) →
        1 ∈ A →
        1 ≤ m →
        (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) →
        2 * m ∉ A ∪ B →
        PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℚ A B) 1) :=
  Iff.rfl

/-- Real-coefficient characterization of `Combinatorics.ThinnedExpReciprocalConjecture`: replacing
`ℚ` by `ℝ` yields an equivalent proposition. -/
theorem thinnedExpReciprocalConjecture_iff_real :
    ThinnedExpReciprocalConjecture ↔
      ∀ (A B : Set ℕ) (m : ℕ),
        (∀ a ∈ A, Odd a) →
        (∀ b ∈ B, Even b ∧ 0 < b) →
        1 ∈ A →
        1 ≤ m →
        (∀ k, 1 ≤ k → k < 2 * m → k ∈ A ∪ B) →
        2 * m ∉ A ∪ B →
        PowerSeries.HasNonnegCoeffs (PowerSeries.invOfUnit (PowerSeries.thinnedExp ℝ A B) 1) := by
  rw [thinnedExpReciprocalConjecture_def]
  refine forall₃_congr fun A B m ↦ ?_
  simp only [PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_rat_iff_real]

/-- Extremal reduction of `Combinatorics.ThinnedExpReciprocalConjecture`: the general conjecture
holds if and only if
`invOfUnit (thinnedExp ℚ (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m)) 1` has nonnegative
coefficients for every `m ≥ 1`. -/
theorem thinnedExpReciprocalConjecture_iff_reduced :
    ThinnedExpReciprocalConjecture ↔
      ∀ m : ℕ, 1 ≤ m →
        PowerSeries.HasNonnegCoeffs
          (PowerSeries.invOfUnit
            (PowerSeries.thinnedExp ℚ (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m)) 1) := by
  rw [thinnedExpReciprocalConjecture_def]
  constructor
  · intro h m hm
    refine h (thinnedExpExtremalOdd m) (thinnedExpExtremalEven m) m
      (fun a ha ↦ ha.1) (fun b hb ↦ ⟨hb.1, hb.2.1⟩) ⟨odd_one, by omega⟩ hm
      (fun k hk1 hklt ↦ ?_) ?_
    · rcases Nat.even_or_odd k with hev | hodd
      · exact Or.inr ⟨hev, by omega, by omega⟩
      · exact Or.inl ⟨hodd, hklt⟩
    · rintro (⟨hodd, _⟩ | ⟨_, _, hne⟩)
      · exact Nat.not_odd_iff_even.mpr (even_two_mul m) hodd
      · exact hne rfl
  · intro hred A B m hA hB h1A hm hinit hmiss
    clear hA h1A
    have hA_sub : thinnedExpExtremalOdd m ⊆ A := by
      intro a ⟨hodd, halt⟩
      have ha1 : 1 ≤ a := hodd.pos
      rcases hinit a ha1 halt with haA | haB
      · exact haA
      · exact (Nat.not_even_iff_odd.mpr hodd (hB a haB).1).elim
    have hB_sub : B ⊆ thinnedExpExtremalEven m := by
      intro b hbB
      obtain ⟨hev, hbpos⟩ := hB b hbB
      refine ⟨hev, hbpos, fun hbm ↦ hmiss (Or.inr (hbm ▸ hbB))⟩
    exact PowerSeries.hasNonnegCoeffs_invOfUnit_thinnedExp_of_sub_eq
      (fun _ hq ↦ hq) hA_sub hB_sub (hred m hm)

end Combinatorics
