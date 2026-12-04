/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Monomial Coefficients, Total Degree, Domain Property, and Center of the Quantum Plane

This module develops the foundational ring-theoretic and graded structure of the quantum plane
`TauCeti.QuantumPlane q` (`R⟨x, y⟩ / (x y - q y x)`):

1. **Monomial coefficients and multiplication rules**: coordinate functionals `coeff q w (j, k)`
   with respect to the ordered monomial basis `y^j x^k`, together with left and right
   multiplication formulas by `x` and `y`.
2. **Total degree, domain property, and unit group**: total degree `totDeg`, the domain property
   `noZeroDivisors` / `isDomain` over an integral domain for `q ≠ 0` via graded-lexicographic
   leading terms, degree additivity `totDeg_mul`, and scalar unit classification `isUnit_iff`.
3. **Center characterization**: `mem_center_iff` (`w` is central iff every monomial `(j, k)` in
   its support satisfies `q^j = 1 ∧ q^k = 1`), `mem_center_iff_orderOf`,
   `center_eq_bot_of_not_isRootOfUnity`, centrality of generator powers `x_pow_mem_center` and
   `y_pow_mem_center`, and concrete witnesses over `ℚ` at `q = 2` and `q = -1`.

## Main declarations

* `TauCeti.QuantumPlane.coeff`, `TauCeti.QuantumPlane.totDeg`: monomial coefficients and total
  degree on `TauCeti.QuantumPlane q`.
* `TauCeti.QuantumPlane.noZeroDivisors`, `TauCeti.QuantumPlane.isDomain`,
  `TauCeti.QuantumPlane.totDeg_mul`, `TauCeti.QuantumPlane.totDeg_eq_zero_iff`,
  `TauCeti.QuantumPlane.isUnit_iff`: domain property, degree additivity, and unit group.
* `TauCeti.QuantumPlane.mem_center_iff`, `TauCeti.QuantumPlane.mem_center_iff_orderOf`,
  `TauCeti.QuantumPlane.center_eq_bot_of_not_isRootOfUnity`,
  `TauCeti.QuantumPlane.mem_center_iff_of_not_isRootOfUnity`,
  `TauCeti.QuantumPlane.x_pow_mem_center`, `TauCeti.QuantumPlane.y_pow_mem_center`: center of the
  quantum plane.
-/

public section

noncomputable section

namespace TauCeti.QuantumPlane

/-! ### 1. Monomial coefficients and multiplication rules -/

section Coeff

variable {R : Type*} [CommSemiring R]

/-- Coefficient of the ordered monomial `y^j x^k = basis q (j, k)` in an element of
`TauCeti.QuantumPlane q`. -/
def coeff (q : R) (w : QuantumPlane q) (p : ℕ × ℕ) : R :=
  (basis q).repr w p

/-- Definitional formula for `TauCeti.QuantumPlane.coeff`. -/
theorem coeff_def (q : R) (w : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q w p = (basis q).repr w p :=
  (rfl)

/-- Elements of `TauCeti.QuantumPlane q` are determined by their monomial coefficients. -/
theorem eq_of_coeff_eq {q : R} {u v : QuantumPlane q}
    (h : ∀ p, coeff q u p = coeff q v p) : u = v :=
  (basis q).repr.injective (Finsupp.ext h)

/-- Two elements of `TauCeti.QuantumPlane q` are equal iff all their monomial coefficients
agree. -/
theorem eq_iff_coeff {q : R} {u v : QuantumPlane q} :
    u = v ↔ ∀ p, coeff q u p = coeff q v p :=
  ⟨fun h p ↦ by rw [h], eq_of_coeff_eq⟩

/-- Expansion of an element of `TauCeti.QuantumPlane q` as a finite sum over its monomial basis. -/
theorem eq_sum_basis (q : R) (w : QuantumPlane q) :
    w = ∑ p ∈ ((basis q).repr w).support, coeff q w p • basis q p := by
  simpa only [coeff_def, Finsupp.linearCombination_apply, Finsupp.sum] using
    ((basis q).linearCombination_repr w).symm

@[simp]
theorem coeff_zero (q : R) (p : ℕ × ℕ) : coeff q 0 p = 0 := by
  simp [coeff_def]

@[simp]
theorem coeff_basis (q : R) (p r : ℕ × ℕ) :
    coeff q (basis q p) r = if p = r then 1 else 0 := by
  rw [coeff_def, Module.Basis.repr_self, Finsupp.single_apply]

@[simp]
theorem coeff_one (q : R) (p : ℕ × ℕ) :
    coeff q 1 p = if (0, 0) = p then 1 else 0 := by
  rw [← basis_zero_zero q, coeff_basis]

@[simp]
theorem coeff_x (q : R) (p : ℕ × ℕ) :
    coeff q (x q) p = if (0, 1) = p then 1 else 0 := by
  rw [x_eq_basis, coeff_basis]

@[simp]
theorem coeff_y (q : R) (p : ℕ × ℕ) :
    coeff q (y q) p = if (1, 0) = p then 1 else 0 := by
  rw [y_eq_basis, coeff_basis]

@[simp]
theorem coeff_add (q : R) (u v : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (u + v) p = coeff q u p + coeff q v p := by
  simp [coeff_def]

@[simp]
theorem coeff_smul (q : R) (r : R) (w : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (r • w) p = r * coeff q w p := by
  simp [coeff_def]

/-- Monomial coefficients of a scalar `algebraMap R (QuantumPlane q) r`. -/
theorem coeff_algebraMap (q : R) (r : R) (p : ℕ × ℕ) :
    coeff q (algebraMap R (QuantumPlane q) r) p = if (0, 0) = p then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]
  split_ifs <;> simp

@[simp]
theorem coeff_oreC_C (q : R) (r : R) (p : ℕ × ℕ) :
    coeff q (OreExtension.C (σ := twist q) (δ := 0) (Polynomial.C r)) p =
      if (0, 0) = p then r else 0 := by
  simpa only [OreExtension.algebraMap_apply, Polynomial.algebraMap_eq] using
    coeff_algebraMap q r p

/-- Linearity of `coeff q · p` on finite sums. -/
theorem coeff_sum {ι : Type*} (q : R) (s : Finset ι) (f : ι → QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (∑ i ∈ s, f i) p = ∑ i ∈ s, coeff q (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Monomial coefficient of a finite linear combination of basis elements. -/
theorem coeff_sum_basis (q : R) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p : ℕ × ℕ) :
    coeff q (∑ r ∈ s, c r • basis q r) p = if p ∈ s then c p else 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_smul, coeff_basis, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

/-- General bilinear convolution formula for the monomial coefficients of a product in
`TauCeti.QuantumPlane q`. -/
theorem coeff_mul (q : R) (u v : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (u * v) p =
      ∑ a ∈ ((basis q).repr u).support,
        ∑ b ∈ ((basis q).repr v).support,
          if (a.1 + b.1, a.2 + b.2) = p then
            coeff q u a * coeff q v b * q ^ (a.2 * b.1)
          else 0 := by
  conv_lhs => rw [eq_sum_basis q u, eq_sum_basis q v]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_smul_comm, basis_mul_basis, smul_smul, coeff_smul, coeff_basis]
  split_ifs <;> ring

private lemma coeff_linear_of_basis {q : R} (f : QuantumPlane q →ₗ[R] QuantumPlane q)
    (w : QuantumPlane q) (p₀ p₁ : ℕ × ℕ) (c : R)
    (hf : ∀ p, coeff q (f (basis q p)) p₁ = if p = p₀ then c else 0) :
    coeff q (f w) p₁ = c * coeff q w p₀ := by
  classical
  conv_lhs => rw [eq_sum_basis q w]
  rw [map_sum, coeff_sum]
  have hterm : ∀ p : ℕ × ℕ,
      coeff q (f (coeff q w p • basis q p)) p₁ =
        if p = p₀ then c * coeff q w p else 0 := by
    intro p
    rw [map_smul, coeff_smul, hf p]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h0 : coeff q w p₀ = 0 := by
      simpa [coeff_def] using Finsupp.notMem_support_iff.mp h
    rw [h0, mul_zero]

@[simp]
theorem coeff_y_mul_zero (q : R) (w : QuantumPlane q) (k : ℕ) :
    coeff q (y q * w) (0, k) = 0 := by
  conv_lhs => rw [eq_sum_basis q w]
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [mul_smul_comm, y_eq_basis, basis_mul_basis, zero_mul, pow_zero, one_smul, coeff_smul,
    coeff_basis]
  simp

@[simp]
theorem coeff_y_mul_succ (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q (y q * w) (j + 1, k) = coeff q w (j, k) := by
  rw [← LinearMap.mulLeft_apply R (y q) w]
  simpa only [one_mul] using
    coeff_linear_of_basis (LinearMap.mulLeft R (y q)) w (j, k) (j + 1, k) 1 fun ⟨a, b⟩ ↦ by
      rw [LinearMap.mulLeft_apply, y_eq_basis, basis_mul_basis, zero_mul, pow_zero, one_smul,
        coeff_basis]
      have hiff : (1 + a, 0 + b) = (j + 1, k) ↔ (a, b) = (j, k) := by
        simp only [Prod.mk.injEq, zero_add]; omega
      exact if_congr hiff rfl rfl

@[simp]
theorem coeff_mul_x_zero (q : R) (w : QuantumPlane q) (j : ℕ) :
    coeff q (w * x q) (j, 0) = 0 := by
  conv_lhs => rw [eq_sum_basis q w]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [smul_mul_assoc, x_eq_basis, basis_mul_basis, mul_zero, pow_zero, one_smul, coeff_smul,
    coeff_basis]
  simp

@[simp]
theorem coeff_mul_x_succ (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q (w * x q) (j, k + 1) = coeff q w (j, k) := by
  rw [← LinearMap.mulRight_apply R (x q) w]
  simpa only [one_mul] using
    coeff_linear_of_basis (LinearMap.mulRight R (x q)) w (j, k) (j, k + 1) 1 fun ⟨a, b⟩ ↦ by
      rw [LinearMap.mulRight_apply, x_eq_basis, basis_mul_basis, mul_zero, pow_zero, one_smul,
        coeff_basis]
      have hiff : (a + 0, b + 1) = (j, k + 1) ↔ (a, b) = (j, k) := by
        simp only [Prod.mk.injEq, add_zero]; omega
      exact if_congr hiff rfl rfl

@[simp]
theorem coeff_x_mul_zero (q : R) (w : QuantumPlane q) (j : ℕ) :
    coeff q (x q * w) (j, 0) = 0 := by
  conv_lhs => rw [eq_sum_basis q w]
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [mul_smul_comm, x_eq_basis, basis_mul_basis, one_mul, smul_smul, coeff_smul, coeff_basis]
  simp

@[simp]
theorem coeff_x_mul_succ (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q (x q * w) (j, k + 1) = q ^ j * coeff q w (j, k) := by
  rw [← LinearMap.mulLeft_apply R (x q) w]
  exact coeff_linear_of_basis (LinearMap.mulLeft R (x q)) w (j, k) (j, k + 1) (q ^ j)
    fun ⟨a, b⟩ ↦ by
      rw [LinearMap.mulLeft_apply, x_eq_basis, basis_mul_basis, one_mul, coeff_smul, coeff_basis]
      have hiff : (0 + a, 1 + b) = (j, k + 1) ↔ (a, b) = (j, k) := by
        simp only [Prod.mk.injEq, zero_add]; omega
      rw [if_congr hiff rfl rfl]
      split_ifs with hp
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp
      · simp

@[simp]
theorem coeff_mul_y_zero (q : R) (w : QuantumPlane q) (k : ℕ) :
    coeff q (w * y q) (0, k) = 0 := by
  conv_lhs => rw [eq_sum_basis q w]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [smul_mul_assoc, y_eq_basis, basis_mul_basis, mul_one, smul_smul, coeff_smul, coeff_basis]
  simp

@[simp]
theorem coeff_mul_y_succ (q : R) (w : QuantumPlane q) (j k : ℕ) :
    coeff q (w * y q) (j + 1, k) = q ^ k * coeff q w (j, k) := by
  rw [← LinearMap.mulRight_apply R (y q) w]
  exact coeff_linear_of_basis (LinearMap.mulRight R (y q)) w (j, k) (j + 1, k) (q ^ k)
    fun ⟨a, b⟩ ↦ by
      rw [LinearMap.mulRight_apply, y_eq_basis, basis_mul_basis, mul_one, coeff_smul, coeff_basis]
      have hiff : (a + 1, b + 0) = (j + 1, k) ↔ (a, b) = (j, k) := by
        simp only [Prod.mk.injEq, add_zero]; omega
      rw [if_congr hiff rfl rfl]
      split_ifs with hp
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp
      · simp

end Coeff

section CoeffRing

variable {R : Type*} [CommRing R]

@[simp]
theorem coeff_neg (q : R) (w : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (-w) p = -coeff q w p := by
  simp [coeff_def]

@[simp]
theorem coeff_sub (q : R) (u v : QuantumPlane q) (p : ℕ × ℕ) :
    coeff q (u - v) p = coeff q u p - coeff q v p := by
  simp [coeff_def]

end CoeffRing

/-! ### 2. Total degree, domain property, and unit group -/

section TotDeg

variable {R : Type*} [CommSemiring R]

/-- Total degree of an element of `TauCeti.QuantumPlane q`, defined as the maximum of `j + k` over
the support of its monomial representation (and `0` for `0`). -/
def totDeg {q : R} (w : QuantumPlane q) : ℕ :=
  ((basis q).repr w).support.sup fun p ↦ p.1 + p.2

/-- Definitional formula for `TauCeti.QuantumPlane.totDeg`. -/
theorem totDeg_def {q : R} (w : QuantumPlane q) :
    totDeg w = ((basis q).repr w).support.sup fun p ↦ p.1 + p.2 :=
  (rfl)

@[simp]
theorem totDeg_zero (q : R) : totDeg (0 : QuantumPlane q) = 0 := by
  simp [totDeg_def]

@[simp]
theorem totDeg_one (q : R) : totDeg (1 : QuantumPlane q) = 0 := by
  rw [totDeg_def, ← basis_zero_zero q, Module.Basis.repr_self]
  refine le_antisymm (Finset.sup_le fun p hp ↦ ?_) (Nat.zero_le _)
  have hp' : p = (0, 0) := by
    have := Finsupp.mem_support_iff.mp hp
    by_contra hne
    exact this (Finsupp.single_eq_of_ne hne)
  simp [hp']

/-- Monomial indices in the support of `w` have total degree at most `totDeg w`. -/
theorem le_totDeg_of_coeff_ne_zero {q : R} {w : QuantumPlane q} {p : ℕ × ℕ}
    (hp : coeff q w p ≠ 0) : p.1 + p.2 ≤ totDeg w :=
  Finset.le_sup (f := fun r : ℕ × ℕ ↦ r.1 + r.2) (Finsupp.mem_support_iff.mpr hp)

/-- Over a nontrivial commutative semiring, `basis q (j, k)` has total degree `j + k`. -/
@[simp]
theorem totDeg_basis [Nontrivial R] (q : R) (j k : ℕ) :
    totDeg (basis q (j, k)) = j + k := by
  refine le_antisymm ?_ (le_totDeg_of_coeff_ne_zero (p := (j, k)) (by simp))
  rw [totDeg_def]
  refine Finset.sup_le fun p hp ↦ ?_
  have hne : coeff q (basis q (j, k)) p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [coeff_basis] at hne
  by_cases hpjk : (j, k) = p
  · rw [← hpjk]
  · simp [hpjk] at hne

@[simp]
theorem totDeg_x [Nontrivial R] (q : R) : totDeg (x q) = 1 := by
  rw [x_eq_basis, totDeg_basis, zero_add]

@[simp]
theorem totDeg_y [Nontrivial R] (q : R) : totDeg (y q) = 1 := by
  rw [y_eq_basis, totDeg_basis, add_zero]

/-- An element of `TauCeti.QuantumPlane q` has total degree `0` iff it lies in the scalar image of
`R`. -/
theorem totDeg_eq_zero_iff {q : R} (a : QuantumPlane q) :
    totDeg a = 0 ↔ ∃ c : R, a = algebraMap R (QuantumPlane q) c := by
  constructor
  · intro h
    refine ⟨coeff q a (0, 0), eq_of_coeff_eq fun p ↦ ?_⟩
    rw [coeff_algebraMap]
    split_ifs with hp
    · rw [← hp]
    · by_contra hne
      have hle := le_totDeg_of_coeff_ne_zero hne
      rw [h] at hle
      rcases p with ⟨j, k⟩
      have : j = 0 ∧ k = 0 := by omega
      exact hp (by simp [this.1, this.2])
  · rintro ⟨c, rfl⟩
    rw [totDeg_def]
    refine le_antisymm (Finset.sup_le fun p hp ↦ ?_) (Nat.zero_le _)
    have hne : coeff q (algebraMap R (QuantumPlane q) c) p ≠ 0 :=
      Finsupp.mem_support_iff.mp hp
    rw [coeff_algebraMap] at hne
    by_cases hp0 : (0, 0) = p
    · rw [← hp0]; simp
    · simp [hp0] at hne

/-- Subadditivity of total degree under multiplication in `TauCeti.QuantumPlane q`. -/
theorem totDeg_mul_le {q : R} (a b : QuantumPlane q) :
    totDeg (a * b) ≤ totDeg a + totDeg b := by
  rw [totDeg_def]
  refine Finset.sup_le fun p hp ↦ ?_
  have hne : coeff q (a * b) p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [coeff_mul] at hne
  obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrne
  have hpr : (r.1 + s.1, r.2 + s.2) = p := by
    by_contra h
    simp [h] at hsne
  have hra : r.1 + r.2 ≤ totDeg a :=
    le_totDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hr)
  have hsb : s.1 + s.2 ≤ totDeg b :=
    le_totDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hs)
  rw [← hpr]
  dsimp only
  omega

private lemma exists_grlex_max {q : R} {a : QuantumPlane q} (ha : a ≠ 0) :
    ∃ p₀ ∈ ((basis q).repr a).support,
      p₀.1 + p₀.2 = totDeg a ∧
      ∀ p ∈ ((basis q).repr a).support,
        p.1 + p.2 ≤ p₀.1 + p₀.2 ∧ (p.1 + p.2 = p₀.1 + p₀.2 → p.1 ≤ p₀.1) := by
  classical
  set S := ((basis q).repr a).support
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply ha
    exact (basis q).repr.injective (by rw [map_zero, ← Finsupp.support_eq_empty]; exact h)
  obtain ⟨p₁, hp₁S, hp₁deg⟩ := Finset.exists_mem_eq_sup S hS (fun p ↦ p.1 + p.2)
  set S' := S.filter fun p ↦ p.1 + p.2 = totDeg a
  have hS' : S'.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁S, hp₁deg.symm⟩⟩
  obtain ⟨p₀, hp₀S', hp₀max⟩ := Finset.exists_max_image S' Prod.fst hS'
  rcases Finset.mem_filter.mp hp₀S' with ⟨hp₀S, hp₀deg⟩
  refine ⟨p₀, hp₀S, hp₀deg, fun p hp ↦ ?_⟩
  have hle : p.1 + p.2 ≤ totDeg a :=
    le_totDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hp)
  refine ⟨hp₀deg ▸ hle, fun heq ↦ ?_⟩
  exact hp₀max p (Finset.mem_filter.mpr ⟨hp, heq.trans hp₀deg⟩)

end TotDeg

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private lemma exists_leading_coeff_mul {q : R} {a b : QuantumPlane q}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ p₀ r₀ : ℕ × ℕ,
      p₀.1 + p₀.2 = totDeg a ∧
      r₀.1 + r₀.2 = totDeg b ∧
      coeff q a p₀ ≠ 0 ∧
      coeff q b r₀ ≠ 0 ∧
      coeff q (a * b) (p₀.1 + r₀.1, p₀.2 + r₀.2) =
        coeff q a p₀ * coeff q b r₀ * q ^ (p₀.2 * r₀.1) := by
  classical
  obtain ⟨p₀, hp₀S, hp₀deg, hp₀max⟩ := exists_grlex_max ha
  obtain ⟨r₀, hr₀S, hr₀deg, hr₀max⟩ := exists_grlex_max hb
  refine ⟨p₀, r₀, hp₀deg, hr₀deg, Finsupp.mem_support_iff.mp hp₀S,
    Finsupp.mem_support_iff.mp hr₀S, ?_⟩
  rw [coeff_mul]
  rw [Finset.sum_eq_single p₀]
  · rw [Finset.sum_eq_single r₀]
    · simp
    · intro r hr hne
      have hpr : (p₀.1 + r.1, p₀.2 + r.2) ≠ (p₀.1 + r₀.1, p₀.2 + r₀.2) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact hne (Prod.ext (by omega) (by omega))
      simp [hpr]
    · intro hr; exact absurd hr₀S hr
  · intro p hp hpne
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hpr : (p.1 + r.1, p.2 + r.2) ≠ (p₀.1 + r₀.1, p₀.2 + r₀.2) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hp_le := hp₀max p hp
      have hr_le := hr₀max r hr
      have hdeg_p : p.1 + p.2 = p₀.1 + p₀.2 := by omega
      have hdeg_r : r.1 + r.2 = r₀.1 + r₀.2 := by omega
      have hf_p : p.1 ≤ p₀.1 := hp_le.2 hdeg_p
      have hf_r : r.1 ≤ r₀.1 := hr_le.2 hdeg_r
      exact hpne (Prod.ext (by omega) (by omega))
    simp [hpr]
  · intro hp; exact absurd hp₀S hp

/-- Over an integral domain `R` and nonzero parameter `q ≠ 0`, `TauCeti.QuantumPlane q` has no
zero divisors. -/
theorem noZeroDivisors {q : R} (hq : q ≠ 0) : NoZeroDivisors (QuantumPlane q) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra h
    push Not at h
    obtain ⟨p₀, r₀, _, _, ha₀, hb₀, hlead⟩ := exists_leading_coeff_mul h.1 h.2
    have hcoeff : coeff q (a * b) (p₀.1 + r₀.1, p₀.2 + r₀.2) = 0 := by
      rw [hab, coeff_zero]
    rw [hcoeff] at hlead
    have hprod : coeff q a p₀ * coeff q b r₀ * q ^ (p₀.2 * r₀.1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ha₀ hb₀) (pow_ne_zero _ hq)
    exact hprod hlead.symm

/-- Over an integral domain `R` and nonzero parameter `q ≠ 0`, `TauCeti.QuantumPlane q` is a
(possibly noncommutative) domain. -/
theorem isDomain {q : R} (hq : q ≠ 0) : IsDomain (QuantumPlane q) :=
  let _ : NoZeroDivisors (QuantumPlane q) := noZeroDivisors hq
  NoZeroDivisors.to_isDomain _

/-- Additivity of total degree for nonzero elements of `TauCeti.QuantumPlane q` when `q ≠ 0`. -/
theorem totDeg_mul {q : R} (hq : q ≠ 0) {a b : QuantumPlane q} (ha : a ≠ 0) (hb : b ≠ 0) :
    totDeg (a * b) = totDeg a + totDeg b := by
  refine le_antisymm (totDeg_mul_le a b) ?_
  obtain ⟨p₀, r₀, hp₀deg, hr₀deg, ha₀, hb₀, hlead⟩ := exists_leading_coeff_mul ha hb
  have hne : coeff q (a * b) (p₀.1 + r₀.1, p₀.2 + r₀.2) ≠ 0 := by
    rw [hlead]
    exact mul_ne_zero (mul_ne_zero ha₀ hb₀) (pow_ne_zero _ hq)
  have hle := le_totDeg_of_coeff_ne_zero hne
  dsimp only at hle
  omega

/-- Over an integral domain `R` with `q ≠ 0`, the units of `TauCeti.QuantumPlane q` are precisely
the images of units of `R`. -/
theorem isUnit_iff {q : R} (hq : q ≠ 0) (a : QuantumPlane q) :
    IsUnit a ↔ ∃ c : Rˣ, a = algebraMap R (QuantumPlane q) (c : R) := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : QuantumPlane q) ≠ 0 := by
      intro h0
      have h1 : (1 : QuantumPlane q) = 0 := by
        simpa [h0] using u.mul_inv
      exact one_ne_zero h1
    have hinv : ((u⁻¹ : (QuantumPlane q)ˣ) : QuantumPlane q) ≠ 0 := by
      intro h0
      have h1 : (1 : QuantumPlane q) = 0 := by
        simpa [h0] using u.inv_mul
      exact one_ne_zero h1
    have hdeg : totDeg (u : QuantumPlane q) + totDeg ((u⁻¹ : (QuantumPlane q)ˣ) : QuantumPlane q) =
        0 := by
      rw [← totDeg_mul hq hu hinv, Units.mul_inv, totDeg_one]
    have hda : totDeg (u : QuantumPlane q) = 0 := by omega
    have hdb : totDeg ((u⁻¹ : (QuantumPlane q)ˣ) : QuantumPlane q) = 0 := by omega
    obtain ⟨c, hc⟩ := (totDeg_eq_zero_iff _).mp hda
    obtain ⟨d, hd⟩ := (totDeg_eq_zero_iff _).mp hdb
    have hcd : c * d = 1 := by
      have hmul : algebraMap R (QuantumPlane q) (c * d) = 1 := by
        rw [map_mul, ← hc, ← hd, Units.mul_inv]
      have h00 := congrArg (fun w ↦ coeff q w (0, 0)) hmul
      rw [coeff_algebraMap, coeff_one] at h00
      simpa using h00
    have hdc : d * c = 1 := mul_comm c d ▸ hcd
    exact ⟨⟨c, d, hcd, hdc⟩, hc⟩
  · rintro ⟨c, rfl⟩
    exact c.isUnit.map (algebraMap R (QuantumPlane q))

end Domain

/-! ### 3. Center of the quantum plane -/

section Center

variable {R : Type*}

/-- An element of `TauCeti.QuantumPlane q` is central iff it commutes with `x q` and `y q`. -/
theorem mem_center_iff_commute_x_y [CommSemiring R] {q : R} (w : QuantumPlane q) :
    w ∈ Subalgebra.center R (QuantumPlane q) ↔ w * x q = x q * w ∧ w * y q = y q * w := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h
    exact ⟨(h (x q)).symm, (h (y q)).symm⟩
  · rintro ⟨hx, hy⟩ z
    have hcomm_basis : ∀ p : ℕ × ℕ, basis q p * w = w * basis q p := by
      rintro ⟨j, k⟩
      rw [basis_apply]
      have hcx : Commute (x q) w := hx.symm
      have hcy : Commute (y q) w := hy.symm
      exact (hcy.pow_left j).mul_left (hcx.pow_left k)
    rw [eq_sum_basis q z, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, hcomm_basis p]

/-- Whenever `q ^ n = 1`, `x q ^ n` belongs to the center of `TauCeti.QuantumPlane q`. -/
theorem x_pow_mem_center [CommSemiring R] {q : R} {n : ℕ} (hq : q ^ n = 1) :
    x q ^ n ∈ Subalgebra.center R (QuantumPlane q) := by
  rw [mem_center_iff_commute_x_y]
  refine ⟨by rw [← pow_succ, ← pow_succ'], ?_⟩
  have h := x_pow_mul_y_pow q n 1
  simp only [mul_one, pow_one, hq, one_smul] at h
  exact h

/-- Whenever `q ^ n = 1`, `y q ^ n` belongs to the center of `TauCeti.QuantumPlane q`. -/
theorem y_pow_mem_center [CommSemiring R] {q : R} {n : ℕ} (hq : q ^ n = 1) :
    y q ^ n ∈ Subalgebra.center R (QuantumPlane q) := by
  rw [mem_center_iff_commute_x_y]
  refine ⟨?_, by rw [← pow_succ, ← pow_succ']⟩
  have h := x_pow_mul_y_pow q 1 n
  simp only [one_mul, pow_one, hq, one_smul] at h
  exact h.symm

/-- Over an integral domain `R`, an element `w` lies in `Subalgebra.center R (QuantumPlane q)` iff
every monomial `(j, k)` occurring with nonzero coefficient satisfies `q ^ j = 1` and `q ^ k = 1`.
-/
theorem mem_center_iff [CommRing R] [IsDomain R] {q : R} (w : QuantumPlane q) :
    w ∈ Subalgebra.center R (QuantumPlane q) ↔
      ∀ j k, coeff q w (j, k) ≠ 0 → q ^ j = 1 ∧ q ^ k = 1 := by
  rw [mem_center_iff_commute_x_y, eq_iff_coeff, eq_iff_coeff]
  constructor
  · rintro ⟨hx, hy⟩ j k hjk
    have hx' := hx (j, k + 1)
    simp only [coeff_mul_x_succ, coeff_x_mul_succ] at hx'
    have hqj : q ^ j = 1 := by
      have : (1 - q ^ j) * coeff q w (j, k) = 0 := by rw [sub_mul, one_mul, ← hx', sub_self]
      rcases mul_eq_zero.mp this with h1 | h2
      · exact (sub_eq_zero.mp h1).symm
      · exact absurd h2 hjk
    have hy' := hy (j + 1, k)
    simp only [coeff_mul_y_succ, coeff_y_mul_succ] at hy'
    have hqk : q ^ k = 1 := by
      have : (q ^ k - 1) * coeff q w (j, k) = 0 := by rw [sub_mul, one_mul, hy', sub_self]
      rcases mul_eq_zero.mp this with h1 | h2
      · exact sub_eq_zero.mp h1
      · exact absurd h2 hjk
    exact ⟨hqj, hqk⟩
  · intro h
    constructor
    · rintro ⟨j, k⟩
      cases k with
      | zero => simp
      | succ k =>
        simp only [coeff_mul_x_succ, coeff_x_mul_succ]
        by_cases hjk : coeff q w (j, k) = 0
        · simp [hjk]
        · rw [(h j k hjk).1, one_mul]
    · rintro ⟨j, k⟩
      cases j with
      | zero => simp
      | succ j =>
        simp only [coeff_mul_y_succ, coeff_y_mul_succ]
        by_cases hjk : coeff q w (j, k) = 0
        · simp [hjk]
        · rw [(h j k hjk).2, one_mul]

/-- Characterization of the center of `TauCeti.QuantumPlane q` in terms of `orderOf q`: every
monomial `(j, k)` in the support of a central element has both exponents divisible by `orderOf q`.
-/
theorem mem_center_iff_orderOf [CommRing R] [IsDomain R] {q : R} (w : QuantumPlane q) :
    w ∈ Subalgebra.center R (QuantumPlane q) ↔
      ∀ j k, coeff q w (j, k) ≠ 0 → orderOf q ∣ j ∧ orderOf q ∣ k := by
  simp_rw [mem_center_iff, orderOf_dvd_iff_pow_eq_one]

/-- When `q` is not a root of unity, the center of `TauCeti.QuantumPlane q` is the scalar
subalgebra `⊥`. -/
theorem center_eq_bot_of_not_isRootOfUnity [CommRing R] [IsDomain R] {q : R}
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    Subalgebra.center R (QuantumPlane q) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro w hw
  rw [Algebra.mem_bot]
  refine ⟨coeff q w (0, 0), eq_of_coeff_eq fun p ↦ ?_⟩
  rw [coeff_algebraMap]
  split_ifs with hp
  · rw [← hp]
  · symm
    by_contra hne
    rcases p with ⟨j, k⟩
    obtain ⟨hqj, hqk⟩ := (mem_center_iff w).mp hw j k hne
    have hj : j = 0 := by
      by_contra hj0
      exact hq j (Nat.pos_of_ne_zero hj0) hqj
    have hk : k = 0 := by
      by_contra hk0
      exact hq k (Nat.pos_of_ne_zero hk0) hqk
    exact hp (by simp [hj, hk])

/-- Elementwise characterization of the center when `q` is not a root of unity: an element is
central iff it is a scalar multiple of `1`. -/
theorem mem_center_iff_of_not_isRootOfUnity [CommRing R] [IsDomain R] {q : R}
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (w : QuantumPlane q) :
    w ∈ Subalgebra.center R (QuantumPlane q) ↔ ∃ c : R, w = algebraMap R (QuantumPlane q) c := by
  rw [center_eq_bot_of_not_isRootOfUnity hq, Algebra.mem_bot]
  exact exists_congr fun _ ↦ eq_comm

end Center

/-! ### 4. Concrete witnesses over `ℚ` at `q = 2` and `q = -1` -/

section Witnesses

private lemma ratTwo_not_isRootOfUnity : ∀ n : ℕ, 0 < n → (2 : ℚ) ^ n ≠ 1 := by
  intro n hn
  have hge : (2 : ℚ) ≤ (2 : ℚ) ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (2 : ℚ) ≤ (2 : ℚ) ^ (m + 1) := ih (Nat.succ_pos m)
        rw [pow_succ]
        linarith
  linarith

/-- At `q = 2` over `ℚ`, `TauCeti.QuantumPlane (2 : ℚ)` is a domain. -/
theorem ratTwo_isDomain : IsDomain (QuantumPlane (2 : ℚ)) :=
  isDomain (by norm_num : (2 : ℚ) ≠ 0)

/-- At `q = 2` over `ℚ`, the generator `x (2 : ℚ)` is not a unit. -/
theorem ratTwo_not_isUnit_x : ¬ IsUnit (x (2 : ℚ)) := by
  rw [isUnit_iff (by norm_num : (2 : ℚ) ≠ 0)]
  rintro ⟨c, hc⟩
  have h01 := congrArg (fun w ↦ coeff (2 : ℚ) w (0, 1)) hc
  rw [coeff_x, coeff_algebraMap] at h01
  norm_num at h01

/-- At `q = 2` over `ℚ`, the center of `TauCeti.QuantumPlane (2 : ℚ)` is trivial (`⊥`). -/
theorem ratTwo_center_eq_bot : Subalgebra.center ℚ (QuantumPlane (2 : ℚ)) = ⊥ :=
  center_eq_bot_of_not_isRootOfUnity ratTwo_not_isRootOfUnity

/-- At `q = -1` over `ℚ`, `x (-1 : ℚ) ^ 2` is a non-scalar central element. -/
theorem ratNegOne_center_nontrivial :
    x (-1 : ℚ) ^ 2 ∈ Subalgebra.center ℚ (QuantumPlane (-1 : ℚ)) ∧
      x (-1 : ℚ) ^ 2 ∉ (⊥ : Subalgebra ℚ (QuantumPlane (-1 : ℚ))) := by
  refine ⟨x_pow_mem_center (by norm_num), ?_⟩
  rw [Algebra.mem_bot]
  rintro ⟨c, hc⟩
  have h02 := congrArg (fun w ↦ coeff (-1 : ℚ) w (0, 2)) hc
  have hx2 : x (-1 : ℚ) ^ 2 = basis (-1 : ℚ) (0, 2) := by
    rw [basis_apply, pow_zero, one_mul]
  rw [hx2, coeff_algebraMap, coeff_basis] at h02
  norm_num at h02

end Witnesses

end TauCeti.QuantumPlane
