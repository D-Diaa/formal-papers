module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.Basic.Complex.Basic

import Mathlib.Data.Fintype.Fin

/-!
# Marked Cubic Polynomial Moduli and Preperiodic Curves

This module develops the algebraic and Zariski-topological carriers for preperiodic critical-orbit
curves in the moduli space of cubic polynomials with a marked finite critical point under standard
Lean axioms, culminating in Milnor's cubic preperiodic curve conjecture.

1. **Strict periodicity and `(k, n)`-preperiodicity (`Function`)**:
   Extending `Function.IsPeriodicPt`, we define `Function.IsStrictlyPeriodicPt`,
   `Function.IsPreperiodicPt`, and `Function.IsStrictlyPreperiodicPt`, prove the GCD period lemma
   `Function.iterate_add_gcd_eq_of_iterate_eq`, the divisor-reduction characterization
   `Function.isStrictlyPreperiodicPt_iff_dvd`, and semiconjugacy invariance.
2. **Marked cubic polynomials and Branner–Hubbard normal form (`Polynomial`)**:
   Over any commutative ring `R`, `Polynomial.MarkedCubic R` packages a degree-`3` polynomial with
   a marked finite critical point (`c ∈ poly.criticalPoints`) modulo marked linear conjugacy built
   on `Polynomial.IsLinearConjugacy`. Over any algebraically closed characteristic-zero field `K`,
   every marked cubic is conjugate to `Polynomial.markedBrannerHubbard a b` for
   `Polynomial.brannerHubbard a b = X^3 - 3 a^2 X + 2 a^3 + b`, unique up to `(a, b) ↔ (-a, -b)`.
3. **Veronese quotient `ℳ₃`, curves `Σ_{k,n}`, and Milnor's cubic conjecture**:
   The quadratic Veronese map `Polynomial.veroneseQuad` realizes `Polynomial.cubicModuliSpace K`
   as the affine quadric cone `x₀ x₂ - x₁² = 0` in `K³`, identifies
   `Quotient (markedCubicSetoid K)` with `cubicModuliSpace K`, defines the strictly
   `(k, n)`-preperiodic locus `Polynomial.cubicStrictlyPreperiodicSet K k n` and its Zariski
   closure `Polynomial.cubicPreperiodicCurve K k n`, and states
   `Polynomial.MilnorCubicPreperiodicConjectureFor` and
   `Polynomial.MilnorCubicPreperiodicConjecture`.

## Main declarations

- `Function.IsStrictlyPeriodicPt`, `Function.IsPreperiodicPt`, `Function.IsStrictlyPreperiodicPt`,
  `Function.iterate_add_gcd_eq_of_iterate_eq`, `Function.isStrictlyPreperiodicPt_iff_dvd`.
- `Polynomial.MarkedCubic`, `Polynomial.MarkedCubic.AreLinearlyConjugate`,
  `Polynomial.markedCubicSetoid`, `Polynomial.brannerHubbard`, `Polynomial.markedBrannerHubbard`,
  `Polynomial.exists_areLinearlyConjugate_markedBrannerHubbard`,
  `Polynomial.areLinearlyConjugate_markedBrannerHubbard_iff`.
- `Polynomial.veroneseQuad`, `Polynomial.cubicModuliSpace`, `Polynomial.markedCubicQuotEquiv`,
  `Polynomial.cubicStrictlyPreperiodicSet`, `Polynomial.cubicPreperiodicCurve`,
  `Polynomial.MilnorCubicPreperiodicConjectureFor`, `Polynomial.MilnorCubicPreperiodicConjecture`.
-/

public section

namespace Function

section Preperiodicity

variable {α β : Type*}

/-- A point `x` is strictly `n`-periodic under `f` when `0 < n`, `f^[n] x = x`, and no smaller
positive iterate fixes `x`. -/
def IsStrictlyPeriodicPt (f : α → α) (n : ℕ) (x : α) : Prop :=
  0 < n ∧ IsPeriodicPt f n x ∧ ∀ m, 0 < m → m < n → ¬ IsPeriodicPt f m x

theorem isStrictlyPeriodicPt_def (f : α → α) (n : ℕ) (x : α) :
    IsStrictlyPeriodicPt f n x =
      (0 < n ∧ IsPeriodicPt f n x ∧ ∀ m, 0 < m → m < n → ¬ IsPeriodicPt f m x) := by
  rfl

@[simp, grind =]
theorem isStrictlyPeriodicPt_iff (f : α → α) (n : ℕ) (x : α) :
    IsStrictlyPeriodicPt f n x ↔
      0 < n ∧ f^[n] x = x ∧ ∀ m, 0 < m → m < n → f^[m] x ≠ x := by
  rfl

/-- Strict `n`-periodicity is equivalent to `0 < n` and `minimalPeriod f x = n`. -/
theorem isStrictlyPeriodicPt_iff_minimalPeriod (f : α → α) (n : ℕ) (x : α) :
    IsStrictlyPeriodicPt f n x ↔ 0 < n ∧ minimalPeriod f x = n := by
  refine ⟨fun ⟨hn, hper, hmin⟩ ↦ ⟨hn, le_antisymm (hper.minimalPeriod_le hn) ?_⟩,
    fun ⟨hn, hmin⟩ ↦ ⟨hn, hmin ▸ isPeriodicPt_minimalPeriod f x, fun m hm hmn hper ↦ ?_⟩⟩
  · by_contra! hlt
    exact hmin _ (hper.minimalPeriod_pos hn) hlt (isPeriodicPt_minimalPeriod f x)
  · exact not_lt_of_ge (hmin ▸ hper.minimalPeriod_le hm) hmn

/-- A point `x` is `(k, n)`-preperiodic under `f` when `f^[k + n] x = f^[k] x`. -/
def IsPreperiodicPt (f : α → α) (k n : ℕ) (x : α) : Prop := f^[k + n] x = f^[k] x

theorem isPreperiodicPt_def (f : α → α) (k n : ℕ) (x : α) :
    IsPreperiodicPt f k n x = (f^[k + n] x = f^[k] x) := by
  rfl

@[simp, grind =]
theorem isPreperiodicPt_iff (f : α → α) (k n : ℕ) (x : α) :
    IsPreperiodicPt f k n x ↔ f^[k + n] x = f^[k] x := by
  rfl

/-- A point `x` is strictly `(k, n)`-preperiodic under `f` when `0 < n`, `f^[k + n] x = f^[k] x`,
and no earlier pair `(l, m) ≠ (k, n)` with `l ≤ k` and `1 ≤ m ≤ n` satisfies
`f^[l + m] x = f^[l] x`. -/
def IsStrictlyPreperiodicPt (f : α → α) (k n : ℕ) (x : α) : Prop :=
  0 < n ∧ f^[k + n] x = f^[k] x ∧
    ∀ l m, l ≤ k → 1 ≤ m → m ≤ n → (l, m) ≠ (k, n) → f^[l + m] x ≠ f^[l] x

theorem isStrictlyPreperiodicPt_def (f : α → α) (k n : ℕ) (x : α) :
    IsStrictlyPreperiodicPt f k n x =
      (0 < n ∧ f^[k + n] x = f^[k] x ∧
        ∀ l m, l ≤ k → 1 ≤ m → m ≤ n → (l, m) ≠ (k, n) → f^[l + m] x ≠ f^[l] x) := by
  rfl

@[simp, grind =]
theorem isStrictlyPreperiodicPt_iff (f : α → α) (k n : ℕ) (x : α) :
    IsStrictlyPreperiodicPt f k n x ↔
      0 < n ∧ f^[k + n] x = f^[k] x ∧
        ∀ l m, l ≤ k → 1 ≤ m → m ≤ n → (l, m) ≠ (k, n) → f^[l + m] x ≠ f^[l] x := by
  rfl

/-- Strict `(0, n)`-preperiodicity coincides with strict `n`-periodicity. -/
theorem isStrictlyPreperiodicPt_zero_iff (f : α → α) (n : ℕ) (x : α) :
    IsStrictlyPreperiodicPt f 0 n x ↔ IsStrictlyPeriodicPt f n x := by
  simp only [isStrictlyPreperiodicPt_iff, isStrictlyPeriodicPt_iff, zero_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h m hm hmn ↦ ?_, fun h l m hl hm hmn hne ↦ ?_⟩
  · simpa using h 0 m le_rfl hm hmn.le (fun heq ↦ hmn.ne (congrArg Prod.snd heq))
  · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    have hlt : m < n := lt_of_le_of_ne hmn fun hmeq ↦ hne (congrArg (Prod.mk 0) hmeq)
    simpa using h m hm hlt

/-- If `f^[l + m] x = f^[l] x` with `0 < m` and `f^[k + n] x = f^[k] x` with `l ≤ k`, then
`f^[l + Nat.gcd m n] x = f^[l] x`. -/
theorem iterate_add_gcd_eq_of_iterate_eq (f : α → α) (x : α) {k l m n : ℕ}
    (hlk : l ≤ k) (hm : 0 < m) (hflm : f^[l + m] x = f^[l] x) (hfkn : f^[k + n] x = f^[k] x) :
    f^[l + Nat.gcd m n] x = f^[l] x := by
  set y := f^[l] x
  set d := k - l
  have hkd : k = d + l := by omega
  have hmy : IsPeriodicPt f m y := by
    change f^[m] (f^[l] x) = f^[l] x
    rwa [← iterate_add_apply, add_comm]
  have hndy : IsPeriodicPt f n (f^[d] y) := by
    change f^[n] (f^[d] (f^[l] x)) = f^[d] (f^[l] x)
    rw [← iterate_add_apply, ← iterate_add_apply, add_assoc, ← hkd, add_comm,
      ← iterate_add_apply, ← hkd]
    exact hfkn
  have hback : f^[(m - 1) * d] (f^[d] y) = y := by
    have hm1 : 1 ≤ m := hm
    rw [← iterate_add_apply, ← add_one_mul, Nat.sub_add_cancel hm1]
    exact hmy.mul_const d
  have hgcd : IsPeriodicPt f (Nat.gcd m n) y :=
    hmy.gcd (hback ▸ hndy.apply_iterate ((m - 1) * d))
  change f^[Nat.gcd m n] (f^[l] x) = f^[l] x at hgcd
  rwa [← iterate_add_apply, add_comm] at hgcd

/-- Strict `(k, n)`-preperiodicity can be tested purely against pairs `(l, m)` with `l ≤ k` and
`m ∣ n` rather than all `1 ≤ m ≤ n`. -/
theorem isStrictlyPreperiodicPt_iff_dvd (f : α → α) (k n : ℕ) (x : α) :
    IsStrictlyPreperiodicPt f k n x ↔
      0 < n ∧ f^[k + n] x = f^[k] x ∧
        ∀ l m, l ≤ k → 1 ≤ m → m ∣ n → (l, m) ≠ (k, n) → f^[l + m] x ≠ f^[l] x := by
  refine ⟨fun ⟨hn, hfkn, hstrict⟩ ↦ ⟨hn, hfkn, fun l m hlk hm hmdvd hne ↦
    hstrict l m hlk hm (Nat.le_of_dvd hn hmdvd) hne⟩,
    fun ⟨hn, hfkn, hdvd⟩ ↦ ⟨hn, hfkn, fun l m hlk hm hmn hne hflm ↦ ?_⟩⟩
  set r := Nat.gcd m n
  have hne_r : (l, r) ≠ (k, n) := fun heq ↦ by
    have hl : l = k := congrArg Prod.fst heq
    have hr : r = n := congrArg Prod.snd heq
    exact hne (Prod.ext hl (le_antisymm hmn (hr ▸ Nat.gcd_le_left n hm)))
  exact hdvd l r hlk (Nat.gcd_pos_of_pos_left n hm) (Nat.gcd_dvd_right m n) hne_r
    (iterate_add_gcd_eq_of_iterate_eq f x hlk hm hflm hfkn)

/-- An injective semiconjugacy preserves and reflects strict `(k, n)`-preperiodicity. -/
theorem Semiconj.isStrictlyPreperiodicPt_iff {f : α → α} {g : β → β} {φ : α → β}
    (hsemi : Semiconj φ f g) (hinj : Injective φ) (k n : ℕ) (x : α) :
    IsStrictlyPreperiodicPt f k n x ↔ IsStrictlyPreperiodicPt g k n (φ x) := by
  have heq : ∀ l m, g^[l + m] (φ x) = g^[l] (φ x) ↔ f^[l + m] x = f^[l] x := fun l m ↦ by
    rw [← hsemi.iterate_right (l + m) x, ← hsemi.iterate_right l x]
    exact hinj.eq_iff
  simp only [Function.isStrictlyPreperiodicPt_iff, ne_eq, heq]

end Preperiodicity

end Function

namespace Polynomial

section MarkedCubicAndNormalForm

/-- A cubic polynomial over a commutative ring `R` equipped with a marked finite critical point. -/
@[ext]
structure MarkedCubic (R : Type*) [CommRing R] where
  /-- The underlying cubic polynomial. -/
  poly : R[X]
  /-- The marked finite critical point. -/
  crit : R
  /-- The polynomial has exact degree `3`. -/
  natDegree_eq : poly.natDegree = 3
  /-- The marked point is a root of the derivative (`crit ∈ poly.criticalPoints`). -/
  mem_criticalPoints : crit ∈ poly.criticalPoints

namespace MarkedCubic

variable {R : Type*} [CommRing R]

/-- Two marked cubic polynomials over `R` are linearly conjugate when an invertible affine map
`z ↦ α * z + β` (`IsUnit α`) conjugates their polynomials (`IsLinearConjugacy`) and sends the
marked critical point of the first to that of the second. -/
def AreLinearlyConjugate (p q : MarkedCubic R) : Prop :=
  ∃ α β : R, p.poly.IsLinearConjugacy q.poly α β ∧ α * p.crit + β = q.crit

theorem areLinearlyConjugate_def (p q : MarkedCubic R) :
    p.AreLinearlyConjugate q =
      (∃ α β : R, p.poly.IsLinearConjugacy q.poly α β ∧ α * p.crit + β = q.crit) := by
  rfl

@[simp, grind =]
theorem areLinearlyConjugate_iff (p q : MarkedCubic R) :
    p.AreLinearlyConjugate q ↔
      ∃ α β : R, p.poly.IsLinearConjugacy q.poly α β ∧ α * p.crit + β = q.crit := by
  rfl

/-- Marked linear conjugacy is an equivalence relation on `MarkedCubic R`. -/
theorem equivalence_areLinearlyConjugate : Equivalence (AreLinearlyConjugate (R := R)) where
  refl p := ⟨1, 0, IsLinearConjugacy.refl p.poly, by ring⟩
  symm {p q} := fun ⟨α, β, hconj, hcrit⟩ ↦ by
    obtain ⟨u, rfl⟩ := hconj.1
    refine ⟨Ring.inverse (u : R), -Ring.inverse (u : R) * β, hconj.symm, ?_⟩
    rw [Ring.inverse_unit u, ← hcrit]
    calc (↑u⁻¹ : R) * (↑u * p.crit + β) + -↑u⁻¹ * β
        = (↑u⁻¹ * ↑u) * p.crit + (↑u⁻¹ * β - ↑u⁻¹ * β) := by ring
      _ = p.crit := by rw [Units.inv_mul, one_mul, sub_self, add_zero]
  trans {p q r} := fun ⟨α₁, β₁, h₁, hcrit₁⟩ ⟨α₂, β₂, h₂, hcrit₂⟩ ↦
    ⟨α₂ * α₁, α₂ * β₁ + β₂, h₁.trans h₂, by rw [← hcrit₂, ← hcrit₁]; ring⟩

/-- Marked linear conjugacy preserves strict `(k, n)`-preperiodicity of its marked critical
point. -/
theorem areLinearlyConjugate_preserves_isStrictlyPreperiodicPt {p q : MarkedCubic R}
    (h : p.AreLinearlyConjugate q) (k n : ℕ) :
    Function.IsStrictlyPreperiodicPt p.poly.eval k n p.crit ↔
      Function.IsStrictlyPreperiodicPt q.poly.eval k n q.crit := by
  obtain ⟨α, β, hconj, hcrit⟩ := h
  obtain ⟨u, rfl⟩ := hconj.1
  have hinj : Function.Injective (fun z : R ↦ (u : R) * z + β) := fun x y hxy ↦ by
    have hmul : (u : R) * x = (u : R) * y := add_right_cancel hxy
    calc x = (↑u⁻¹ * ↑u) * x := by rw [Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((u : R) * y) := by rw [mul_assoc, hmul]
      _ = y := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hsemi : Function.Semiconj (fun z : R ↦ (u : R) * z + β) p.poly.eval q.poly.eval :=
    hconj.eval_eq
  rw [← hcrit]
  exact hsemi.isStrictlyPreperiodicPt_iff hinj k n p.crit

end MarkedCubic

/-- The setoid on `MarkedCubic R` induced by marked linear conjugacy. -/
def markedCubicSetoid (R : Type*) [CommRing R] : Setoid (MarkedCubic R) :=
  ⟨MarkedCubic.AreLinearlyConjugate, MarkedCubic.equivalence_areLinearlyConjugate⟩

theorem markedCubicSetoid_def (R : Type*) [CommRing R] :
    markedCubicSetoid R =
      ⟨MarkedCubic.AreLinearlyConjugate, MarkedCubic.equivalence_areLinearlyConjugate⟩ := by
  rfl

@[simp, grind =]
theorem markedCubicSetoid_r {R : Type*} [CommRing R] (p q : MarkedCubic R) :
    (markedCubicSetoid R).r p q ↔ p.AreLinearlyConjugate q := by
  rfl

section BrannerHubbard

variable {R : Type*} [CommRing R]

/-- The modified Branner–Hubbard normal form `f_{a,b}(z) = z^3 - 3 a^2 z + 2 a^3 + b`. -/
noncomputable def brannerHubbard (a b : R) : R[X] :=
  X ^ 3 - C (3 * a ^ 2) * X + C (2 * a ^ 3 + b)

theorem brannerHubbard_def (a b : R) :
    brannerHubbard a b = X ^ 3 - C (3 * a ^ 2) * X + C (2 * a ^ 3 + b) := by
  rfl

@[simp, grind =]
theorem eval_brannerHubbard (a b z : R) :
    (brannerHubbard a b).eval z = z ^ 3 - 3 * a ^ 2 * z + 2 * a ^ 3 + b := by
  simp only [brannerHubbard, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
  ring

/-- The critical value of `brannerHubbard a b` at the marked critical point `a` is `b`. -/
theorem eval_brannerHubbard_self (a b : R) : (brannerHubbard a b).eval a = b := by
  rw [eval_brannerHubbard]; ring

/-- The critical value of `brannerHubbard a b` at the second critical point `-a` is `4 a^3 + b`. -/
theorem eval_brannerHubbard_neg (a b : R) : (brannerHubbard a b).eval (-a) = 4 * a ^ 3 + b := by
  rw [eval_brannerHubbard]; ring

private lemma degree_sub_brannerHubbard_lt [Nontrivial R] (a : R) :
    (C (3 * a ^ 2) * X : R[X]).degree < (X ^ 3 : R[X]).degree :=
  calc (C (3 * a ^ 2) * X).degree ≤ (C (3 * a ^ 2)).degree + X.degree := degree_mul_le _ _
    _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
    _ < (X ^ 3 : R[X]).degree := by simp

private lemma degree_brannerHubbard_lead [Nontrivial R] (a : R) :
    (X ^ 3 - C (3 * a ^ 2) * X : R[X]).degree = (3 : WithBot ℕ) := by
  rw [degree_sub_eq_left_of_degree_lt (degree_sub_brannerHubbard_lt a)]; simp

/-- Every polynomial `brannerHubbard a b` is monic. -/
@[simp]
theorem monic_brannerHubbard (a b : R) : (brannerHubbard a b).Monic := by
  nontriviality R
  rw [brannerHubbard_def]
  refine ((monic_X_pow 3).sub_of_left (degree_sub_brannerHubbard_lt a)).add_of_left ?_
  rw [degree_brannerHubbard_lead]; exact lt_of_le_of_lt degree_C_le (by decide)

/-- Over any nontrivial commutative ring, `brannerHubbard a b` has degree `3`. -/
@[simp]
theorem natDegree_brannerHubbard [Nontrivial R] (a b : R) :
    (brannerHubbard a b).natDegree = 3 := by
  apply natDegree_eq_of_degree_eq_some
  rw [brannerHubbard_def, degree_add_eq_left_of_degree_lt]
  · exact degree_brannerHubbard_lead a
  · rw [degree_brannerHubbard_lead]; exact lt_of_le_of_lt degree_C_le (by decide)

/-- The derivative of `brannerHubbard a b` is `3 X^2 - C (3 a^2)`. -/
@[simp]
theorem derivative_brannerHubbard (a b : R) :
    (brannerHubbard a b).derivative = 3 * X ^ 2 - C (3 * a ^ 2) := by
  rw [brannerHubbard_def]; simp [derivative_pow, map_ofNat]

/-- `a` lies in `(brannerHubbard a b).criticalPoints`. -/
theorem mem_criticalPoints_brannerHubbard_self (a b : R) :
    a ∈ (brannerHubbard a b).criticalPoints := by
  rw [mem_criticalPoints, derivative_brannerHubbard]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]; ring

/-- `-a` lies in `(brannerHubbard a b).criticalPoints`. -/
theorem mem_criticalPoints_brannerHubbard_neg (a b : R) :
    -a ∈ (brannerHubbard a b).criticalPoints := by
  rw [mem_criticalPoints, derivative_brannerHubbard]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]; ring

/-- Difference factorization `f_{a,b}(z) - f_{a,b}(w) = (z - w)(z^2 + z w + w^2 - 3 a^2)`. -/
theorem eval_brannerHubbard_sub (a b z w : R) :
    (brannerHubbard a b).eval z - (brannerHubbard a b).eval w =
      (z - w) * (z ^ 2 + z * w + w ^ 2 - 3 * a ^ 2) := by
  simp only [eval_brannerHubbard]; ring

/-- The modified Branner–Hubbard normal form packaged as a `MarkedCubic R` with marked critical
point `a`. -/
noncomputable def markedBrannerHubbard [Nontrivial R] (a b : R) : MarkedCubic R :=
  ⟨brannerHubbard a b, a, natDegree_brannerHubbard a b,
    mem_criticalPoints_brannerHubbard_self a b⟩

theorem markedBrannerHubbard_def [Nontrivial R] (a b : R) :
    markedBrannerHubbard a b =
      ⟨brannerHubbard a b, a, natDegree_brannerHubbard a b,
        mem_criticalPoints_brannerHubbard_self a b⟩ := by
  rfl

@[simp, grind =]
theorem markedBrannerHubbard_poly [Nontrivial R] (a b : R) :
    (markedBrannerHubbard a b).poly = brannerHubbard a b := by
  rfl

@[simp, grind =]
theorem markedBrannerHubbard_crit [Nontrivial R] (a b : R) :
    (markedBrannerHubbard a b).crit = a := by
  rfl

end BrannerHubbard

/-- Over any algebraically closed field of characteristic zero, every marked cubic polynomial is
linearly conjugate to a modified Branner–Hubbard normal form `markedBrannerHubbard a b`. -/
theorem exists_areLinearlyConjugate_markedBrannerHubbard
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (p : MarkedCubic K) :
    ∃ a b : K, p.AreLinearlyConjugate (markedBrannerHubbard a b) := by
  set c₀ := p.poly.coeff 0; set c₁ := p.poly.coeff 1
  set c₂ := p.poly.coeff 2; set c₃ := p.poly.coeff 3
  have hp_eq : p.poly = C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p.poly, p.natDegree_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    ring
  have hc₃ : c₃ ≠ 0 := by
    have hlc : p.poly.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h0 ↦ by
      have h := p.natDegree_eq; rw [h0, natDegree_zero] at h; exact absurd h (by decide)
    rwa [leadingCoeff, p.natDegree_eq] at hlc
  obtain ⟨α, hα_sq⟩ := IsAlgClosed.exists_pow_nat_eq c₃ zero_lt_two
  have hα : α ≠ 0 := fun h0 ↦ hc₃ (by rw [← hα_sq, h0]; norm_num)
  set β := c₂ / (3 * α)
  have hβ_eq : 3 * α * β = c₂ := by dsimp only [β]; field_simp
  have hderiv : 3 * c₃ * p.crit ^ 2 + 2 * c₂ * p.crit + c₁ = 0 := by
    have hr := mem_criticalPoints.mp p.mem_criticalPoints
    rw [hp_eq] at hr
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_X, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_X, add_zero] at hr
    linear_combination hr
  have hc₁ : c₁ = -(3 * α ^ 2 * p.crit ^ 2 + 2 * (3 * α * β) * p.crit) := by
    rw [← hα_sq, ← hβ_eq] at hderiv; linear_combination hderiv
  refine ⟨α * p.crit + β, α * p.poly.eval p.crit + β, α, β, ⟨hα.isUnit, ?_⟩, rfl⟩
  apply Polynomial.funext; intro z
  have heval_p (w : K) : p.poly.eval w = c₃ * w ^ 3 + c₂ * w ^ 2 + c₁ * w + c₀ := by
    rw [hp_eq]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  simp only [markedBrannerHubbard_poly, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    eval_brannerHubbard, heval_p, ← hα_sq, ← hβ_eq, hc₁]
  ring

/-- Over any integral domain of characteristic zero, two modified Branner–Hubbard normal forms
`markedBrannerHubbard a b` and `markedBrannerHubbard a' b'` are linearly conjugate if and only if
`(a, b) = (a', b')` or `(a, b) = (-a', -b')`. -/
theorem areLinearlyConjugate_markedBrannerHubbard_iff
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (a b a' b' : R) :
    (markedBrannerHubbard a b).AreLinearlyConjugate (markedBrannerHubbard a' b') ↔
      (a = a' ∧ b = b') ∨ (a = -a' ∧ b = -b') := by
  constructor
  · rintro ⟨α, β, ⟨hα_unit, hcomp⟩, hcrit⟩
    have hα : α ≠ 0 := hα_unit.ne_zero
    simp only [markedBrannerHubbard_poly, markedBrannerHubbard_crit] at hcomp hcrit
    have heval (z : R) : α * (z ^ 3 - 3 * a ^ 2 * z + 2 * a ^ 3 + b) + β =
        (α * z + β) ^ 3 - 3 * a' ^ 2 * (α * z + β) + 2 * a' ^ 3 + b' := by
      simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_brannerHubbard] using
        congrArg (eval z) hcomp
    have h6 : (6 : R) ≠ 0 := by exact_mod_cast (by decide : (6 : ℕ) ≠ 0)
    have hβ : β = 0 :=
      (mul_eq_zero.mp (show 6 * α ^ 2 * β = 0 by
        linear_combination -(heval 1 + heval (-1) - 2 * heval 0))).resolve_left
        (mul_ne_zero h6 (pow_ne_zero 2 hα))
    have hα3 : α ^ 3 - α = 0 :=
      (mul_eq_zero.mp (show 6 * (α ^ 3 - α) = 0 by
        linear_combination -(heval 2 - 3 * heval 1 + 3 * heval 0 - heval (-1)))).resolve_left h6
    have hα_sq : (α - 1) * (α + 1) = 0 :=
      (mul_eq_zero.mp (show α * ((α - 1) * (α + 1)) = 0 by linear_combination hα3)).resolve_left hα
    have ha_eq : α * a = a' := by simpa [hβ] using hcrit
    have hb_eq : α * b = b' := by
      have ha_ev := heval a; rw [hβ, add_zero, ha_eq] at ha_ev; linear_combination ha_ev
    rcases mul_eq_zero.mp hα_sq with hα1 | hαm1
    · have hα_eq : α = 1 := sub_eq_zero.mp hα1
      exact Or.inl ⟨by simpa [hα_eq] using ha_eq, by simpa [hα_eq] using hb_eq⟩
    · have hα_eq : α = -1 := eq_neg_of_add_eq_zero_left hαm1
      exact Or.inr ⟨by linear_combination -ha_eq + a * hα_eq,
        by linear_combination -hb_eq + b * hα_eq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact MarkedCubic.equivalence_areLinearlyConjugate.refl _
    · refine ⟨-1, 0, ⟨isUnit_one.neg, ?_⟩, by simp⟩
      simp [markedBrannerHubbard_poly, brannerHubbard_def]
      ring

end MarkedCubicAndNormalForm

section VeroneseAndCubicModuli

open AlgebraicGeometry

/-- The quadratic Veronese map `(a, b) ↦ (a^2, a * b, b^2)` from `R²` to `R³`. -/
def veroneseQuad {R : Type*} [CommRing R] (p : Fin 2 → R) : Fin 3 → R :=
  ![p 0 ^ 2, p 0 * p 1, p 1 ^ 2]

theorem veroneseQuad_def {R : Type*} [CommRing R] (p : Fin 2 → R) :
    veroneseQuad p = ![p 0 ^ 2, p 0 * p 1, p 1 ^ 2] := by
  rfl

@[simp, grind =]
theorem veroneseQuad_apply {R : Type*} [CommRing R] (p : Fin 2 → R) (i : Fin 3) :
    veroneseQuad p i = (![p 0 ^ 2, p 0 * p 1, p 1 ^ 2] : Fin 3 → R) i := by
  rfl

/-- `veroneseQuad` is invariant under `(a, b) ↦ (-a, -b)`. -/
@[simp]
theorem veroneseQuad_neg {R : Type*} [CommRing R] (p : Fin 2 → R) :
    veroneseQuad (-p) = veroneseQuad p := by
  ext i; fin_cases i <;> simp [veroneseQuad]

/-- Over an integral domain, two points of `R²` have the same `veroneseQuad` image if and only if
they are equal or negatives of each other. -/
theorem veroneseQuad_eq_iff {R : Type*} [CommRing R] [IsDomain R] (p q : Fin 2 → R) :
    veroneseQuad p = veroneseQuad q ↔ p = q ∨ p = -q := by
  constructor
  · intro h
    have h0 : p 0 ^ 2 = q 0 ^ 2 := by simpa using congrFun h 0
    have h1 : p 0 * p 1 = q 0 * q 1 := by simpa using congrFun h 1
    have h2 : p 1 ^ 2 = q 1 ^ 2 := by simpa using congrFun h 2
    by_cases hzero : p 0 = 0
    · have hq0 : q 0 = 0 := sq_eq_zero_iff.mp (by simpa [hzero] using h0.symm)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hp1 | hp1
      · exact Or.inl (_root_.funext fun i : Fin 2 ↦ by fin_cases i <;> simp [hzero, hq0, hp1])
      · exact Or.inr (_root_.funext fun i : Fin 2 ↦ by fin_cases i <;> simp [hzero, hq0, hp1])
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with hp0 | hp0
      · have hp1 : p 1 = q 1 := mul_left_cancel₀ hzero (by rwa [← hp0] at h1)
        exact Or.inl (_root_.funext fun i : Fin 2 ↦ by fin_cases i <;> simp [hp0, hp1])
      · have hp1 : p 1 = -q 1 := mul_left_cancel₀ hzero (by rw [h1, hp0]; ring)
        exact Or.inr (_root_.funext fun i : Fin 2 ↦ by fin_cases i <;> simp [hp0, hp1])
  · rintro (rfl | rfl)
    · rfl
    · exact veroneseQuad_neg q

/-- Linearly conjugate Branner–Hubbard normal forms have the same `veroneseQuad` image. -/
theorem veroneseQuad_eq_of_areLinearlyConjugate
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {a b a' b' : R}
    (h : (markedBrannerHubbard a b).AreLinearlyConjugate (markedBrannerHubbard a' b')) :
    veroneseQuad ![a, b] = veroneseQuad ![a', b'] := by
  rw [veroneseQuad_eq_iff]
  rcases (areLinearlyConjugate_markedBrannerHubbard_iff a b a' b').mp h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (_root_.funext fun i : Fin 2 ↦ by fin_cases i <;> rfl)

/-- The moduli space `ℳ₃(R)` of marked cubic polynomials realized as `Set.range veroneseQuad` in
`R³`. -/
def cubicModuliSpace (R : Type*) [CommRing R] : Set (Fin 3 → R) :=
  Set.range (veroneseQuad (R := R))

theorem cubicModuliSpace_def (R : Type*) [CommRing R] :
    cubicModuliSpace R = Set.range (veroneseQuad (R := R)) := by
  rfl

@[simp, grind =]
theorem mem_cubicModuliSpace_iff {R : Type*} [CommRing R] {x : Fin 3 → R} :
    x ∈ cubicModuliSpace R ↔ ∃ p : Fin 2 → R, veroneseQuad p = x := by
  rfl

/-- Over an algebraically closed field `K`, `cubicModuliSpace K` equals the affine quadric cone
`x₀ x₂ - x₁² = 0` in `K³`. -/
theorem cubicModuliSpace_eq_zeroLocus {K : Type*} [Field K] [IsAlgClosed K] :
    cubicModuliSpace K = MvPolynomial.zeroLocus K
      (Ideal.span
        {(MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 :
          MvPolynomial (Fin 3) K)}) := by
  ext x; rw [mem_cubicModuliSpace_iff, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_sub, map_mul, map_pow,
    MvPolynomial.aeval_X, sub_eq_zero]
  constructor
  · rintro ⟨p, rfl⟩
    simp only [veroneseQuad_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro hx
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by rw [← hx, hx0, zero_mul])
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x 2) zero_lt_two
      exact ⟨![0, b], _root_.funext fun i : Fin 3 ↦ by fin_cases i <;> simp [hx0, hx1, hb]⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x 0) zero_lt_two
      have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by rw [← ha, h0]; norm_num)
      refine ⟨![a, x 1 / a], _root_.funext fun i : Fin 3 ↦ ?_⟩; fin_cases i
      · exact ha
      · change a * (x 1 / a) = x 1; field_simp
      · change (x 1 / a) ^ 2 = x 2; rw [div_pow, ha]; field_simp; exact hx.symm

/-- Over an algebraically closed field `K`, `cubicModuliSpace K` is Zariski closed in `K³`. -/
theorem isClosed_affineZariski_cubicModuliSpace {K : Type*} [Field K] [IsAlgClosed K] :
    @IsClosed (Fin 3 → K) (affineZariskiTopology K (Fin 3)) (cubicModuliSpace K) := by
  rw [cubicModuliSpace_eq_zeroLocus]; exact isClosed_affineZariski_zeroLocus _

/-- Canonical equivalence identifying `Quotient (markedCubicSetoid K)` with `cubicModuliSpace K`
over any algebraically closed field `K` of characteristic zero. -/
noncomputable def markedCubicQuotEquiv {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    Quotient (markedCubicSetoid K) ≃ cubicModuliSpace K where
  toFun := Quotient.lift
    (fun p ↦
      let h := exists_areLinearlyConjugate_markedBrannerHubbard p
      ⟨veroneseQuad ![h.choose, h.choose_spec.choose],
        mem_cubicModuliSpace_iff.mpr ⟨![h.choose, h.choose_spec.choose], rfl⟩⟩)
    (fun p q hpq ↦ Subtype.ext <| veroneseQuad_eq_of_areLinearlyConjugate <|
      MarkedCubic.equivalence_areLinearlyConjugate.trans
        (MarkedCubic.equivalence_areLinearlyConjugate.symm
          (exists_areLinearlyConjugate_markedBrannerHubbard p).choose_spec.choose_spec)
        (MarkedCubic.equivalence_areLinearlyConjugate.trans hpq
          (exists_areLinearlyConjugate_markedBrannerHubbard q).choose_spec.choose_spec))
  invFun x := Quotient.mk (markedCubicSetoid K)
    (markedBrannerHubbard ((mem_cubicModuliSpace_iff.mp x.2).choose 0)
      ((mem_cubicModuliSpace_iff.mp x.2).choose 1))
  left_inv q := Quotient.inductionOn q fun p ↦ Quotient.sound <| by
    let hp := exists_areLinearlyConjugate_markedBrannerHubbard p
    let y : cubicModuliSpace K :=
      ⟨veroneseQuad ![hp.choose, hp.choose_spec.choose],
        mem_cubicModuliSpace_iff.mpr ⟨![hp.choose, hp.choose_spec.choose], rfl⟩⟩
    refine MarkedCubic.equivalence_areLinearlyConjugate.trans ?_
      (MarkedCubic.equivalence_areLinearlyConjugate.symm hp.choose_spec.choose_spec)
    rw [areLinearlyConjugate_markedBrannerHubbard_iff]
    rcases (veroneseQuad_eq_iff _ _).mp (mem_cubicModuliSpace_iff.mp y.2).choose_spec with h | h
    · exact Or.inl ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · exact Or.inr ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  right_inv x := Subtype.ext <| by
    let u := (mem_cubicModuliSpace_iff.mp x.2).choose
    have hconj := (exists_areLinearlyConjugate_markedBrannerHubbard
      (markedBrannerHubbard (u 0) (u 1))).choose_spec.choose_spec
    have hu : ![u 0, u 1] = u := _root_.funext fun i : Fin 2 ↦ by fin_cases i <;> rfl
    exact (veroneseQuad_eq_of_areLinearlyConjugate hconj).symm.trans
      (hu ▸ (mem_cubicModuliSpace_iff.mp x.2).choose_spec)

@[simp, grind =]
theorem markedCubicQuotEquiv_apply_markedBrannerHubbard
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (a b : K) :
    (markedCubicQuotEquiv
      (Quotient.mk (markedCubicSetoid K) (markedBrannerHubbard a b)) : Fin 3 → K) =
      veroneseQuad ![a, b] :=
  (veroneseQuad_eq_of_areLinearlyConjugate
    (exists_areLinearlyConjugate_markedBrannerHubbard
      (markedBrannerHubbard a b)).choose_spec.choose_spec).symm

@[simp, grind =]
theorem markedCubicQuotEquiv_symm_apply_veroneseQuad
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (p : Fin 2 → K) :
    markedCubicQuotEquiv.symm ⟨veroneseQuad p, mem_cubicModuliSpace_iff.mpr ⟨p, rfl⟩⟩ =
      Quotient.mk (markedCubicSetoid K) (markedBrannerHubbard (p 0) (p 1)) := by
  apply markedCubicQuotEquiv.injective; rw [Equiv.apply_symm_apply]; ext : 1
  rw [markedCubicQuotEquiv_apply_markedBrannerHubbard]
  have hp : ![p 0, p 1] = p := _root_.funext fun i : Fin 2 ↦ by fin_cases i <;> rfl
  rw [hp]

private noncomputable def veronesePullback (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval
    ![MvPolynomial.X (0 : Fin 2) ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]

private lemma aeval_veronesePullback {K : Type*} [CommRing K]
    (p : Fin 2 → K) (F : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval p (veronesePullback K F) = MvPolynomial.aeval (veroneseQuad p) F :=
  AlgHom.congr_fun
    (show (MvPolynomial.aeval p).comp (veronesePullback K) = MvPolynomial.aeval (veroneseQuad p)
      from MvPolynomial.algHom_ext fun i ↦ by
        fin_cases i <;> simp [veronesePullback, veroneseQuad]) F

/-- Over any field `K`, `veroneseQuad` is continuous for the affine Zariski topologies on `K²`
and `K³`. -/
theorem continuous_affineZariski_veroneseQuad {K : Type*} [Field K] :
    @Continuous (Fin 2 → K) (Fin 3 → K)
      (affineZariskiTopology K (Fin 2)) (affineZariskiTopology K (Fin 3)) veroneseQuad := by
  let _ : TopologicalSpace (Fin 2 → K) := affineZariskiTopology K (Fin 2)
  let _ : TopologicalSpace (Fin 3 → K) := affineZariskiTopology K (Fin 3)
  rw [continuous_iff_isClosed]; intro S hS
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp hS
  have hpre : veroneseQuad ⁻¹' MvPolynomial.zeroLocus K I =
      MvPolynomial.zeroLocus K (I.map (veronesePullback K).toRingHom) := by
    ext p; simp only [Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff]
    refine ⟨fun hp G hG ↦ ?_,
      fun hp F hF ↦ by rw [← aeval_veronesePullback]; exact hp _ (Ideal.mem_map_of_mem _ hF)⟩
    have hle :
        I.map (veronesePullback K).toRingHom ≤ RingHom.ker (MvPolynomial.aeval p).toRingHom :=
      Ideal.map_le_iff_le_comap.mpr fun F hF ↦ by
        simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_veronesePullback]
        exact hp F hF
    exact hle hG
  rw [hpre]; exact isClosed_affineZariski_zeroLocus _

/-- The locus in `cubicModuliSpace R` where the marked critical point `a` is strictly
`(k, n)`-preperiodic under `brannerHubbard a b`. -/
def cubicStrictlyPreperiodicSet (R : Type*) [CommRing R] (k n : ℕ) : Set (Fin 3 → R) :=
  {x ∈ cubicModuliSpace R | ∃ a b : R, veroneseQuad ![a, b] = x ∧
    Function.IsStrictlyPreperiodicPt (brannerHubbard a b).eval k n a}

theorem cubicStrictlyPreperiodicSet_def (R : Type*) [CommRing R] (k n : ℕ) :
    cubicStrictlyPreperiodicSet R k n =
      {x ∈ cubicModuliSpace R | ∃ a b : R, veroneseQuad ![a, b] = x ∧
        Function.IsStrictlyPreperiodicPt (brannerHubbard a b).eval k n a} := by
  rfl

@[simp, grind =]
theorem mem_cubicStrictlyPreperiodicSet_iff {R : Type*} [CommRing R] {k n : ℕ} {x : Fin 3 → R} :
    x ∈ cubicStrictlyPreperiodicSet R k n ↔
      x ∈ cubicModuliSpace R ∧ ∃ a b : R, veroneseQuad ![a, b] = x ∧
        Function.IsStrictlyPreperiodicPt (brannerHubbard a b).eval k n a := by
  rfl

/-- `cubicStrictlyPreperiodicSet R k n` is contained in `cubicModuliSpace R`. -/
theorem cubicStrictlyPreperiodicSet_subset_cubicModuliSpace
    (R : Type*) [CommRing R] (k n : ℕ) :
    cubicStrictlyPreperiodicSet R k n ⊆ cubicModuliSpace R := fun _ hx ↦
  (mem_cubicStrictlyPreperiodicSet_iff.mp hx).1

/-- Over a characteristic-zero integral domain `R`, `veroneseQuad ![a, b]` lies in
`cubicStrictlyPreperiodicSet R k n` iff `a` is strictly `(k, n)`-preperiodic under
`brannerHubbard a b`. -/
theorem mem_cubicStrictlyPreperiodicSet_veroneseQuad_iff
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (k n : ℕ) (a b : R) :
    veroneseQuad ![a, b] ∈ cubicStrictlyPreperiodicSet R k n ↔
      Function.IsStrictlyPreperiodicPt (brannerHubbard a b).eval k n a := by
  rw [mem_cubicStrictlyPreperiodicSet_iff]
  refine ⟨fun ⟨_, a', b', hveq, hstrict⟩ ↦ ?_,
    fun hstrict ↦ ⟨mem_cubicModuliSpace_iff.mpr ⟨![a, b], rfl⟩, a, b, rfl, hstrict⟩⟩
  rcases (veroneseQuad_eq_iff ![a', b'] ![a, b]).mp hveq with h | h
  · have ha : a' = a := by simpa using congrFun h 0
    have hb : b' = b := by simpa using congrFun h 1
    rwa [← ha, ← hb]
  · have ha : a' = -a := by simpa using congrFun h 0
    have hb : b' = -b := by simpa using congrFun h 1
    exact (MarkedCubic.areLinearlyConjugate_preserves_isStrictlyPreperiodicPt
      ((areLinearlyConjugate_markedBrannerHubbard_iff a' b' a b).mpr (Or.inr ⟨ha, hb⟩)) k n).mp
      hstrict

/-- The `(k, n)`-preperiodic curve `Σ_{k,n}` in `cubicModuliSpace K`, defined as the affine Zariski
closure in `K³` of `cubicStrictlyPreperiodicSet K k n`. -/
noncomputable def cubicPreperiodicCurve (K : Type*) [Field K] (k n : ℕ) : Set (Fin 3 → K) :=
  @closure (Fin 3 → K) (affineZariskiTopology K (Fin 3)) (cubicStrictlyPreperiodicSet K k n)

theorem cubicPreperiodicCurve_def (K : Type*) [Field K] (k n : ℕ) :
    cubicPreperiodicCurve K k n =
      @closure (Fin 3 → K) (affineZariskiTopology K (Fin 3))
        (cubicStrictlyPreperiodicSet K k n) := by
  rfl

/-- Every `cubicPreperiodicCurve K k n` is Zariski closed in `K³`. -/
theorem isClosed_affineZariski_cubicPreperiodicCurve (K : Type*) [Field K] (k n : ℕ) :
    @IsClosed (Fin 3 → K) (affineZariskiTopology K (Fin 3)) (cubicPreperiodicCurve K k n) := by
  let _ : TopologicalSpace (Fin 3 → K) := affineZariskiTopology K (Fin 3)
  rw [cubicPreperiodicCurve_def]
  exact isClosed_closure

/-- Over an algebraically closed field `K`, `cubicPreperiodicCurve K k n` is contained in
`cubicModuliSpace K`. -/
theorem cubicPreperiodicCurve_subset_cubicModuliSpace
    (K : Type*) [Field K] [IsAlgClosed K] (k n : ℕ) :
    cubicPreperiodicCurve K k n ⊆ cubicModuliSpace K := by
  let _ : TopologicalSpace (Fin 3 → K) := affineZariskiTopology K (Fin 3)
  rw [cubicPreperiodicCurve_def]
  exact closure_minimal (cubicStrictlyPreperiodicSet_subset_cubicModuliSpace K k n)
    isClosed_affineZariski_cubicModuliSpace

/-- **Milnor's cubic preperiodic curve conjecture over a field `K`** (Milnor 2009; Buff, Epstein,
and Koch, *Amer. J. Math.* 144 (2022), 1485–1509): for every `k ≥ 0` and `n > 0`, the preperiodic
curve `cubicPreperiodicCurve K k n` (`Σ_{k,n}`) is Zariski irreducible. -/
def MilnorCubicPreperiodicConjectureFor (K : Type*) [Field K] : Prop :=
  ∀ k n : ℕ, 0 < n →
    @IsIrreducible (Fin 3 → K) (affineZariskiTopology K (Fin 3)) (cubicPreperiodicCurve K k n)

theorem milnorCubicPreperiodicConjectureFor_def (K : Type*) [Field K] :
    MilnorCubicPreperiodicConjectureFor K =
      (∀ k n : ℕ, 0 < n →
        @IsIrreducible (Fin 3 → K) (affineZariskiTopology K (Fin 3))
          (cubicPreperiodicCurve K k n)) := by
  rfl

@[simp, grind =]
theorem milnorCubicPreperiodicConjectureFor_iff (K : Type*) [Field K] :
    MilnorCubicPreperiodicConjectureFor K ↔
      ∀ k n : ℕ, 0 < n →
        @IsIrreducible (Fin 3 → K) (affineZariskiTopology K (Fin 3))
          (cubicPreperiodicCurve K k n) := by
  rfl

/-- **Milnor's cubic preperiodic curve conjecture over `ℂ`** (Milnor, *Complex Dynamics*, 2009;
Buff, Epstein, and Koch, *Amer. J. Math.* 144 (2022), 1485–1509): for all integers `k ≥ 0` and
`n > 0`, the preperiodic curve `Σ_{k,n} ⊂ ℳ₃` (`cubicPreperiodicCurve ℂ k n`) is Zariski
irreducible. -/
def MilnorCubicPreperiodicConjecture : Prop := MilnorCubicPreperiodicConjectureFor ℂ

theorem milnorCubicPreperiodicConjecture_def :
    MilnorCubicPreperiodicConjecture = MilnorCubicPreperiodicConjectureFor ℂ := by
  rfl

@[simp, grind =]
theorem milnorCubicPreperiodicConjecture_iff :
    MilnorCubicPreperiodicConjecture ↔
      ∀ k n : ℕ, 0 < n →
        @IsIrreducible (Fin 3 → ℂ) (affineZariskiTopology ℂ (Fin 3))
          (cubicPreperiodicCurve ℂ k n) := by
  rfl

/-- Conditional specialization of `MilnorCubicPreperiodicConjecture` to `(k, n)` with `0 < n`. -/
theorem MilnorCubicPreperiodicConjecture.isIrreducible
    (h : MilnorCubicPreperiodicConjecture) {k n : ℕ} (hn : 0 < n) :
    @IsIrreducible (Fin 3 → ℂ) (affineZariskiTopology ℂ (Fin 3))
      (cubicPreperiodicCurve ℂ k n) :=
  milnorCubicPreperiodicConjecture_iff.mp h k n hn

end VeroneseAndCubicModuli

end Polynomial
