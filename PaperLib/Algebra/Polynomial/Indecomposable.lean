module

public import Mathlib.RingTheory.Polynomial.Dickson

import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Polynomial Decomposability and Dickson Leading Coefficients

This module develops polynomial decomposability and indecomposability (`Polynomial.IsDecomposable`,
`Polynomial.IsIndecomposable`) over commutative semirings and commutative rings, establishes
invariance under ring isomorphisms and invertible affine transformations together with prime-degree
indecomposability, and derives the functional equation, infinite-field uniqueness, combinatorial
binomial expansion, and top-five unshifted and affine-shifted leading-coefficient formulas for
first-kind Dickson polynomials (`Polynomial.dickson 1 a d`), building directly on
`TauCeti.RingTheory.Polynomial.Dickson` and `PaperLib.NumberTheory.AlgebraicIntegers.PowerSum`.

## Main declarations

- `Polynomial.IsDecomposable`, `Polynomial.IsIndecomposable`: polynomial decomposability into
  factors of natural degree at least $2$, and indecomposability as its negation.
- `Polynomial.IsDecomposable.four_le_natDegree`, `Polynomial.IsIndecomposable.of_natDegree_lt_four`,
  `Polynomial.IsIndecomposable.of_prime_natDegree`: degree lower bounds and prime-degree
  indecomposability over commutative semirings without zero divisors.
- `Polynomial.isDecomposable_mapEquiv_iff`, `Polynomial.isIndecomposable_mapEquiv_iff`,
  `Polynomial.isDecomposable_C_mul_comp_X_add_C_add_C_iff`,
  `Polynomial.isIndecomposable_C_mul_comp_X_add_C_add_C_iff`: invariance under ring isomorphisms
  and invertible affine transformations.
- `Polynomial.dickson_one_eval_add_mul_inv`, `Polynomial.dickson_one_eval_units_add_inv`,
  `Polynomial.dickson_one_eval_add_div`, `Polynomial.eq_dickson_one_of_eval_add_div`: functional
  equations and infinite-field uniqueness for `Polynomial.dickson 1 a d`.
- `Polynomial.dvd_mul_choose_sub_dickson`, `Polynomial.dickson_one_eq_sum`,
  `Polynomial.dickson_one_eq_sum_div`, `Polynomial.coeff_dickson_one_eq_choose`: exact binomial
  divisibility and closed-form combinatorial expansion of `Polynomial.dickson 1 a d`.
- `Polynomial.coeff_dickson_one_self`, `Polynomial.coeff_dickson_one_sub_odd`,
  `Polynomial.coeff_dickson_one_sub_one`, `Polynomial.coeff_dickson_one_sub_two`,
  `Polynomial.coeff_dickson_one_sub_three`, `Polynomial.coeff_dickson_one_sub_four`,
  `Polynomial.two_mul_coeff_dickson_one_sub_four`, `Polynomial.six_mul_coeff_dickson_one_sub_six`,
  `Polynomial.coeff_affine_dickson_self`, `Polynomial.coeff_affine_dickson_sub_one`,
  `Polynomial.coeff_affine_dickson_sub_two`, `Polynomial.coeff_affine_dickson_sub_three`,
  `Polynomial.coeff_affine_dickson_sub_four`,
  `Polynomial.seven_hundred_twenty_mul_coeff_dickson_comp_sub_six`: unshifted and affine-shifted
  leading-coefficient formulas for `Polynomial.dickson 1 a d`.
-/

@[expose] public section

open scoped BigOperators

namespace Polynomial

section DecomposabilitySemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A polynomial $f \in R[X]$ over a commutative semiring $R$ is decomposable if $f = g \circ h$
for some polynomials $g, h \in R[X]$ of natural degree at least $2$. -/
def IsDecomposable (f : R[X]) : Prop :=
  ∃ g h : R[X], 2 ≤ g.natDegree ∧ 2 ≤ h.natDegree ∧ f = g.comp h

/-- Definitional unfolding of `Polynomial.IsDecomposable`. -/
lemma isDecomposable_def (f : R[X]) :
    f.IsDecomposable = ∃ g h : R[X], 2 ≤ g.natDegree ∧ 2 ≤ h.natDegree ∧ f = g.comp h :=
  rfl

/-- A polynomial $f \in R[X]$ over a commutative semiring $R$ is indecomposable if it is not
decomposable, i.e., it cannot be written as $g \circ h$ with $\deg g \ge 2$ and $\deg h \ge 2$. -/
def IsIndecomposable (f : R[X]) : Prop :=
  ¬ f.IsDecomposable

/-- Definitional unfolding of `Polynomial.IsIndecomposable`. -/
lemma isIndecomposable_def (f : R[X]) :
    f.IsIndecomposable = ¬ f.IsDecomposable :=
  rfl

/-- Logical characterization of `Polynomial.IsDecomposable`. -/
@[simp, grind =]
lemma isDecomposable_iff (f : R[X]) :
    f.IsDecomposable ↔ ∃ g h : R[X], 2 ≤ g.natDegree ∧ 2 ≤ h.natDegree ∧ f = g.comp h :=
  Iff.rfl

/-- Logical characterization of `Polynomial.IsIndecomposable`. -/
@[simp, grind =]
lemma isIndecomposable_iff (f : R[X]) :
    f.IsIndecomposable ↔ ¬ f.IsDecomposable :=
  Iff.rfl

/-- Over a commutative semiring $R$, $f \in R[X]$ is indecomposable if and only if
$f \neq g \circ h$ for all $g, h \in R[X]$ with `2 ≤ g.natDegree` and `2 ≤ h.natDegree`. -/
lemma isIndecomposable_iff_forall (f : R[X]) :
    f.IsIndecomposable ↔
      ∀ g h : R[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h := by
  simp only [isIndecomposable_iff, isDecomposable_iff, not_exists, not_and]

/-- Over a commutative semiring $R$ without zero divisors, every decomposable polynomial
$f \in R[X]$ satisfies `4 ≤ f.natDegree`. -/
lemma IsDecomposable.four_le_natDegree [NoZeroDivisors R] {f : R[X]} (hf : f.IsDecomposable) :
    4 ≤ f.natDegree := by
  rcases hf with ⟨g, h, hg, hh, rfl⟩
  rw [natDegree_comp]
  exact Nat.mul_le_mul hg hh

/-- Over a commutative semiring $R$ without zero divisors, every decomposable polynomial
$f \in R[X]$ is nonzero. -/
lemma IsDecomposable.ne_zero [NoZeroDivisors R] {f : R[X]} (hf : f.IsDecomposable) :
    f ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (lt_of_lt_of_le (by norm_num) hf.four_le_natDegree)

/-- Over a commutative semiring $R$ without zero divisors, every polynomial $f \in R[X]$ with
`f.natDegree < 4` is indecomposable. -/
lemma IsIndecomposable.of_natDegree_lt_four [NoZeroDivisors R] {f : R[X]}
    (hf : f.natDegree < 4) : f.IsIndecomposable :=
  fun hdec ↦ absurd hdec.four_le_natDegree (not_le.mpr hf)

/-- Over a commutative semiring $R$ without zero divisors, every constant polynomial `C c` is
indecomposable. -/
lemma isIndecomposable_C [NoZeroDivisors R] (c : R) : (C c).IsIndecomposable :=
  IsIndecomposable.of_natDegree_lt_four (by simp)

/-- Over a commutative semiring $R$ without zero divisors, the zero polynomial $0 \in R[X]$ is
indecomposable. -/
lemma isIndecomposable_zero [NoZeroDivisors R] : (0 : R[X]).IsIndecomposable :=
  IsIndecomposable.of_natDegree_lt_four (by simp)

/-- Over a commutative semiring $R$ without zero divisors, the indeterminate $X \in R[X]$ is
indecomposable. -/
lemma isIndecomposable_X [NoZeroDivisors R] : (X : R[X]).IsIndecomposable :=
  IsIndecomposable.of_natDegree_lt_four (natDegree_X_le.trans_lt (by norm_num))

/-- Transport of `Polynomial.IsDecomposable` across a ring isomorphism `e : R ≃+* S`. -/
lemma IsDecomposable.mapEquiv {f : R[X]} (hf : f.IsDecomposable) (e : R ≃+* S) :
    (f.mapEquiv e).IsDecomposable := by
  rcases hf with ⟨g, h, hg, hh, rfl⟩
  refine ⟨g.mapEquiv e, h.mapEquiv e, ?_, ?_, by simp [Polynomial.mapEquiv_apply, map_comp]⟩
  · rwa [Polynomial.mapEquiv_apply, natDegree_map_eq_of_injective e.injective]
  · rwa [Polynomial.mapEquiv_apply, natDegree_map_eq_of_injective e.injective]

/-- Equivalence of `Polynomial.IsDecomposable` under `Polynomial.mapEquiv`. -/
lemma isDecomposable_mapEquiv_iff (f : R[X]) (e : R ≃+* S) :
    (f.mapEquiv e).IsDecomposable ↔ f.IsDecomposable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have h' := h.mapEquiv e.symm
  rwa [show (f.mapEquiv e).mapEquiv e.symm = f by ext n; simp [Polynomial.mapEquiv_apply]] at h'

/-- Transport of `Polynomial.IsIndecomposable` across a ring isomorphism `e : R ≃+* S`. -/
lemma IsIndecomposable.mapEquiv {f : R[X]} (hf : f.IsIndecomposable) (e : R ≃+* S) :
    (f.mapEquiv e).IsIndecomposable :=
  (isDecomposable_mapEquiv_iff f e).not.mpr hf

/-- Equivalence of `Polynomial.IsIndecomposable` under `Polynomial.mapEquiv`. -/
lemma isIndecomposable_mapEquiv_iff (f : R[X]) (e : R ≃+* S) :
    (f.mapEquiv e).IsIndecomposable ↔ f.IsIndecomposable := by
  simp only [isIndecomposable_iff, isDecomposable_mapEquiv_iff]

/-- Every polynomial $f \in R[X]$ of prime `natDegree` over a commutative semiring without zero
divisors is indecomposable. -/
theorem IsIndecomposable.of_prime_natDegree [NoZeroDivisors R]
    {f : R[X]} (hf : Nat.Prime f.natDegree) : f.IsIndecomposable := by
  rintro ⟨g, h, hg, hh, rfl⟩
  rw [natDegree_comp] at hf
  rcases Nat.Prime.eq_one_or_self_of_dvd hf g.natDegree ⟨h.natDegree, rfl⟩ with h1 | hself
  · omega
  · have hmul : g.natDegree * 1 = g.natDegree * h.natDegree := by rw [mul_one, ← hself]
    have hh1 : 1 = h.natDegree := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    omega

/-- Positive witness for `Polynomial.IsDecomposable` over any nontrivial commutative semiring $R$:
$X^4 = (X^2) \circ (X^2)$ is decomposable. -/
theorem isDecomposable_X_pow_four [Nontrivial R] : (X ^ 4 : R[X]).IsDecomposable :=
  ⟨X ^ 2, X ^ 2, by simp, by simp, by simp [← pow_mul]⟩

/-- Negative witness for `Polynomial.IsIndecomposable` over any nontrivial commutative semiring $R$:
$X^4 \in R[X]$ is not indecomposable. -/
theorem not_isIndecomposable_X_pow_four [Nontrivial R] : ¬ (X ^ 4 : R[X]).IsIndecomposable :=
  not_not.mpr isDecomposable_X_pow_four

/-- Positive witness for `Polynomial.IsIndecomposable` over any nontrivial commutative semiring $R$
without zero divisors: $X^3 \in R[X]$ is indecomposable. -/
theorem isIndecomposable_X_cubed [Nontrivial R] [NoZeroDivisors R] :
    (X ^ 3 : R[X]).IsIndecomposable :=
  IsIndecomposable.of_prime_natDegree (by rw [natDegree_X_pow]; decide)

/-- Negative witness for `Polynomial.IsDecomposable` over any nontrivial commutative semiring $R$
without zero divisors: $X^3 \in R[X]$ is not decomposable. -/
theorem not_isDecomposable_X_cubed [Nontrivial R] [NoZeroDivisors R] :
    ¬ (X ^ 3 : R[X]).IsDecomposable :=
  isIndecomposable_X_cubed

/-- Non-vacuity witness for `Polynomial.IsDecomposable` over any nontrivial commutative semiring. -/
theorem exists_isDecomposable [Nontrivial R] : ∃ f : R[X], f.IsDecomposable :=
  ⟨X ^ 4, isDecomposable_X_pow_four⟩

/-- Non-tautology witness for `Polynomial.IsDecomposable` over any nontrivial commutative semiring
without zero divisors. -/
theorem exists_not_isDecomposable [Nontrivial R] [NoZeroDivisors R] :
    ∃ f : R[X], ¬ f.IsDecomposable :=
  ⟨X ^ 3, not_isDecomposable_X_cubed⟩

/-- Non-vacuity witness for `Polynomial.IsIndecomposable` over any nontrivial commutative semiring
without zero divisors. -/
theorem exists_isIndecomposable [Nontrivial R] [NoZeroDivisors R] :
    ∃ f : R[X], f.IsIndecomposable :=
  ⟨X ^ 3, isIndecomposable_X_cubed⟩

/-- Non-tautology witness for `Polynomial.IsIndecomposable` over any nontrivial commutative
semiring. -/
theorem exists_not_isIndecomposable [Nontrivial R] : ∃ f : R[X], ¬ f.IsIndecomposable :=
  ⟨X ^ 4, not_isIndecomposable_X_pow_four⟩

end DecomposabilitySemiring

section DecomposabilityRing

variable {R : Type*} [CommRing R]

private lemma comp_X_add_C_cancel (f : R[X]) (b : R) :
    (f.comp (X + C b)).comp (X + C (-b)) = f := by
  rw [comp_assoc]
  simp

/-- Right-composing with a translation $X + b$ preserves `Polynomial.IsDecomposable`. -/
theorem isDecomposable_comp_X_add_C_iff (f : R[X]) (b : R) :
    (f.comp (X + C b)).IsDecomposable ↔ f.IsDecomposable := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, h, hg, hh, heq⟩
    exact ⟨g, h.comp (X + C (-b)), hg, by rwa [← taylor_apply, natDegree_taylor],
      by rw [← comp_assoc, ← heq, comp_X_add_C_cancel]⟩
  · rintro ⟨g, h, hg, hh, rfl⟩
    exact ⟨g, h.comp (X + C b), hg, by rwa [← taylor_apply, natDegree_taylor], by rw [comp_assoc]⟩

/-- Right-composing with a translation $X + b$ preserves `Polynomial.IsIndecomposable`. -/
theorem isIndecomposable_comp_X_add_C_iff (f : R[X]) (b : R) :
    (f.comp (X + C b)).IsIndecomposable ↔ f.IsIndecomposable := by
  simp only [isIndecomposable_iff, isDecomposable_comp_X_add_C_iff]

/-- Adding a constant $C(c)$ preserves `Polynomial.IsDecomposable`. -/
theorem isDecomposable_add_C_iff (f : R[X]) (c : R) :
    (f + C c).IsDecomposable ↔ f.IsDecomposable := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, h, hg, hh, heq⟩
    exact ⟨g + C (-c), h, by rwa [natDegree_add_C], hh,
      by rw [add_comp, C_comp, ← heq]; simp [add_assoc]⟩
  · rintro ⟨g, h, hg, hh, rfl⟩
    exact ⟨g + C c, h, by rwa [natDegree_add_C], hh, by rw [add_comp, C_comp]⟩

/-- Adding a constant $C(c)$ preserves `Polynomial.IsIndecomposable`. -/
theorem isIndecomposable_add_C_iff (f : R[X]) (c : R) :
    (f + C c).IsIndecomposable ↔ f.IsIndecomposable := by
  simp only [isIndecomposable_iff, isDecomposable_add_C_iff]

/-- Left-multiplying by $C(\alpha)$ for a unit $\alpha \in R$ preserves
`Polynomial.IsDecomposable`. -/
theorem isDecomposable_C_mul_iff {α : R} (hα : IsUnit α) (f : R[X]) :
    (C α * f).IsDecomposable ↔ f.IsDecomposable := by
  obtain ⟨u, rfl⟩ := hα
  refine ⟨?_, ?_⟩
  · rintro ⟨g, h, hg, hh, heq⟩
    exact ⟨C (↑u⁻¹ : R) * g, h, by rwa [natDegree_C_mul_of_isUnit u⁻¹.isUnit], hh,
      by rw [C_mul_comp, ← heq, ← mul_assoc, ← C_mul]; simp⟩
  · rintro ⟨g, h, hg, hh, rfl⟩
    exact ⟨C (u : R) * g, h, by rwa [natDegree_C_mul_of_isUnit u.isUnit], hh,
      by rw [C_mul_comp]⟩

/-- Left-multiplying by $C(\alpha)$ for a unit $\alpha \in R$ preserves
`Polynomial.IsIndecomposable`. -/
theorem isIndecomposable_C_mul_iff {α : R} (hα : IsUnit α) (f : R[X]) :
    (C α * f).IsIndecomposable ↔ f.IsIndecomposable := by
  simp only [isIndecomposable_iff, isDecomposable_C_mul_iff hα]

/-- Over any commutative ring $R$, an invertible affine transformation
$f(X) \mapsto \alpha f(X + b) + c$ ($\alpha \in R^\times$) preserves polynomial decomposability. -/
theorem isDecomposable_C_mul_comp_X_add_C_add_C_iff {α : R} (hα : IsUnit α)
    (f : R[X]) (b c : R) :
    (C α * f.comp (X + C b) + C c).IsDecomposable ↔ f.IsDecomposable := by
  rw [isDecomposable_add_C_iff, isDecomposable_C_mul_iff hα, isDecomposable_comp_X_add_C_iff]

/-- Over any commutative ring $R$, an invertible affine transformation
$f(X) \mapsto \alpha f(X + b) + c$ ($\alpha \in R^\times$) preserves polynomial
indecomposability. -/
theorem isIndecomposable_C_mul_comp_X_add_C_add_C_iff {α : R} (hα : IsUnit α)
    (f : R[X]) (b c : R) :
    (C α * f.comp (X + C b) + C c).IsIndecomposable ↔ f.IsIndecomposable := by
  simp only [isIndecomposable_iff, isDecomposable_C_mul_comp_X_add_C_add_C_iff hα]

end DecomposabilityRing

section DicksonCombinatorialSum

variable {R : Type*} [CommRing R]

private def dicksonChoose : ℕ → ℕ → ℕ
  | 0, 0 => 2
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | 1, _ + 1 => 0
  | n + 2, i + 1 => (n + 1 - i).choose (i + 1) + (n - i).choose i

private lemma dicksonChoose_succ_zero (n : ℕ) : dicksonChoose (n + 1) 0 = 1 := rfl

private lemma dicksonChoose_add_two (n i : ℕ) :
    dicksonChoose (n + 2) (i + 1) = dicksonChoose (n + 1) (i + 1) + dicksonChoose n i := by
  rcases n with _ | _ | n <;> rcases i with _ | i
  · rfl
  · simp [dicksonChoose]
  · simp [dicksonChoose]
  · rcases i with _ | i <;> simp [dicksonChoose]
  · simp [dicksonChoose, Nat.choose_succ_succ]
    omega
  · simp only [dicksonChoose, show n + 3 - (i + 1) = n + 2 - i by omega,
      show n + 2 - (i + 1) = n + 1 - i by omega, show n + 1 - (i + 1) = n - i by omega]
    rcases le_or_gt i n with h | h
    · rw [show n + 2 - i = (n + 1 - i) + 1 by omega,
        Nat.choose_succ_succ (n + 1 - i) (i + 1),
        show n + 1 - i = (n - i) + 1 by omega,
        Nat.choose_succ_succ (n - i) i]
      ring
    · repeat rw [Nat.choose_eq_zero_of_lt (by omega)]

private lemma dicksonChoose_of_gt_half {n i : ℕ} (h : n / 2 < i) :
    dicksonChoose n i = 0 := by
  rcases n with _ | _ | n <;> rcases i with _ | i
  · omega
  · rfl
  · omega
  · rfl
  · omega
  · simp only [dicksonChoose]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

private lemma sub_mul_dicksonChoose {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d / 2) :
    (d - i) * dicksonChoose d i = d * (d - i).choose i := by
  rcases d with _ | _ | n
  · omega
  · have hi0 : i = 0 := by omega
    subst hi0
    simp [dicksonChoose]
  · rcases i with _ | i
    · simp [dicksonChoose]
    · simp only [dicksonChoose, show n + 2 - (i + 1) = n + 1 - i by omega]
      have habs := Nat.add_one_mul_choose_eq (n - i) i
      rw [show n - i + 1 = n + 1 - i by omega] at habs
      have hsum : (n + 1 - i) + (i + 1) = n + 2 := by omega
      calc
        (n + 1 - i) * ((n + 1 - i).choose (i + 1) + (n - i).choose i)
          = (n + 1 - i) * (n + 1 - i).choose (i + 1) +
              (n + 1 - i) * (n - i).choose i := by ring
        _ = (n + 1 - i) * (n + 1 - i).choose (i + 1) +
              (n + 1 - i).choose (i + 1) * (i + 1) := by rw [habs]
        _ = ((n + 1 - i) + (i + 1)) * (n + 1 - i).choose (i + 1) := by ring
        _ = (n + 2) * (n + 1 - i).choose (i + 1) := by rw [hsum]

/-- For every integer $d \ge 1$ and $0 \le i \le \lfloor d / 2 \rfloor$, the integer $d - i$
divides $d \binom{d - i}{i}$ in $\mathbb{N}$. -/
theorem dvd_mul_choose_sub_dickson {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d / 2) :
    (d - i) ∣ d * (d - i).choose i :=
  ⟨dicksonChoose d i, (sub_mul_dicksonChoose hd hi).symm⟩

private lemma dicksonChoose_eq_div {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d / 2) :
    dicksonChoose d i = d * (d - i).choose i / (d - i) := by
  rw [← sub_mul_dicksonChoose hd hi, Nat.mul_div_right _ (by omega : 0 < d - i)]

private lemma dickson_one_eq_sum_dicksonChoose (a : R) :
    ∀ n : ℕ, dickson 1 a n = ∑ i ∈ Finset.range (n / 2 + 1),
      C ((dicksonChoose n i : R) * (-a) ^ i) * X ^ (n - 2 * i)
  | 0 => by simp [dicksonChoose]; norm_num
  | 1 => by simp [dicksonChoose]
  | n + 2 => by
    rw [dickson_add_two, dickson_one_eq_sum_dicksonChoose a (n + 1),
      dickson_one_eq_sum_dicksonChoose a n, show (n + 2) / 2 = n / 2 + 1 by omega]
    have hextend : ∑ i ∈ Finset.range ((n + 1) / 2 + 1),
        C ((dicksonChoose (n + 1) i : R) * (-a) ^ i) * X ^ (n + 1 - 2 * i) =
      ∑ i ∈ Finset.range (n / 2 + 1 + 1),
        C ((dicksonChoose (n + 1) i : R) * (-a) ^ i) * X ^ (n + 1 - 2 * i) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni ↦ ?_
      rw [Finset.mem_range] at hi hni
      rw [dicksonChoose_of_gt_half (by omega), Nat.cast_zero, zero_mul, C_0, zero_mul]
    rw [hextend, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_range_succ' _ (n / 2 + 1), Finset.sum_range_succ' _ (n / 2 + 1),
      dicksonChoose_succ_zero, dicksonChoose_succ_zero]
    simp only [Nat.cast_one, pow_zero, mul_one, mul_zero, Nat.sub_zero, C_1, one_mul, ← pow_succ']
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dicksonChoose_add_two, Nat.cast_add]
    rcases le_or_gt (2 * (i + 1)) (n + 1) with hle | hgt
    · rw [show n + 2 - 2 * (i + 1) = (n + 1 - 2 * (i + 1)) + 1 by omega,
        show n - 2 * i = (n + 1 - 2 * (i + 1)) + 1 by omega,
        show X ^ ((n + 1 - 2 * (i + 1)) + 1) = X * X ^ (n + 1 - 2 * (i + 1)) from pow_succ' X _,
        ← mul_assoc X (C _), mul_comm X (C _), mul_assoc (C _) X,
        ← mul_assoc (C a), ← C_mul, ← sub_mul, ← C_sub]
      congr 2
      ring
    · rw [dicksonChoose_of_gt_half (n := n + 1) (i := i + 1) (by omega), Nat.cast_zero, zero_mul,
        C_0, zero_mul, mul_zero, zero_sub, zero_add,
        show n + 2 - 2 * (i + 1) = n - 2 * i by omega, ← mul_assoc, ← C_mul, ← neg_mul, ← C_neg]
      congr 2
      ring

/-- Functional equation for Dickson polynomials of the first kind over any commutative ring $R$:
if $x y = 1$, then $D_{d, a}(x + a y) = x^d + (a y)^d$ for all $d \in \mathbb{N}$. -/
theorem dickson_one_eval_add_mul_inv (a x y : R) (h : x * y = 1) (d : ℕ) :
    (dickson 1 a d).eval (x + a * y) = x ^ d + (a * y) ^ d :=
  dickson_one_eval_add (by linear_combination a * h) d

/-- Unit specialization of the Dickson functional equation over any commutative ring $R$:
for $u \in R^\times$, $D_{d, a}(u + a u^{-1}) = u^d + (a u^{-1})^d$. -/
theorem dickson_one_eval_units_add_inv (a : R) (u : Rˣ) (d : ℕ) :
    (dickson 1 a d).eval ((u : R) + a * ↑u⁻¹) = (u : R) ^ d + (a * ↑u⁻¹) ^ d :=
  dickson_one_eval_add_mul_inv a (u : R) (↑u⁻¹ : R) u.mul_inv d

/-- Explicit combinatorial expansion of the $d$-th Dickson polynomial of the first kind ($d \ge 1$)
over any commutative ring $R$:
$D_{d, a}(X) = \sum_{i=0}^{\lfloor d/2 \rfloor} \frac{d}{d - i} \binom{d - i}{i} (-a)^i X^{d - 2i},$
where $\frac{d}{d - i} \binom{d - i}{i}$ is the exact natural-number quotient
`d * (d - i).choose i / (d - i)`. -/
theorem dickson_one_eq_sum (a : R) {d : ℕ} (hd : 1 ≤ d) :
    dickson 1 a d = ∑ i ∈ Finset.range (d / 2 + 1),
      C (((d * (d - i).choose i / (d - i) : ℕ) : R) * (-a) ^ i) * X ^ (d - 2 * i) := by
  rw [dickson_one_eq_sum_dicksonChoose]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [dicksonChoose_eq_div hd (by omega)]

/-- At parameter $a = 0$, the $d$-th Dickson polynomial of the first kind ($d \ge 1$) is $X^d$. -/
@[simp]
theorem dickson_one_zero_eq_X_pow : ∀ {d : ℕ}, 1 ≤ d → dickson 1 (0 : R) d = X ^ d
  | 1, _ => by simp
  | 2, _ => by rw [dickson_two]; simp
  | d + 3, _ => by
    rw [show d + 3 = (d + 1) + 2 by omega, dickson_add_two, C_0, zero_mul, sub_zero,
      dickson_one_zero_eq_X_pow (by omega : 1 ≤ d + 2)]
    exact (pow_succ' X (d + 2)).symm

private lemma coeff_dickson_one_internal (a : R) (n k : ℕ) :
    (dickson 1 a n).coeff k =
      if k ≤ n ∧ Even (n - k) then (dicksonChoose n ((n - k) / 2) : R) * (-a) ^ ((n - k) / 2)
      else 0 := by
  rw [dickson_one_eq_sum_dicksonChoose, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ n ∧ Even (n - k)
  · rw [ite_eq_left hk, Finset.sum_eq_single ((n - k) / 2)]
    · obtain ⟨m, hm⟩ := hk.2
      rw [ite_eq_left (by omega)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega)]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    refine ite_eq_right fun heq ↦ hk ?_
    subst heq
    exact ⟨by omega, ⟨i, by omega⟩⟩

/-- Closed-form binomial formula for the coefficient of $X^k$ in `Polynomial.dickson 1 a d` for
$d \ge 1$: vanishes when $k > d$ or $d - k$ is odd, and equals
$\frac{d}{d - i}\binom{d - i}{i} (-a)^i$ when $d - k = 2i$ with $k \le d$. -/
theorem coeff_dickson_one_eq_choose (a : R) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (dickson 1 a d).coeff k =
      if k ≤ d ∧ Even (d - k) then
        ((d * (d - (d - k) / 2).choose ((d - k) / 2) / (d - (d - k) / 2) : ℕ) : R) *
          (-a) ^ ((d - k) / 2)
      else 0 := by
  rw [coeff_dickson_one_internal]
  split_ifs with hk
  · rw [dicksonChoose_eq_div hd (by omega)]
  · rfl

/-- Above degree $d$, all coefficients of `Polynomial.dickson 1 a d` vanish. -/
lemma coeff_dickson_one_of_lt (a : R) {d k : ℕ} (hdk : d < k) :
    (dickson 1 a d).coeff k = 0 := by
  rw [coeff_dickson_one, dicksonOneCoeff_eq_zero_of_lt a hdk]

private lemma natDegree_dickson_one_le (a : R) (d : ℕ) : (dickson 1 a d).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hN ↦ coeff_dickson_one_of_lt a hN

/-- For $d \ge 1$, the degree-$d$ coefficient of `Polynomial.dickson 1 a d` is $1$. -/
theorem coeff_dickson_one_self (a : R) {d : ℕ} (hd : 1 ≤ d) :
    (dickson 1 a d).coeff d = 1 := by
  rw [coeff_dickson_one, dicksonOneCoeff_self a hd]

end DicksonCombinatorialSum

section DicksonLeadingCoeffs

variable {R : Type*} [CommRing R]

/-- For any odd distance $2m + 1 \le d$, the coefficient of $X^{d - (2m + 1)}$ in
`Polynomial.dickson 1 a d` vanishes. -/
lemma coeff_dickson_one_sub_odd (a : R) {d m : ℕ} (hm : 2 * m + 1 ≤ d) :
    (dickson 1 a d).coeff (d - (2 * m + 1)) = 0 := by
  rw [coeff_dickson_one_internal, ite_eq_right]
  rintro ⟨_, k, hk⟩
  omega

/-- For $d \ge 1$, the subleading coefficient of $X^{d - 1}$ in `Polynomial.dickson 1 a d` is
$0$. -/
theorem coeff_dickson_one_sub_one (a : R) {d : ℕ} (hd : 1 ≤ d) :
    (dickson 1 a d).coeff (d - 1) = 0 :=
  coeff_dickson_one_sub_odd a (m := 0) (by omega)

/-- For $d \ge 2$, the coefficient of $X^{d - 2}$ in `Polynomial.dickson 1 a d` is $-d a$. -/
theorem coeff_dickson_one_sub_two (a : R) {d : ℕ} (hd : 2 ≤ d) :
    (dickson 1 a d).coeff (d - 2) = -(d : R) * a := by
  rcases d with _ | _ | n
  · omega
  · omega
  · rw [coeff_dickson_one_internal, ite_eq_left ⟨by omega, ⟨1, by omega⟩⟩,
      show (n + 2 - (n + 2 - 2)) / 2 = 1 by omega]
    simp only [dicksonChoose, Nat.sub_zero, Nat.choose_zero_right, pow_one]
    rw [Nat.choose_one_right]
    push_cast; ring

/-- For $d \ge 3$, the coefficient of $X^{d - 3}$ in `Polynomial.dickson 1 a d` is $0$. -/
theorem coeff_dickson_one_sub_three (a : R) {d : ℕ} (hd : 3 ≤ d) :
    (dickson 1 a d).coeff (d - 3) = 0 :=
  coeff_dickson_one_sub_odd a (m := 1) (by omega)

/-- For $d \ge 4$, the coefficient of $X^{d - 4}$ in `Polynomial.dickson 1 a d` equals
$(\binom{d - 2}{2} + d - 3) a^2$, hence satisfies
$2 \cdot [X^{d - 4}] D_{d, a}(X) = d(d - 3) a^2$. -/
theorem coeff_dickson_one_sub_four (a : R) {d : ℕ} (hd : 4 ≤ d) :
    (dickson 1 a d).coeff (d - 4) =
      (((d - 2).choose 2 + (d - 3) : ℕ) : R) * a ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [coeff_dickson_one_internal, ite_eq_left ⟨by omega, ⟨2, by omega⟩⟩,
    show (4 + n - (4 + n - 4)) / 2 = 2 by omega, show 4 + n = (n + 2) + 2 by omega]
  simp only [dicksonChoose, show n + 2 + 1 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega,
    show n + 2 + 2 - 2 = n + 2 by omega, show n + 2 + 2 - 3 = n + 1 by omega,
    Nat.choose_one_right]
  ring

private lemma two_mul_cast_choose_two (n : ℕ) :
    2 * (n.choose 2 : R) = (n : R) * ((n : R) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast; ring

private lemma six_mul_cast_choose_three (n : ℕ) :
    6 * (n.choose 3 : R) = (n : R) * ((n : R) - 1) * ((n : R) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, ih,
      show (6 : R) * (n.choose 2 : R) = 3 * (2 * (n.choose 2 : R)) by ring,
      two_mul_cast_choose_two]
    push_cast; ring

private lemma twenty_four_mul_cast_choose_four (n : ℕ) :
    24 * (n.choose 4 : R) = (n : R) * ((n : R) - 1) * ((n : R) - 2) * ((n : R) - 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, ih,
      show (24 : R) * (n.choose 3 : R) = 4 * (6 * (n.choose 3 : R)) by ring,
      six_mul_cast_choose_three]
    push_cast; ring

private lemma seven_hundred_twenty_mul_cast_choose_six (n : ℕ) :
    720 * (n.choose 6 : R) =
      (n : R) * ((n : R) - 1) * ((n : R) - 2) * ((n : R) - 3) * ((n : R) - 4) * ((n : R) - 5) := by
  have h5 : ∀ m : ℕ, 120 * (m.choose 5 : R) =
      (m : R) * ((m : R) - 1) * ((m : R) - 2) * ((m : R) - 3) * ((m : R) - 4) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, ihm,
        show (120 : R) * (m.choose 4 : R) = 5 * (24 * (m.choose 4 : R)) by ring,
        twenty_four_mul_cast_choose_four]
      push_cast; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, ih,
      show (720 : R) * (n.choose 5 : R) = 6 * (120 * (n.choose 5 : R)) by ring, h5]
    push_cast; ring

/-- Cleared-denominator identity $2 \cdot [X^{d - 4}] D_{d, a}(X) = d(d - 3) a^2$ for $d \ge 4$. -/
theorem two_mul_coeff_dickson_one_sub_four (a : R) {d : ℕ} (hd : 4 ≤ d) :
    2 * (dickson 1 a d).coeff (d - 4) = (d : R) * ((d : R) - 3) * a ^ 2 := by
  rw [coeff_dickson_one_sub_four a hd, Nat.cast_add, ← mul_assoc, mul_add,
    two_mul_cast_choose_two, Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_sub (by omega : 3 ≤ d)]
  push_cast; ring

/-- For $d \ge 5$, the coefficient of $X^{d - 5}$ in `Polynomial.dickson 1 a d` vanishes. -/
lemma coeff_dickson_one_sub_five (a : R) {d : ℕ} (hd : 5 ≤ d) :
    (dickson 1 a d).coeff (d - 5) = 0 :=
  coeff_dickson_one_sub_odd a (m := 2) (by omega)

/-- Cleared-denominator identity $6 \cdot [X^{d - 6}] D_{d, a}(X) = -d(d - 4)(d - 5) a^3$ for
$d \ge 6$. -/
theorem six_mul_coeff_dickson_one_sub_six (a : R) {d : ℕ} (hd : 6 ≤ d) :
    6 * (dickson 1 a d).coeff (d - 6) =
      -(d : R) * ((d : R) - 4) * ((d : R) - 5) * a ^ 3 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [coeff_dickson_one_internal, ite_eq_left ⟨by omega, ⟨3, by omega⟩⟩,
    show (6 + n - (6 + n - 6)) / 2 = 3 by omega, show 6 + n = (n + 4) + 2 by omega]
  simp only [dicksonChoose, show n + 4 + 1 - 2 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega]
  rw [Nat.cast_add, ← mul_assoc, mul_add, six_mul_cast_choose_three,
    show (6 : R) * ((n + 2).choose 2 : R) = 3 * (2 * ((n + 2).choose 2 : R)) by ring,
    two_mul_cast_choose_two]
  push_cast; ring

end DicksonLeadingCoeffs

section DicksonAffineShiftCoeffs

variable {R : Type*} [CommRing R]

private lemma coeff_comp_X_add_C_sub (f : R[X]) {d : ℕ} (hdeg : f.natDegree ≤ d) (b : R)
    {k : ℕ} (hk : k ≤ d) :
    (f.comp (X + C b)).coeff (d - k) =
      ∑ m ∈ Finset.range (k + 1),
        ((d - m).choose (k - m) : R) * f.coeff (d - m) * b ^ (k - m) := by
  have htay : (f.comp (X + C b)).coeff (d - k) = (hasseDeriv (d - k) f).eval b := by
    rw [← taylor_apply, taylor_coeff]
  rw [htay, eval_eq_sum_range' (n := k + 1)]
  · symm
    refine Finset.sum_bij (fun m _ ↦ k - m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun m hm ↦ ?_)
    · rw [Finset.mem_range] at hm ⊢; omega
    · rw [Finset.mem_range] at hm₁ hm₂; omega
    · rw [Finset.mem_range] at hj
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Finset.mem_range] at hm
      have hsymm : (d - m).choose (k - m) = (d - m).choose (d - k) := by
        rw [← Nat.choose_symm (by omega : d - k ≤ d - m), show d - m - (d - k) = k - m by omega]
      rw [hasseDeriv_coeff, show k - m + (d - k) = d - m by omega, hsymm, mul_assoc]
  · by_cases hf0 : hasseDeriv (d - k) f = 0
    · rw [hf0, natDegree_zero]; omega
    · have hle := natDegree_hasseDeriv_le f (d - k); omega

/-- Leading degree-$d$ coefficient of an affine-transformed Dickson polynomial
$\alpha D_{d, a}(X + b) + c$ for $d \ge 1$. -/
theorem coeff_affine_dickson_self (α a b c : R) {d : ℕ} (hd : 1 ≤ d) :
    (C α * (dickson 1 a d).comp (X + C b) + C c).coeff d = α := by
  have hc := coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 0) (by omega)
  rw [Nat.sub_zero] at hc
  rw [coeff_add, coeff_C, ite_eq_right (by omega : d ≠ 0), add_zero, coeff_C_mul, hc]
  simp [dicksonOneCoeff_self a hd]

/-- Coefficient of $X^{d - 1}$ in $\alpha D_{d, a}(X + b) + c$ for $d \ge 2$: equals
$\alpha d b$. -/
theorem coeff_affine_dickson_sub_one (α a b c : R) {d : ℕ} (hd : 2 ≤ d) :
    (C α * (dickson 1 a d).comp (X + C b) + C c).coeff (d - 1) = α * (d : R) * b := by
  rw [coeff_add, coeff_C, ite_eq_right (by omega : d - 1 ≠ 0), add_zero, coeff_C_mul,
    coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 1) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right]
  rw [coeff_dickson_one_self a (by omega), coeff_dickson_one_sub_one a (by omega)]
  ring

/-- Coefficient of $X^{d - 2}$ in $\alpha D_{d, a}(X + b) + c$ for $d \ge 3$: equals
$\alpha (\binom{d}{2} b^2 - d a)$. -/
theorem coeff_affine_dickson_sub_two (α a b c : R) {d : ℕ} (hd : 3 ≤ d) :
    (C α * (dickson 1 a d).comp (X + C b) + C c).coeff (d - 2) =
      α * ((d.choose 2 : R) * b ^ 2 - (d : R) * a) := by
  rw [coeff_add, coeff_C, ite_eq_right (by omega : d - 2 ≠ 0), add_zero, coeff_C_mul,
    coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 2) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right]
  rw [coeff_dickson_one_self a (by omega), coeff_dickson_one_sub_one a (by omega),
    coeff_dickson_one_sub_two a (by omega)]
  ring

/-- Coefficient of $X^{d - 3}$ in $\alpha D_{d, a}(X + b) + c$ for $d \ge 4$: equals
$\alpha (\binom{d}{3} b^3 - d(d - 2) a b)$. -/
theorem coeff_affine_dickson_sub_three (α a b c : R) {d : ℕ} (hd : 4 ≤ d) :
    (C α * (dickson 1 a d).comp (X + C b) + C c).coeff (d - 3) =
      α * ((d.choose 3 : R) * b ^ 3 - (d : R) * ((d : R) - 2) * a * b) := by
  rw [coeff_add, coeff_C, ite_eq_right (by omega : d - 3 ≠ 0), add_zero, coeff_C_mul,
    coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 3) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, show 3 - 2 = 1 by rfl, Nat.choose_one_right, Nat.choose_zero_right]
  rw [coeff_dickson_one_self a (by omega), coeff_dickson_one_sub_one a (by omega),
    coeff_dickson_one_sub_two a (by omega), coeff_dickson_one_sub_three a (by omega),
    Nat.cast_sub (by omega : 2 ≤ d)]
  push_cast; ring

/-- Coefficient of $X^{d - 4}$ in $\alpha D_{d, a}(X + b) + c$ for $d \ge 5$: equals
$\alpha (\binom{d}{4} b^4 - d \binom{d - 2}{2} a b^2 + (\binom{d - 2}{2} + d - 3) a^2)$. -/
theorem coeff_affine_dickson_sub_four (α a b c : R) {d : ℕ} (hd : 5 ≤ d) :
    (C α * (dickson 1 a d).comp (X + C b) + C c).coeff (d - 4) =
      α * ((d.choose 4 : R) * b ^ 4 - (d : R) * ((d - 2).choose 2 : R) * a * b ^ 2 +
        (((d - 2).choose 2 + (d - 3) : ℕ) : R) * a ^ 2) := by
  rw [coeff_add, coeff_C, ite_eq_right (by omega : d - 4 ≠ 0), add_zero, coeff_C_mul,
    coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, show 4 - 2 = 2 by rfl, Nat.choose_zero_right]
  rw [coeff_dickson_one_self a (by omega), coeff_dickson_one_sub_one a (by omega),
    coeff_dickson_one_sub_two a (by omega), coeff_dickson_one_sub_three a (by omega),
    coeff_dickson_one_sub_four a (by omega)]
  ring

/-- Cleared-denominator identity for the degree-$(d - 2)$ coefficient of $D_{d, a}(X + b)$
($d \ge 3$). -/
theorem two_mul_coeff_dickson_comp_sub_two (a b : R) {d : ℕ} (hd : 3 ≤ d) :
    2 * ((dickson 1 a d).comp (X + C b)).coeff (d - 2) =
      (d : R) * ((d : R) - 1) * b ^ 2 - 2 * (d : R) * a := by
  have h := coeff_affine_dickson_sub_two (1 : R) a b 0 hd
  simp only [C_1, one_mul, C_0, add_zero] at h
  rw [h, mul_sub, ← mul_assoc, two_mul_cast_choose_two]
  ring

/-- Cleared-denominator identity for the degree-$(d - 4)$ coefficient of $D_{d, a}(X + b)$
($d \ge 5$). -/
theorem twenty_four_mul_coeff_dickson_comp_sub_four (a b : R) {d : ℕ} (hd : 5 ≤ d) :
    24 * ((dickson 1 a d).comp (X + C b)).coeff (d - 4) =
      (d : R) * ((d : R) - 1) * ((d : R) - 2) * ((d : R) - 3) * b ^ 4 -
        12 * (d : R) * ((d : R) - 2) * ((d : R) - 3) * a * b ^ 2 +
        12 * (d : R) * ((d : R) - 3) * a ^ 2 := by
  rw [coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 4) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, show 4 - 2 = 2 by rfl, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
    mul_one]
  rw [coeff_dickson_one_self a (by omega), coeff_dickson_one_sub_one a (by omega),
    coeff_dickson_one_sub_two a (by omega), coeff_dickson_one_sub_three a (by omega)]
  have h1 : 24 * ((d.choose 4 : R) * 1 * b ^ 4) =
      (d : R) * ((d : R) - 1) * ((d : R) - 2) * ((d : R) - 3) * b ^ 4 := by
    rw [mul_one, ← mul_assoc, twenty_four_mul_cast_choose_four]
  have h2 : 24 * (((d - 2).choose 2 : R) * (-(d : R) * a) * b ^ 2) =
      -12 * (d : R) * ((d : R) - 2) * ((d : R) - 3) * a * b ^ 2 := by
    rw [show 24 * (((d - 2).choose 2 : R) * (-(d : R) * a) * b ^ 2) =
      -12 * (d : R) * (2 * ((d - 2).choose 2 : R)) * a * b ^ 2 by ring,
      two_mul_cast_choose_two, Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast; ring
  have h3 : 24 * (dickson 1 a d).coeff (d - 4) = 12 * (d : R) * ((d : R) - 3) * a ^ 2 := by
    rw [show 24 * (dickson 1 a d).coeff (d - 4) = 12 * (2 * (dickson 1 a d).coeff (d - 4)) by ring,
      two_mul_coeff_dickson_one_sub_four a (by omega)]
    ring
  linear_combination h1 + h2 + h3

/-- Cleared-denominator identity for the degree-$(d - 6)$ coefficient of $D_{d, a}(X + b)$
($d \ge 7$). -/
theorem seven_hundred_twenty_mul_coeff_dickson_comp_sub_six (a b : R) {d : ℕ} (hd : 7 ≤ d) :
    720 * ((dickson 1 a d).comp (X + C b)).coeff (d - 6) =
      (d : R) * ((d : R) - 1) * ((d : R) - 2) * ((d : R) - 3) * ((d : R) - 4) *
          ((d : R) - 5) * b ^ 6 -
        30 * (d : R) * ((d : R) - 2) * ((d : R) - 3) * ((d : R) - 4) *
          ((d : R) - 5) * a * b ^ 4 +
        180 * (d : R) * ((d : R) - 3) * ((d : R) - 4) * ((d : R) - 5) * a ^ 2 * b ^ 2 -
        120 * (d : R) * ((d : R) - 4) * ((d : R) - 5) * a ^ 3 := by
  rw [coeff_comp_X_add_C_sub _ (natDegree_dickson_one_le a d) b (k := 6) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, show 6 - 2 = 4 by rfl, show 6 - 4 = 2 by rfl, Nat.choose_zero_right,
    Nat.cast_one, one_mul, pow_zero, mul_one]
  rw [coeff_dickson_one_self a (by omega), coeff_dickson_one_sub_one a (by omega),
    coeff_dickson_one_sub_two a (by omega), coeff_dickson_one_sub_three a (by omega),
    coeff_dickson_one_sub_five a (by omega)]
  have h1 : 720 * ((d.choose 6 : R) * 1 * b ^ 6) =
      (d : R) * ((d : R) - 1) * ((d : R) - 2) * ((d : R) - 3) * ((d : R) - 4) *
        ((d : R) - 5) * b ^ 6 := by
    rw [mul_one, ← mul_assoc, seven_hundred_twenty_mul_cast_choose_six]
  have h2 : 720 * (((d - 2).choose 4 : R) * (-(d : R) * a) * b ^ 4) =
      -30 * (d : R) * ((d : R) - 2) * ((d : R) - 3) * ((d : R) - 4) *
        ((d : R) - 5) * a * b ^ 4 := by
    rw [show 720 * (((d - 2).choose 4 : R) * (-(d : R) * a) * b ^ 4) =
      -30 * (d : R) * (24 * ((d - 2).choose 4 : R)) * a * b ^ 4 by ring,
      twenty_four_mul_cast_choose_four, Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast; ring
  have h3 : 720 * (((d - 4).choose 2 : R) * (dickson 1 a d).coeff (d - 4) * b ^ 2) =
      180 * (d : R) * ((d : R) - 3) * ((d : R) - 4) * ((d : R) - 5) * a ^ 2 * b ^ 2 := by
    rw [show 720 * (((d - 4).choose 2 : R) * (dickson 1 a d).coeff (d - 4) * b ^ 2) =
      180 * (2 * ((d - 4).choose 2 : R)) * (2 * (dickson 1 a d).coeff (d - 4)) * b ^ 2 by ring,
      two_mul_cast_choose_two, two_mul_coeff_dickson_one_sub_four a (by omega),
      Nat.cast_sub (by omega : 4 ≤ d)]
    push_cast; ring
  have h4 : 720 * (dickson 1 a d).coeff (d - 6) =
      -120 * (d : R) * ((d : R) - 4) * ((d : R) - 5) * a ^ 3 := by
    rw [show 720 * (dickson 1 a d).coeff (d - 6) =
        120 * (6 * (dickson 1 a d).coeff (d - 6)) by ring,
      six_mul_coeff_dickson_one_sub_six a (by omega)]
    ring
  linear_combination h1 + h2 + h3 + h4

end DicksonAffineShiftCoeffs

section DicksonField

variable {K : Type*} [Field K]

/-- Over any field $K$, for $x \neq 0$, $D_{d, a}(x + a / x) = x^d + (a / x)^d$. -/
theorem dickson_one_eval_add_div (a : K) {x : K} (hx : x ≠ 0) (d : ℕ) :
    (dickson 1 a d).eval (x + a / x) = x ^ d + (a / x) ^ d :=
  dickson_one_eval_add (mul_div_cancel₀ a hx) d

/-- Over an infinite field $K$, `Polynomial.dickson 1 a d` is uniquely characterized by the
functional equation $P(x + a / x) = x^d + (a / x)^d$ for all $x \in K^\times$. -/
theorem eq_dickson_one_of_eval_add_div [Infinite K] {P : K[X]} (a : K) (d : ℕ)
    (h : ∀ x : K, x ≠ 0 → P.eval (x + a / x) = x ^ d + (a / x) ^ d) :
    P = dickson 1 a d := by
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := {y : K | ∃ x : K, x ≠ 0 ∧ y = x + a / x}) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x hx).trans (dickson_one_eval_add_div a hx d).symm
  · intro hfin
    apply @Set.infinite_univ K _
    classical
    have hcov : (Set.univ : Set K) ⊆
        {(0 : K)} ∪ ⋃ y ∈ {y : K | ∃ x : K, x ≠ 0 ∧ y = x + a / x},
          (↑((X ^ 2 - C y * X + C a : K[X]).roots.toFinset) : Set K) := by
      intro x _
      by_cases hx : x = 0
      · exact Set.mem_union_left _ (Set.mem_singleton_iff.mpr hx)
      · refine Set.mem_union_right _ (Set.mem_biUnion ⟨x, hx, rfl⟩ ?_)
        have hne : (X ^ 2 - C (x + a / x) * X + C a : K[X]) ≠ 0 := by
          intro h0
          have hc := congr_arg (fun p ↦ p.coeff 2) h0
          simp [coeff_X_pow] at hc
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot,
          eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
        calc
          x ^ 2 - (x + a / x) * x + a = x ^ 2 - (x * x + a / x * x) + a := by ring
          _ = x ^ 2 - (x * x + a) + a := by rw [div_mul_cancel₀ a hx]
          _ = 0 := by ring
    exact Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.biUnion fun y _ ↦ Finset.finite_toSet _)) hcov

/-- Field-division combinatorial expansion of `Polynomial.dickson 1 a d` over a characteristic-zero
field $K$ (where $d - i \neq 0$ in $K$ for $i \le d / 2$):
$D_{d, a}(X) = \sum_{i=0}^{\lfloor d/2 \rfloor}
\frac{d}{d - i} \binom{d - i}{i} (-a)^i X^{d - 2i}.$ -/
theorem dickson_one_eq_sum_div [CharZero K] (a : K) {d : ℕ} (hd : 1 ≤ d) :
    dickson 1 a d = ∑ i ∈ Finset.range (d / 2 + 1),
      C ((d : K) / ((d - i : ℕ) : K) * ((d - i).choose i : K) * (-a) ^ i) * X ^ (d - 2 * i) := by
  rw [dickson_one_eq_sum a hd]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  congr 2
  rw [← dicksonChoose_eq_div hd (by omega)]
  have hpos : 0 < d - i := by omega
  have hne : ((d - i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hcast : ((d - i : ℕ) : K) * (dicksonChoose d i : K) = (d : K) * ((d - i).choose i : K) := by
    exact_mod_cast sub_mul_dicksonChoose hd (by omega)
  have hdiv : (dicksonChoose d i : K) = (d : K) / ((d - i : ℕ) : K) * ((d - i).choose i : K) := by
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination hcast
  rw [hdiv]

end DicksonField

end Polynomial
