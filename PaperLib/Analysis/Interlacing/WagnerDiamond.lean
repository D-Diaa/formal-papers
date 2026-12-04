module

public import PaperLib.Analysis.Interlacing.Wagner
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Wagner's Hadamard-Product Real-Rootedness Theorem

Formalization of Wagner's (1992) Hadamard-product real-rootedness theorem
(`Polynomial.isNonposRealRooted_wagnerDiamond`) and its formal power series bridge
(`Polynomial.one_sub_X_pow_mul_hadamard_eq_wagnerDiamond`).

The proof proceeds via:

1. A Möbius transform and differential operator representation of the diamond product,
2. The Gauss–Lucas theorem in an open half-plane,
3. Walsh's coincidence theorem on the open upper half-plane and its closed-upper-half-plane
   shift corollary.

## Main declarations

- `Polynomial.wagnerDiamond`, `Polynomial.coeff_wagnerDiamond`,
  `Polynomial.natDegree_wagnerDiamond_le`
- `Polynomial.one_sub_X_pow_mul_hadamard_eq_wagnerDiamond`
- `Polynomial.isNonposRealRooted_wagnerDiamond`

## References

- D. G. Wagner, *Total positivity of Hadamard products*, J. Math. Anal. Appl. 163 (1992),
  459–483.
-/

@[expose] public section

open Finset

namespace Polynomial

/-! ### 1. Wagner's diamond product and Möbius differential representation -/

section WagnerDiamondDef

/-- Wagner's diamond product `wagnerDiamond d e A B` of polynomials `A` (degree `≤ d`) and `B`
(degree `≤ e`), corresponding to the Hadamard product of `A / (1 - X)^(d + 1)` and
`B / (1 - X)^(e + 1)`. -/
noncomputable def wagnerDiamond (d e : ℕ) (A B : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
    ∑ k ∈ Finset.range (d + e + 1),
      C (A.coeff i * B.coeff j *
        (if i ≤ k ∧ j ≤ k then
          ((d - i + j).choose (k - i) : ℝ) * ((e - j + i).choose (k - j) : ℝ)
        else 0)) * X ^ k

lemma wagnerDiamond_def (d e : ℕ) (A B : ℝ[X]) :
    wagnerDiamond d e A B =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        ∑ k ∈ Finset.range (d + e + 1),
          C (A.coeff i * B.coeff j *
            (if i ≤ k ∧ j ≤ k then
              ((d - i + j).choose (k - i) : ℝ) * ((e - j + i).choose (k - j) : ℝ)
            else 0)) * X ^ k := rfl

lemma coeff_wagnerDiamond (d e : ℕ) (A B : ℝ[X]) (k : ℕ) :
    (wagnerDiamond d e A B).coeff k =
      if k ≤ d + e then
        ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
          A.coeff i * B.coeff j *
            (if i ≤ k ∧ j ≤ k then
              ((d - i + j).choose (k - i) : ℝ) * ((e - j + i).choose (k - j) : ℝ)
            else 0)
      else 0 := by
  rw [wagnerDiamond, ← lcoeff_apply, map_sum]
  simp only [map_sum, lcoeff_apply, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hk : k ≤ d + e
  · rw [ite_eq_left hk]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ite_eq_left (by omega)
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)

/-- Degree bound for `wagnerDiamond`: `(wagnerDiamond d e A B).natDegree ≤ d + e`. -/
theorem natDegree_wagnerDiamond_le (d e : ℕ) (A B : ℝ[X]) :
    (wagnerDiamond d e A B).natDegree ≤ d + e :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_wagnerDiamond, ite_eq_right (by omega)]

/-- Nonnegativity of the coefficients of `wagnerDiamond d e A B` when `A` and `B` have
nonnegative coefficients. -/
lemma coeff_wagnerDiamond_nonneg {d e : ℕ} {A B : ℝ[X]}
    (hA : ∀ i, 0 ≤ A.coeff i) (hB : ∀ j, 0 ≤ B.coeff j) (k : ℕ) :
    0 ≤ (wagnerDiamond d e A B).coeff k := by
  rw [coeff_wagnerDiamond]; split_ifs
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (hA i) (hB j)) (by split_ifs <;> positivity)
  · exact le_rfl

/-- Symmetry of Wagner's diamond product: `wagnerDiamond d e A B = wagnerDiamond e d B A`. -/
lemma wagnerDiamond_comm (d e : ℕ) (A B : ℝ[X]) :
    wagnerDiamond d e A B = wagnerDiamond e d B A := by
  ext k; rw [coeff_wagnerDiamond, coeff_wagnerDiamond, add_comm d e]
  split_ifs
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i ≤ k ∧ j ≤ k
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]; ring
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨h'.2, h'.1⟩)]; ring
  · rfl

/-- Additivity of `wagnerDiamond` in its first polynomial argument. -/
lemma wagnerDiamond_add_left (d e : ℕ) (A₁ A₂ B : ℝ[X]) :
    wagnerDiamond d e (A₁ + A₂) B = wagnerDiamond d e A₁ B + wagnerDiamond d e A₂ B := by
  ext k; rw [coeff_add, coeff_wagnerDiamond, coeff_wagnerDiamond, coeff_wagnerDiamond]
  split_ifs
  · simp only [coeff_add, add_mul, Finset.sum_add_distrib]
  · simp

/-- Scalar linearity of `wagnerDiamond` in its first polynomial argument. -/
lemma wagnerDiamond_C_mul_left (d e : ℕ) (c : ℝ) (A B : ℝ[X]) :
    wagnerDiamond d e (C c * A) B = C c * wagnerDiamond d e A B := by
  ext k; rw [coeff_C_mul, coeff_wagnerDiamond, coeff_wagnerDiamond]
  split_ifs
  · simp only [coeff_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp

private lemma wagnerDiamond_sum_left {ι : Type*} (d e : ℕ) (s : Finset ι) (f : ι → ℝ[X])
    (B : ℝ[X]) :
    wagnerDiamond d e (∑ x ∈ s, f x) B = ∑ x ∈ s, wagnerDiamond d e (f x) B := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [coeff_wagnerDiamond]
  | insert a t ha ih => rw [Finset.sum_insert ha, wagnerDiamond_add_left, ih, Finset.sum_insert ha]

private lemma wagnerDiamond_sum_right {ι : Type*} (d e : ℕ) (A : ℝ[X]) (s : Finset ι)
    (g : ι → ℝ[X]) :
    wagnerDiamond d e A (∑ x ∈ s, g x) = ∑ x ∈ s, wagnerDiamond d e A (g x) := by
  rw [wagnerDiamond_comm, wagnerDiamond_sum_left]
  exact Finset.sum_congr rfl fun x _ ↦ wagnerDiamond_comm e d (g x) A

/-- Scalar linearity of `wagnerDiamond` in its second polynomial argument. -/
lemma wagnerDiamond_C_mul_right (d e : ℕ) (c : ℝ) (A B : ℝ[X]) :
    wagnerDiamond d e A (C c * B) = C c * wagnerDiamond d e A B := by
  rw [wagnerDiamond_comm, wagnerDiamond_C_mul_left, wagnerDiamond_comm]

private lemma coeff_wagnerDiamond_X_pow {d e i j : ℕ} (hi : i ≤ d) (hj : j ≤ e) (k : ℕ) :
    (wagnerDiamond d e (X ^ i) (X ^ j)).coeff k =
      if i ≤ k ∧ j ≤ k ∧ k ≤ d + e then
        ((d - i + j).choose (k - i) : ℝ) * ((e - j + i).choose (k - j) : ℝ)
      else 0 := by
  rw [coeff_wagnerDiamond]
  by_cases h1 : k ≤ d + e
  · rw [ite_eq_left h1]
    have hi_mem : i ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hj_mem : j ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        rw [coeff_X_pow, ite_eq_right ha]; ring) (fun h ↦ absurd hi_mem h),
      Finset.sum_eq_single j (fun b _ hb ↦ by
        rw [coeff_X_pow, coeff_X_pow, ite_eq_right hb]; ring) (fun h ↦ absurd hj_mem h)]
    simp only [coeff_X_pow, ite_true, one_mul, h1, and_true]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.2.2)]

private lemma choose_succ_cast {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a.choose b : ℝ)) = ((a - 1).choose b : ℝ) + ((a - 1).choose (b - 1) : ℝ) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp [Nat.choose_succ_succ, add_comm]

private lemma wagnerDiamond_one_sub_X_mul_X_pow {d e i j : ℕ} (hi : i ≤ d) (hj : j ≤ e) :
    wagnerDiamond (d + 1) e ((1 - X) * X ^ i) (X ^ j) =
      (1 - X) * wagnerDiamond d e (X ^ i) (X ^ j) := by
  rw [show (1 - X : ℝ[X]) * X ^ i = X ^ i + C (-1 : ℝ) * X ^ (i + 1) by simp; ring,
    wagnerDiamond_add_left, wagnerDiamond_C_mul_left]
  ext k
  rw [coeff_add, coeff_C_mul, sub_mul, one_mul, coeff_sub,
    coeff_wagnerDiamond_X_pow (by omega : i ≤ d + 1) hj,
    coeff_wagnerDiamond_X_pow (by omega : i + 1 ≤ d + 1) hj,
    coeff_wagnerDiamond_X_pow hi hj]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  | succ m =>
    rw [coeff_X_mul, coeff_wagnerDiamond_X_pow hi hj]
    by_cases hcond : i ≤ m + 1 ∧ j ≤ m + 1 ∧ m + 1 ≤ d + 1 + e
    · rcases eq_or_lt_of_le hcond.1 with hieq | hi_lt <;>
      rcases eq_or_lt_of_le hcond.2.1 with hjeq | hj_lt
      · rw [hieq, hjeq]
        simp [hcond.2.2, show m + 1 ≤ d + e by omega, show ¬ (m + 1 ≤ m) by omega]
      · rw [hieq]
        simp [hcond.2.2, show m + 1 ≤ d + e by omega, show ¬ (m + 1 ≤ m) by omega,
          show j ≤ m + 1 by omega]
      · have hch := choose_succ_cast (a := d + 1 - i + j) (b := m + 1 - i) (by omega) (by omega)
        rw [show d + 1 - i + j - 1 = d - i + j by omega,
          show m + 1 - i - 1 = m - i by omega] at hch
        simp [hcond.2.2, show m + 1 ≤ d + e by omega, show i ≤ m + 1 by omega,
          show j ≤ m + 1 by omega, show i + 1 ≤ m + 1 by omega, show ¬ (j ≤ m) by omega,
          show m + 1 - j = 0 by omega, show m + 1 - (i + 1) = m - i by omega, hch]
      · have hch1 := choose_succ_cast (a := d + 1 - i + j) (b := m + 1 - i) (by omega) (by omega)
        have hch2 := choose_succ_cast (a := e - j + (i + 1)) (b := m + 1 - j) (by omega) (by omega)
        rw [show d + 1 - i + j - 1 = d - i + j by omega,
          show m + 1 - i - 1 = m - i by omega] at hch1
        rw [show e - j + (i + 1) - 1 = e - j + i by omega,
          show m + 1 - j - 1 = m - j by omega] at hch2
        rw [ite_eq_left hcond, ite_eq_left ⟨by omega, hcond.2.1, hcond.2.2⟩,
          show d + 1 - (i + 1) + j = d - i + j by omega,
          show m + 1 - (i + 1) = m - i by omega, hch1, hch2]
        by_cases htop : m + 1 ≤ d + e
        · rw [ite_eq_left ⟨hcond.1, hcond.2.1, htop⟩,
            ite_eq_left ⟨by omega, by omega, by omega⟩]; ring
        · rw [ite_eq_right (fun h ↦ htop h.2.2), ite_eq_left ⟨by omega, by omega, by omega⟩,
            Nat.choose_eq_zero_of_lt (by omega : d - i + j < m + 1 - i),
            Nat.choose_eq_zero_of_lt (by omega : e - j + i < m + 1 - j), Nat.cast_zero]; ring
    · rw [ite_eq_right hcond, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]; ring

/-- Factoring `(1 - X)` out of the first argument of `wagnerDiamond`. -/
lemma wagnerDiamond_one_sub_X_mul_left {d e : ℕ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ e) :
    wagnerDiamond (d + 1) e ((1 - X) * A) B = (1 - X) * wagnerDiamond d e A B := by
  conv_lhs => rw [A.as_sum_range' (d + 1) (by omega), B.as_sum_range' (e + 1) (by omega)]
  conv_rhs => rw [A.as_sum_range' (d + 1) (by omega), B.as_sum_range' (e + 1) (by omega)]
  simp only [Finset.mul_sum, wagnerDiamond_sum_left, wagnerDiamond_sum_right]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi hj
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
    show (1 - X : ℝ[X]) * (C (A.coeff i) * X ^ i) = C (A.coeff i) * ((1 - X) * X ^ i) by ring,
    wagnerDiamond_C_mul_left, wagnerDiamond_C_mul_left, wagnerDiamond_C_mul_right,
    wagnerDiamond_C_mul_right, wagnerDiamond_one_sub_X_mul_X_pow (by omega) (by omega)]
  ring

private noncomputable def mobius (d : ℕ) (A : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (A.coeff i) * X ^ i * (1 + X) ^ (d - i)

private noncomputable def invMobius (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ r ∈ Finset.range (d + 1), C (P.coeff r) * X ^ r * (1 - X) ^ (d - r)

private lemma natDegree_one_add_X_le : (1 + X : ℝ[X]).natDegree ≤ 1 := by
  rw [add_comm]; exact (natDegree_add_le _ _).trans (by simp)

private lemma natDegree_one_sub_X_le : (1 - X : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

private lemma natDegree_sum_le_of_forall {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ n) :
    (∑ i ∈ s, f i).natDegree ≤ n :=
  (natDegree_sum_le s f).trans (by rw [Finset.fold_max_le]; exact ⟨Nat.zero_le n, h⟩)

private lemma natDegree_X_pow_mul_one_sub_X_pow_le (r m : ℕ) :
    (X ^ r * (1 - X : ℝ[X]) ^ m).natDegree ≤ r + m :=
  natDegree_mul_le.trans (by
    have h1 : ((1 - X : ℝ[X]) ^ m).natDegree ≤ m :=
      natDegree_pow_le.trans (by have := natDegree_one_sub_X_le; nlinarith)
    rw [natDegree_X_pow]; omega)

private lemma natDegree_mobius_le (d : ℕ) (A : ℝ[X]) : (mobius d A).natDegree ≤ d :=
  natDegree_sum_le_of_forall _ _ d fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 : ((1 + X : ℝ[X]) ^ (d - i)).natDegree ≤ d - i :=
      natDegree_pow_le.trans (by have := natDegree_one_add_X_le; nlinarith)
    have h2 : (C (A.coeff i) * X ^ i : ℝ[X]).natDegree ≤ i := natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans (by omega)

private lemma aeval_mobius_complex {d : ℕ} {A : ℝ[X]} (hA : A.natDegree ≤ d) {z : ℂ}
    (hz : 1 + z ≠ 0) : aeval z (mobius d A) = (1 + z) ^ d * aeval (z / (1 + z)) A := by
  rw [mobius, map_sum]
  conv_rhs => rw [A.as_sum_range' (d + 1) (by omega), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_add, map_one, aeval_C, aeval_X]
  rw [div_pow, show (1 + z) ^ d = (1 + z) ^ i * (1 + z) ^ (d - i) by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  field_simp [hz]

private lemma aeval_invMobius_complex {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) {z : ℂ}
    (hz : 1 - z ≠ 0) : aeval z (invMobius d P) = (1 - z) ^ d * aeval (z / (1 - z)) P := by
  rw [invMobius, map_sum]
  conv_rhs => rw [P.as_sum_range' (d + 1) (by omega), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr; rw [← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_sub, map_one, aeval_C, aeval_X]
  rw [div_pow, show (1 - z) ^ d = (1 - z) ^ r * (1 - z) ^ (d - r) by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  field_simp [hz]

private lemma aeval_ofReal_eq_eval (p : ℝ[X]) (x : ℝ) :
    aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp

private lemma eval_mobius_real {d : ℕ} {A : ℝ[X]} (hA : A.natDegree ≤ d) {y : ℝ}
    (hy : 1 + y ≠ 0) : (mobius d A).eval y = (1 + y) ^ d * A.eval (y / (1 + y)) := by
  have h := aeval_mobius_complex hA (z := (y : ℂ)) (by exact_mod_cast hy)
  rw [aeval_ofReal_eq_eval, show (y : ℂ) / (1 + (y : ℂ)) = ((y / (1 + y) : ℝ) : ℂ) by
    push_cast; rfl, aeval_ofReal_eq_eval] at h
  exact_mod_cast h

private lemma eval_invMobius_real {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) {x : ℝ}
    (hx : 1 - x ≠ 0) : (invMobius d P).eval x = (1 - x) ^ d * P.eval (x / (1 - x)) := by
  have h := aeval_invMobius_complex hP (z := (x : ℂ)) (by exact_mod_cast hx)
  rw [aeval_ofReal_eq_eval, show (x : ℂ) / (1 - (x : ℂ)) = ((x / (1 - x) : ℝ) : ℂ) by
    push_cast; rfl, aeval_ofReal_eq_eval] at h
  exact_mod_cast h

private lemma poly_eq_of_eval_eq_of_ne {p q : ℝ[X]} (c : ℝ)
    (h : ∀ x : ℝ, x ≠ c → p.eval x = q.eval x) : p = q := by
  refine sub_eq_zero.mp ?_
  by_contra hne
  have hinf : Set.Infinite {x : ℝ | (p - q).eval x = 0} :=
    (Set.infinite_univ.sdiff (Set.finite_singleton c)).mono fun x hx ↦ by
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hx
      simp [h x hx]
  exact hinf ((p - q).roots.toFinset.finite_toSet.subset fun x hx ↦
    Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hx))

private lemma invMobius_mobius {d : ℕ} {A : ℝ[X]} (hA : A.natDegree ≤ d) :
    invMobius d (mobius d A) = A := by
  refine poly_eq_of_eval_eq_of_ne 1 fun x hx ↦ ?_
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h1y : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp [h1x]; ring
  rw [eval_invMobius_real (natDegree_mobius_le d A) h1x,
    eval_mobius_real hA (by rw [h1y]; exact inv_ne_zero h1x), h1y,
    show x / (1 - x) / (1 - x)⁻¹ = x by field_simp [h1x], ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ h1x, one_pow, one_mul]

private lemma mobius_one_sub_X_mul {d : ℕ} {A : ℝ[X]} (hA : A.natDegree ≤ d) :
    mobius (d + 1) ((1 - X) * A) = mobius d A := by
  have hdeg : ((1 - X) * A).natDegree ≤ d + 1 :=
    natDegree_mul_le.trans (by have := natDegree_one_sub_X_le; omega)
  refine poly_eq_of_eval_eq_of_ne (-1) fun y hy ↦ ?_
  have h1y : 1 + y ≠ 0 := fun h0 ↦ hy (by linarith)
  rw [eval_mobius_real hdeg h1y, eval_mobius_real hA h1y, eval_mul, eval_sub, eval_one, eval_X,
    ← mul_assoc, show (1 + y) ^ (d + 1) * (1 - y / (1 + y)) = (1 + y) ^ d by
      rw [pow_succ]; field_simp [h1y]; ring]

private lemma mobius_X_pow_self (r : ℕ) : mobius r (X ^ r) = X ^ r := by
  rw [mobius, Finset.sum_eq_single r (fun i _ hi ↦ by simp [coeff_X_pow, hi])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h)]
  simp [coeff_X_pow]

private lemma mobius_add (d : ℕ) (A₁ A₂ : ℝ[X]) :
    mobius d (A₁ + A₂) = mobius d A₁ + mobius d A₂ := by
  simp only [mobius, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma mobius_C_mul (d : ℕ) (c : ℝ) (A : ℝ[X]) :
    mobius d (C c * A) = C c * mobius d A := by
  simp only [mobius, coeff_C_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mobius_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    mobius d (∑ x ∈ s, f x) = ∑ x ∈ s, mobius d (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mobius]
  | insert a t ha ih => rw [Finset.sum_insert ha, mobius_add, ih, Finset.sum_insert ha]

private noncomputable def wagnerOp (d : ℕ) (A Q : ℝ[X]) : ℝ[X] :=
  ∑ r ∈ Finset.range (d + 1),
    C ((mobius d A).coeff r / (r.factorial : ℝ)) * X ^ r *
      Polynomial.derivative^[r] ((1 + X) ^ r * Q)

private lemma wagnerOp_add_left (d : ℕ) (A₁ A₂ Q : ℝ[X]) :
    wagnerOp d (A₁ + A₂) Q = wagnerOp d A₁ Q + wagnerOp d A₂ Q := by
  simp only [wagnerOp, mobius_add, coeff_add, add_div, map_add, add_mul, Finset.sum_add_distrib]

private lemma wagnerOp_C_mul_left (d : ℕ) (c : ℝ) (A Q : ℝ[X]) :
    wagnerOp d (C c * A) Q = C c * wagnerOp d A Q := by
  simp only [wagnerOp, mobius_C_mul, coeff_C_mul, mul_div_assoc, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma wagnerOp_sum_left {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℝ[X])
    (Q : ℝ[X]) : wagnerOp d (∑ x ∈ s, f x) Q = ∑ x ∈ s, wagnerOp d (f x) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wagnerOp, mobius]
  | insert a t ha ih => rw [Finset.sum_insert ha, wagnerOp_add_left, ih, Finset.sum_insert ha]

private lemma iterate_derivative_add {R : Type*} [Semiring R] (r : ℕ) (p q : R[X]) :
    Polynomial.derivative^[r] (p + q) =
      Polynomial.derivative^[r] p + Polynomial.derivative^[r] q := by
  induction r with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, derivative_add]

private lemma wagnerOp_add_right (d : ℕ) (A Q₁ Q₂ : ℝ[X]) :
    wagnerOp d A (Q₁ + Q₂) = wagnerOp d A Q₁ + wagnerOp d A Q₂ := by
  simp only [wagnerOp, mul_add, iterate_derivative_add, Finset.sum_add_distrib]

private lemma wagnerOp_C_mul_right (d : ℕ) (c : ℝ) (A Q : ℝ[X]) :
    wagnerOp d A (C c * Q) = C c * wagnerOp d A Q := by
  simp only [wagnerOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_left_comm ((1 + X : ℝ[X]) ^ r) (C c) Q, iterate_derivative_C_mul]; ring

private lemma wagnerOp_sum_right {ι : Type*} (d : ℕ) (A : ℝ[X]) (s : Finset ι)
    (g : ι → ℝ[X]) : wagnerOp d A (∑ x ∈ s, g x) = ∑ x ∈ s, wagnerOp d A (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, wagnerOp, mul_zero]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [iterate_derivative_zero, mul_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, wagnerOp_add_right, ih, Finset.sum_insert ha]

private lemma wagnerOp_one_sub_X_mul_left {d : ℕ} {A : ℝ[X]} (hA : A.natDegree ≤ d)
    (Q : ℝ[X]) : wagnerOp (d + 1) ((1 - X) * A) Q = wagnerOp d A Q := by
  rw [wagnerOp, Finset.sum_range_succ, mobius_one_sub_X_mul hA]
  have hzero : (mobius d A).coeff (d + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := natDegree_mobius_le d A; omega)
  simp [hzero, wagnerOp]

private lemma wagnerOp_X_pow_X_pow (r s : ℕ) :
    wagnerOp r (X ^ r) (X ^ s) =
      ∑ m ∈ Finset.range (r + 1),
        C ((r.choose m : ℝ) * ((s + m).choose r : ℝ)) * X ^ (s + m) := by
  rw [wagnerOp, mobius_X_pow_self,
    Finset.sum_eq_single r (fun i _ hi ↦ by simp [coeff_X_pow, hi])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h),
    coeff_X_pow_self, show (1 + X : ℝ[X]) ^ r * X ^ s =
      ∑ m ∈ Finset.range (r + 1), C (r.choose m : ℝ) * X ^ (s + m) by
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, ← C_eq_natCast, pow_add]; ring,
    iterate_derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iterate_derivative_C_mul]; ext t
  have hrew : C (1 / (r.factorial : ℝ)) * X ^ r *
      (C (r.choose m : ℝ) * Polynomial.derivative^[r] (X ^ (s + m))) =
      C ((r.choose m : ℝ) / (r.factorial : ℝ)) *
        (X ^ r * Polynomial.derivative^[r] (X ^ (s + m))) := by
    rw [mul_assoc (C (1 / (r.factorial : ℝ))), mul_left_comm (X ^ r), ← mul_assoc (C _),
      ← map_mul, show (1 / (r.factorial : ℝ)) * (r.choose m : ℝ) =
        (r.choose m : ℝ) / (r.factorial : ℝ) by ring]
  rw [hrew, coeff_C_mul, coeff_X_pow_mul', coeff_C_mul_X_pow]
  by_cases hrt : r ≤ t
  · rw [ite_eq_left hrt, coeff_iterate_derivative, coeff_X_pow, nsmul_eq_mul,
      Nat.sub_add_cancel hrt]
    split_ifs with htm
    · subst htm
      have hfac : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
      have hch : ((s + m).descFactorial r : ℝ) =
          (r.factorial : ℝ) * ((s + m).choose r : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (s + m) r
      rw [mul_one, hch]; field_simp [hfac]
    · simp
  · rw [ite_eq_right hrt, mul_zero]
    split_ifs with htm
    · subst htm; rw [Nat.choose_eq_zero_of_lt (by omega : s + m < r)]; simp
    · rfl

private lemma mobius_wagnerDiamond_X_pow_self (r s : ℕ) :
    mobius (r + s) (wagnerDiamond r s (X ^ r) (X ^ s)) = wagnerOp r (X ^ r) (X ^ s) := by
  rw [wagnerOp_X_pow_X_pow]; ext t
  rw [mobius, ← lcoeff_apply, map_sum, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  have hrhs : (∑ m ∈ Finset.range (r + 1),
      if t = s + m then (r.choose m : ℝ) * ((s + m).choose r : ℝ) else 0) =
      if s ≤ t ∧ t ≤ r + s then (r.choose (t - s) : ℝ) * (t.choose r : ℝ) else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (t - s) (fun m _ hm ↦ ite_eq_right (by omega))
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem),
        ite_eq_left (by omega), Nat.add_sub_cancel' h.1]
    · exact Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm; exact ite_eq_right (by omega)
  have hlhs_term : ∀ k ∈ Finset.range (r + s + 1),
      (C ((wagnerDiamond r s (X ^ r) (X ^ s)).coeff k) * X ^ k * (1 + X) ^ (r + s - k)).coeff t =
        if r ≤ k ∧ s ≤ k ∧ k ≤ t then
          (s.choose (k - r) : ℝ) * (r.choose (k - s) : ℝ) * ((r + s - k).choose (t - k) : ℝ)
        else 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [mul_assoc, coeff_C_mul, coeff_wagnerDiamond_X_pow le_rfl le_rfl, coeff_X_pow_mul']
    have hpow : ((1 + X : ℝ[X]) ^ (r + s - k)).coeff (t - k) =
        ((r + s - k).choose (t - k) : ℝ) := by
      rw [add_comm, show (X + 1 : ℝ[X]) = X + C 1 by simp, coeff_X_add_C_pow]; simp
    rw [hpow, show r - r + s = s by omega, show s - s + r = r by omega]
    by_cases h1 : r ≤ k ∧ s ≤ k ∧ k ≤ t
    · rw [ite_eq_left h1, ite_eq_left h1.2.2, ite_eq_left ⟨h1.1, h1.2.1, by omega⟩]
    · rw [ite_eq_right h1]
      by_cases h2 : k ≤ t
      · rw [ite_eq_left h2, ite_eq_right (by omega), zero_mul]
      · rw [ite_eq_right h2, mul_zero]
  rw [hrhs, Finset.sum_congr rfl hlhs_term]
  by_cases hst : s ≤ t ∧ t ≤ r + s
  · rw [ite_eq_left hst]
    by_cases hrt : r ≤ t
    · have hnat : ∑ k ∈ Finset.range (r + s + 1),
          (if r ≤ k ∧ s ≤ k ∧ k ≤ t then
            s.choose (k - r) * r.choose (k - s) * (r + s - k).choose (t - k)
          else 0) = r.choose (t - s) * t.choose r := by
        have hvand : t.choose (t - r) =
            ∑ a ∈ Finset.range (t - r + 1), s.choose a * (t - s).choose (t - r - a) := by
          have h1 := Nat.add_choose_eq s (t - s) (t - r)
          rwa [Nat.add_sub_cancel' hst.1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b ↦ s.choose a * (t - s).choose b)] at h1
        rw [← Nat.choose_symm hrt, hvand, Finset.mul_sum]
        have hrhs_filt : ∑ a ∈ Finset.range (t - r + 1),
              r.choose (t - s) * (s.choose a * (t - s).choose (t - r - a)) =
            ∑ a ∈ (Finset.range (t - r + 1)).filter (fun a ↦ s ≤ r + a),
              r.choose (t - s) * (s.choose a * (t - s).choose (t - r - a)) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot ↦ ?_).symm
          have hlt : r + a < s := by
            simp only [Finset.mem_filter, ha, true_and, not_le] at hnot; exact hnot
          rw [Nat.choose_eq_zero_of_lt (by omega : t - s < t - r - a), mul_zero, mul_zero]
        rw [hrhs_filt, ← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k - r)
          (fun k hk ↦ by
            have hk' := (Finset.mem_filter.mp hk).2
            simp only [Finset.mem_filter, Finset.mem_range]; omega)
          (fun a ha b hb hab ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2; omega)
          (fun a ha ↦ ⟨r + a, by
            have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
            have ha2 := (Finset.mem_filter.mp ha).2
            simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
          (fun k hk ↦ ?_)
        have hk' := (Finset.mem_filter.mp hk).2
        by_cases hks : k - r ≤ s
        · have h1 : r.choose (k - s) = r.choose (r + s - k) := by
            rw [← Nat.choose_symm (by omega : k - s ≤ r)]; congr 1; omega
          have h2 : (r + s - k).choose (t - k) = (r + s - k).choose (r + s - t) := by
            rw [← Nat.choose_symm (by omega : t - k ≤ r + s - k)]; congr 1; omega
          have h3 := Nat.choose_mul (n := r) (k := r + s - k) (s := r + s - t) (by omega)
          have h4 : r.choose (r + s - t) = r.choose (t - s) := by
            rw [← Nat.choose_symm (by omega : r + s - t ≤ r)]; congr 1; omega
          rw [h1, h2, mul_assoc, h3, h4, show r - (r + s - t) = t - s by omega,
            show r + s - k - (r + s - t) = t - r - (k - r) by omega]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : s < k - r)]; simp
      exact_mod_cast hnat
    · rw [Nat.choose_eq_zero_of_lt (by omega : t < r), Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
  · rw [ite_eq_right hst]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    by_cases h1 : r ≤ k ∧ s ≤ k ∧ k ≤ t
    · rw [ite_eq_left h1, Nat.choose_eq_zero_of_lt (by omega : r + s - k < t - k)]; simp
    · exact ite_eq_right h1

private lemma mobius_wagnerDiamond {d e : ℕ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ e) :
    mobius (d + e) (wagnerDiamond d e A B) = wagnerOp d A (mobius e B) := by
  have hstep : ∀ (r s m n : ℕ),
      mobius ((r + m) + (s + n))
        (wagnerDiamond (r + m) (s + n) (X ^ r * (1 - X) ^ m) (X ^ s * (1 - X) ^ n)) =
      wagnerOp (r + m) (X ^ r * (1 - X) ^ m) (mobius (s + n) (X ^ s * (1 - X) ^ n)) := by
    intro r s m n
    induction m with
    | zero =>
      induction n with
      | zero =>
        simp only [Nat.add_zero, pow_zero, mul_one, mobius_X_pow_self]
        exact mobius_wagnerDiamond_X_pow_self r s
      | succ n ih =>
        have hpow : X ^ s * (1 - X : ℝ[X]) ^ (n + 1) = (1 - X) * (X ^ s * (1 - X) ^ n) := by
          rw [pow_succ]; ring
        have hwd : wagnerDiamond (r + 0) (s + (n + 1)) (X ^ r * (1 - X) ^ 0)
            ((1 - X) * (X ^ s * (1 - X) ^ n)) =
            (1 - X) * wagnerDiamond (r + 0) (s + n) (X ^ r * (1 - X) ^ 0)
              (X ^ s * (1 - X) ^ n) := by
          rw [wagnerDiamond_comm, show s + (n + 1) = (s + n) + 1 by omega,
            wagnerDiamond_one_sub_X_mul_left (natDegree_X_pow_mul_one_sub_X_pow_le s n) (by simp),
            wagnerDiamond_comm]
        rw [hpow, hwd, show (r + 0) + (s + (n + 1)) = ((r + 0) + (s + n)) + 1 by omega,
          mobius_one_sub_X_mul (natDegree_wagnerDiamond_le _ _ _ _),
          show s + (n + 1) = (s + n) + 1 by omega,
          mobius_one_sub_X_mul (natDegree_X_pow_mul_one_sub_X_pow_le s n), ih]
    | succ m ih =>
      rw [show X ^ r * (1 - X : ℝ[X]) ^ (m + 1) = (1 - X) * (X ^ r * (1 - X) ^ m) by
          rw [pow_succ]; ring, show r + (m + 1) = (r + m) + 1 by omega,
        wagnerDiamond_one_sub_X_mul_left (natDegree_X_pow_mul_one_sub_X_pow_le r m)
          (natDegree_X_pow_mul_one_sub_X_pow_le s n),
        show (r + m) + 1 + (s + n) = ((r + m) + (s + n)) + 1 by omega,
        mobius_one_sub_X_mul (natDegree_wagnerDiamond_le _ _ _ _),
        wagnerOp_one_sub_X_mul_left (natDegree_X_pow_mul_one_sub_X_pow_le r m), ih]
  conv_lhs => rw [← invMobius_mobius hA, ← invMobius_mobius hB]
  conv_rhs => rw [← invMobius_mobius hA, ← invMobius_mobius hB]
  simp only [invMobius, wagnerDiamond_sum_left, wagnerDiamond_sum_right, mobius_sum,
    wagnerOp_sum_left, wagnerOp_sum_right]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr hs
  rw [mul_assoc (C _), mul_assoc (C _), wagnerDiamond_C_mul_left, wagnerDiamond_C_mul_right,
    mobius_C_mul, mobius_C_mul, wagnerOp_C_mul_left, mobius_C_mul, wagnerOp_C_mul_right]
  congr 2
  have h1 := hstep r s (d - r) (e - s)
  rwa [Nat.add_sub_cancel' (by omega), Nat.add_sub_cancel' (by omega)] at h1

private lemma wagnerDiamond_eq_invMobius_wagnerOp {d e : ℕ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ e) :
    wagnerDiamond d e A B = invMobius (d + e) (wagnerOp d A (mobius e B)) := by
  rw [← mobius_wagnerDiamond hA hB, invMobius_mobius (natDegree_wagnerDiamond_le d e A B)]

/-! ### 2. Formal Power Series Bridge for Wagner's Diamond Product -/

private lemma one_sub_X_pow_mul_choose_powerSeries (r : ℕ) :
    (1 - PowerSeries.X) ^ (r + 1) * PowerSeries.mk (fun n ↦ (n.choose r : ℝ)) =
      ((X ^ r : ℝ[X]) : PowerSeries ℝ) := by
  induction r with
  | zero =>
    ext n; rw [pow_one, sub_mul, one_mul, map_sub, Polynomial.coeff_coe, coeff_X_pow]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  | succ m ih =>
    have hstep : (1 - PowerSeries.X) * PowerSeries.mk (fun n ↦ (n.choose (m + 1) : ℝ)) =
        PowerSeries.X * PowerSeries.mk (fun n ↦ (n.choose m : ℝ)) := by
      ext n; rw [sub_mul, one_mul, map_sub]
      cases n with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ k =>
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.choose_succ_succ, Nat.cast_add]; ring
    calc (1 - PowerSeries.X) ^ (m + 1 + 1) * PowerSeries.mk (fun n ↦ (n.choose (m + 1) : ℝ))
        = (1 - PowerSeries.X) ^ (m + 1) *
            ((1 - PowerSeries.X) * PowerSeries.mk (fun n ↦ (n.choose (m + 1) : ℝ))) := by
          rw [pow_succ]; ring
      _ = PowerSeries.X * ((1 - PowerSeries.X) ^ (m + 1) *
            PowerSeries.mk (fun n ↦ (n.choose m : ℝ))) := by rw [hstep]; ring
      _ = PowerSeries.X * ((X ^ m : ℝ[X]) : PowerSeries ℝ) := by rw [ih]
      _ = ((X ^ (m + 1) : ℝ[X]) : PowerSeries ℝ) := by
          rw [pow_succ', Polynomial.coe_mul, Polynomial.coe_X]

private lemma choose_mul_choose_eq_sum (n r s : ℕ) :
    n.choose r * n.choose s =
      ∑ m ∈ Finset.range (r + 1), r.choose m * (s + m).choose r * n.choose (s + m) := by
  by_cases hnr : n < r
  · rw [Nat.choose_eq_zero_of_lt hnr, zero_mul]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    by_cases hsr : s + m < r
    · rw [Nat.choose_eq_zero_of_lt hsr]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < s + m)]; simp
  · push Not at hnr
    have hvand : n.choose s =
        ∑ j ∈ Finset.range (s + 1), r.choose j * (n - r).choose (s - j) := by
      have h1 := Nat.add_choose_eq r (n - r) s
      rwa [Nat.add_sub_cancel' hnr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ r.choose a * (n - r).choose b)] at h1
    rw [hvand, Finset.mul_sum]
    have hlhs : ∑ j ∈ Finset.range (s + 1), n.choose r * (r.choose j * (n - r).choose (s - j)) =
        ∑ j ∈ (Finset.range (s + 1)).filter (· ≤ r),
          n.choose r * (r.choose j * (n - r).choose (s - j)) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ by
        rw [Nat.choose_eq_zero_of_lt (by simpa [hj] using hnot : r < j)]; simp).symm
    have hrhs : ∑ m ∈ Finset.range (r + 1), r.choose m * (s + m).choose r * n.choose (s + m) =
        ∑ m ∈ (Finset.range (r + 1)).filter (fun m ↦ r ≤ s + m),
          r.choose m * (s + m).choose r * n.choose (s + m) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ by
        rw [Nat.choose_eq_zero_of_lt (by simpa [hm] using hnot : s + m < r)]; simp).symm
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun j _ ↦ r - j)
      (fun j hj ↦ by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun a ha b hb hab ↦ by
        have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2; omega)
      (fun m hm ↦ ⟨r - m, by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have h2 := (Finset.mem_filter.mp hm).2
        simp only [Finset.mem_filter, Finset.mem_range]; omega, by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega⟩)
      (fun j hj ↦ ?_)
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have h2 := (Finset.mem_filter.mp hj).2
    rw [← Nat.choose_symm h2]
    by_cases hsn : s + (r - j) ≤ n
    · have hcm := Nat.choose_mul (n := n) (k := s + (r - j)) (s := r) (by omega)
      rw [show s + (r - j) - r = s - j by omega] at hcm
      calc n.choose r * (r.choose (r - j) * (n - r).choose (s - j))
          = r.choose (r - j) * (n.choose r * (n - r).choose (s - j)) := by ring
        _ = r.choose (r - j) * (n.choose (s + (r - j)) * (s + (r - j)).choose r) := by rw [← hcm]
        _ = r.choose (r - j) * (s + (r - j)).choose r * n.choose (s + (r - j)) := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n - r < s - j),
        Nat.choose_eq_zero_of_lt (by omega : n < s + (r - j))]; simp

private lemma one_sub_X_pow_mul_sum_choose (d : ℕ) (P : ℝ[X]) :
    (1 - PowerSeries.X) ^ (d + 1) *
        (∑ r ∈ Finset.range (d + 1),
          PowerSeries.C (P.coeff r) * PowerSeries.mk (fun n ↦ (n.choose r : ℝ))) =
      (invMobius d P : PowerSeries ℝ) := by
  rw [Finset.mul_sum, invMobius, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [show (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) =
      (1 - PowerSeries.X) ^ (d - r) * (1 - PowerSeries.X) ^ (r + 1) by
    rw [← pow_add]; congr 1; omega]
  calc (1 - PowerSeries.X) ^ (d - r) * (1 - PowerSeries.X) ^ (r + 1) *
        (PowerSeries.C (P.coeff r) * PowerSeries.mk (fun n ↦ (n.choose r : ℝ)))
      = PowerSeries.C (P.coeff r) * (1 - PowerSeries.X) ^ (d - r) *
          ((1 - PowerSeries.X) ^ (r + 1) * PowerSeries.mk (fun n ↦ (n.choose r : ℝ))) := by ring
    _ = PowerSeries.C (P.coeff r) * (1 - PowerSeries.X) ^ (d - r) *
          ((X ^ r : ℝ[X]) : PowerSeries ℝ) := by rw [one_sub_X_pow_mul_choose_powerSeries]
    _ = Polynomial.coeToPowerSeries.ringHom
          (C (P.coeff r) * X ^ r * (1 - X) ^ (d - r) : ℝ[X]) := by
        rw [Polynomial.coeToPowerSeries.ringHom_apply]
        simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_X]; ring

private lemma powerSeries_eq_sum_choose {d : ℕ} {A : ℝ[X]} (hA : A.natDegree ≤ d)
    {F : PowerSeries ℝ} (hF : (1 - PowerSeries.X) ^ (d + 1) * F = (A : PowerSeries ℝ)) :
    F = ∑ r ∈ Finset.range (d + 1),
      PowerSeries.C ((mobius d A).coeff r) * PowerSeries.mk (fun n ↦ (n.choose r : ℝ)) := by
  have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) :=
    IsUnit.pow (d + 1) (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))
  refine hunit.mul_left_cancel ?_
  rw [hF, one_sub_X_pow_mul_sum_choose, invMobius_mobius hA]

private lemma wagnerOp_X_pow_mul_one_sub_X_pow (r k : ℕ) (Q : ℝ[X]) :
    wagnerOp (r + k) (X ^ r * (1 - X) ^ k) Q = wagnerOp r (X ^ r) Q := by
  induction k with
  | zero => simp only [Nat.add_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [show X ^ r * (1 - X : ℝ[X]) ^ (k + 1) = (1 - X) * (X ^ r * (1 - X) ^ k) by
        rw [pow_succ]; ring, show r + (k + 1) = (r + k) + 1 by omega,
      wagnerOp_one_sub_X_mul_left (natDegree_X_pow_mul_one_sub_X_pow_le r k), ih]

/-- **Formal Power Series Bridge for Wagner's Diamond Product**: if
`(1 - X)^(d + 1) * F = A` and `(1 - X)^(e + 1) * G = B` with `A.natDegree ≤ d` and
`B.natDegree ≤ e`, then the Hadamard product `H(X) = ∑ n, (F_n * G_n) X^n` satisfies
`(1 - X)^(d + e + 1) * H = wagnerDiamond d e A B`. -/
theorem one_sub_X_pow_mul_hadamard_eq_wagnerDiamond {d e : ℕ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ e) {F G : PowerSeries ℝ}
    (hF : (1 - PowerSeries.X) ^ (d + 1) * F = (A : PowerSeries ℝ))
    (hG : (1 - PowerSeries.X) ^ (e + 1) * G = (B : PowerSeries ℝ)) :
    (1 - PowerSeries.X) ^ (d + e + 1) *
        PowerSeries.mk (fun n ↦ PowerSeries.coeff n F * PowerSeries.coeff n G) =
      (wagnerDiamond d e A B : PowerSeries ℝ) := by
  set H : PowerSeries ℝ :=
    PowerSeries.mk (fun n ↦ PowerSeries.coeff n F * PowerSeries.coeff n G)
  have hF_eq := powerSeries_eq_sum_choose hA hF
  have hG_eq := powerSeries_eq_sum_choose hB hG
  have hH_eq : H = ∑ t ∈ Finset.range (d + e + 1),
      PowerSeries.C ((wagnerOp d A (mobius e B)).coeff t) *
        PowerSeries.mk (fun n ↦ (n.choose t : ℝ)) := by
    ext n
    rw [PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hFn : PowerSeries.coeff n F =
        ∑ r ∈ Finset.range (d + 1), (mobius d A).coeff r * (n.choose r : ℝ) := by
      rw [hF_eq, map_sum]; simp [PowerSeries.coeff_C_mul]
    have hGn : PowerSeries.coeff n G =
        ∑ s ∈ Finset.range (e + 1), (mobius e B).coeff s * (n.choose s : ℝ) := by
      rw [hG_eq, map_sum]; simp [PowerSeries.coeff_C_mul]
    rw [hFn, hGn, Finset.sum_mul_sum]
    have hW_exp : wagnerOp d A (mobius e B) =
        ∑ r ∈ Finset.range (d + 1), ∑ s ∈ Finset.range (e + 1),
          C ((mobius d A).coeff r * (mobius e B).coeff s) *
            ∑ m ∈ Finset.range (r + 1),
              C ((r.choose m : ℝ) * ((s + m).choose r : ℝ)) * X ^ (s + m) := by
      conv_lhs =>
        rw [← invMobius_mobius hA, (mobius e B).as_sum_range' (e + 1)
          (by have := natDegree_mobius_le e B; omega)]
      simp only [invMobius, wagnerOp_sum_left, wagnerOp_sum_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hr hs
      rw [← C_mul_X_pow_eq_monomial, mul_assoc (C _), wagnerOp_C_mul_left, wagnerOp_C_mul_right,
        ← mul_assoc, ← map_mul]
      congr 1
      have hred := wagnerOp_X_pow_mul_one_sub_X_pow r (d - r) (X ^ s)
      rw [Nat.add_sub_cancel' (by omega)] at hred
      rw [hred, wagnerOp_X_pow_X_pow]
    rw [hW_exp]
    simp only [finsetSum_coeff, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hr hs
    have hch : ((n.choose r : ℝ) * (n.choose s : ℝ)) =
        ∑ m ∈ Finset.range (r + 1),
          ((r.choose m : ℝ) * ((s + m).choose r : ℝ)) * (n.choose (s + m) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum n r s
    calc (mobius d A).coeff r * (n.choose r : ℝ) * ((mobius e B).coeff s * (n.choose s : ℝ))
        = (mobius d A).coeff r * (mobius e B).coeff s *
            ((n.choose r : ℝ) * (n.choose s : ℝ)) := by ring
      _ = ∑ m ∈ Finset.range (r + 1),
            (mobius d A).coeff r * (mobius e B).coeff s *
              ((r.choose m : ℝ) * ((s + m).choose r : ℝ)) * (n.choose (s + m) : ℝ) := by
          rw [hch, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ t ∈ Finset.range (d + e + 1),
            (C ((mobius d A).coeff r * (mobius e B).coeff s) *
              ∑ m ∈ Finset.range (r + 1),
                C ((r.choose m : ℝ) * ((s + m).choose r : ℝ)) * X ^ (s + m)).coeff t *
              (n.choose t : ℝ) := by
          simp_rw [coeff_C_mul, finsetSum_coeff, coeff_C_mul_X_pow, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          rw [Finset.sum_eq_single (s + m)
            (fun t _ ht ↦ by rw [ite_eq_right ht]; ring)
            (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), ite_eq_left rfl]
  rw [hH_eq, one_sub_X_pow_mul_sum_choose, ← wagnerDiamond_eq_invMobius_wagnerOp hA hB]

/-! ### 3. Gauss–Lucas, Walsh Coincidence, and Wagner's Real-Rootedness Theorem -/

private lemma derivative_eval_div_eq_sum_roots {P : ℂ[X]} (hP0 : P ≠ 0) {u : ℂ}
    (hu : P.eval u ≠ 0) :
    P.derivative.eval u / P.eval u = (P.roots.map fun s ↦ (u - s)⁻¹).sum := by
  have hlog : ∀ (s : Multiset ℂ) (c : ℂ), c ≠ 0 → (∀ r ∈ s, u - r ≠ 0) →
      (C c * (s.map fun r ↦ X - C r).prod).derivative.eval u /
        (C c * (s.map fun r ↦ X - C r).prod).eval u = (s.map fun r ↦ (u - r)⁻¹).sum := by
    intro s c hc hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha : u - a ≠ 0 := hs a (Multiset.mem_cons_self a t)
      have ht : ∀ r ∈ t, u - r ≠ 0 := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
      set q : ℂ[X] := C c * (t.map fun r ↦ X - C r).prod
      have hq_ne : q.eval u ≠ 0 := by
        simp only [q, eval_mul, eval_C, eval_multiset_prod]
        refine mul_ne_zero hc (Multiset.prod_ne_zero fun h0 ↦ ?_)
        rcases Multiset.mem_map.mp h0 with ⟨p, hp, hp0⟩
        rcases Multiset.mem_map.mp hp with ⟨r, hr, rfl⟩
        exact ht r hr (by simpa using hp0)
      have heq : C c * ((a ::ₘ t).map fun r ↦ X - C r).prod = (X - C a) * q := by
        rw [Multiset.map_cons, Multiset.prod_cons]; simp only [q]; ring
      rw [heq]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons, Multiset.sum_cons,
        ← ih ht]
      field_simp [ha, hq_ne]
  have hsp := IsAlgClosed.splits P
  have hne_root : ∀ r ∈ P.roots, u - r ≠ 0 := fun r hr h0 ↦
    hu (by rw [show u = r by linear_combination h0]; exact (mem_roots hP0).mp hr)
  conv_lhs => rw [hsp.eq_prod_roots]
  exact hlog P.roots P.leadingCoeff (leadingCoeff_ne_zero.mpr hP0) hne_root

private lemma im_div_neg_of_roots_in_halfPlane {P : ℂ[X]} (hP0 : P ≠ 0) {α z : ℂ}
    (hα : α ≠ 0) (hroots : ∀ s ∈ P.roots, ((s - z) / α).im < 0) :
    P.eval z ≠ 0 ∧ ∀ s' ∈ P.derivative.roots, ((s' - z) / α).im < 0 := by
  have hz : P.eval z ≠ 0 := fun h0 ↦ by
    have := hroots z ((mem_roots hP0).mpr h0); simp at this
  refine ⟨hz, fun s' hs' ↦ ?_⟩
  by_contra hnot; push Not at hnot
  by_cases hPs' : P.eval s' = 0
  · exact not_lt_of_ge hnot (hroots s' ((mem_roots hP0).mpr hPs'))
  · have hd0 : P.derivative ≠ 0 := fun h0 ↦ by
      rw [h0, roots_zero] at hs'; exact Multiset.notMem_zero _ hs'
    have hsum0 : (P.roots.map fun s ↦ α * (s' - s)⁻¹).sum = 0 := by
      have hlog := derivative_eval_div_eq_sum_roots hP0 hPs'
      rw [(mem_roots hd0).mp hs', zero_div] at hlog
      have hmul : ∀ m : Multiset ℂ, α * m.sum = (m.map (α * ·)).sum := fun m ↦ by
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a t ih => simp only [Multiset.sum_cons, Multiset.map_cons, mul_add, ih]
      have h1 := congrArg (α * ·) hlog.symm
      rwa [mul_zero, hmul, Multiset.map_map] at h1
    have hP_pos : 0 < P.roots.card := by
      rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
      by_contra hdeg; push Not at hdeg
      exact hd0 (derivative_of_natDegree_zero (Nat.le_zero.mp hdeg))
    have hterm_neg : ∀ s ∈ P.roots, (α * (s' - s)⁻¹).im < 0 := fun s hs ↦ by
      have him_pos : 0 < ((s' - s) / α).im := by
        rw [show (s' - s) / α = (s' - z) / α - (s - z) / α by ring, Complex.sub_im]
        linarith [hroots s hs]
      rw [show α * (s' - s)⁻¹ = ((s' - s) / α)⁻¹ by field_simp [hα], Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr him_pos)
        (Complex.normSq_pos.mpr fun h0 ↦ by
          rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos)
    have hsum_neg : ((P.roots.map fun s ↦ α * (s' - s)⁻¹).sum).im < 0 := by
      have him_sum : ∀ m : Multiset ℂ,
          m ≠ 0 → (∀ w ∈ m, w.im < 0) → m.sum.im < 0 := fun m ↦ by
        induction m using Multiset.induction_on with
        | empty => intro h0; exact (h0 rfl).elim
        | cons a t ih =>
          intro _ hall; rw [Multiset.sum_cons, Complex.add_im]
          by_cases ht : t = 0
          · rw [ht, Multiset.sum_zero, Complex.zero_im, add_zero]
            exact hall a (Multiset.mem_cons_self a t)
          · exact add_neg (hall a (Multiset.mem_cons_self a t))
              (ih ht fun w hw ↦ hall w (Multiset.mem_cons_of_mem hw))
      exact him_sum _ (fun h0 ↦ Multiset.card_pos.mp hP_pos (Multiset.map_eq_zero.mp h0))
        fun w hw ↦ by rcases Multiset.mem_map.mp hw with ⟨s, hs, rfl⟩; exact hterm_neg s hs
    rw [hsum0, Complex.zero_im] at hsum_neg; exact lt_irrefl 0 hsum_neg

private lemma iterate_derivative_eval_ne_zero_of_roots_in_halfPlane {P : ℂ[X]} {α z : ℂ}
    (hα : α ≠ 0) {k : ℕ} (hk : k ≤ P.natDegree) (hP0 : P ≠ 0)
    (hroots : ∀ s ∈ P.roots, ((s - z) / α).im < 0) :
    (Polynomial.derivative^[k] P).eval z ≠ 0 := by
  have haux : ∀ m ≤ P.natDegree,
      Polynomial.derivative^[m] P ≠ 0 ∧
        (Polynomial.derivative^[m] P).natDegree = P.natDegree - m ∧
        ∀ s ∈ (Polynomial.derivative^[m] P).roots, ((s - z) / α).im < 0 := fun m ↦ by
    induction m with
    | zero => intro _; exact ⟨hP0, rfl, hroots⟩
    | succ m ih =>
      intro hm
      obtain ⟨hm0, hm_deg, hm_roots⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set Q := Polynomial.derivative^[m] P
      have htop : Q.derivative.coeff (Q.natDegree - 1) ≠ 0 := by
        rw [coeff_derivative, show Q.natDegree - 1 + 1 = Q.natDegree by omega]
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hm0)
          (by exact_mod_cast (by omega : Q.natDegree - 1 + 1 ≠ 0))
      have hd_deg : Q.derivative.natDegree = Q.natDegree - 1 :=
        le_antisymm (natDegree_derivative_le Q) (le_natDegree_of_ne_zero htop)
      exact ⟨fun h0 ↦ htop (by simp [h0]), by omega,
        (im_div_neg_of_roots_in_halfPlane hm0 hα hm_roots).2⟩
  exact (im_div_neg_of_roots_in_halfPlane (haux k hk).1 hα (haux k hk).2.2).1

private lemma normSq_inv_sub_add_I_div (u z : ℂ) (hy : 0 < u.im) (hne : u - z ≠ 0) :
    Complex.normSq ((u - z)⁻¹ + Complex.I / ((2 * u.im : ℝ) : ℂ)) - (1 / (2 * u.im)) ^ 2 =
      z.im / (u.im * Complex.normSq (u - z)) := by
  set v := u - z
  have hv0 : 0 < Complex.normSq v := Complex.normSq_pos.mpr hne
  have h2y : (2 * u.im : ℝ) ≠ 0 := by linarith
  have hre : ((v⁻¹ + Complex.I / ((2 * u.im : ℝ) : ℂ)).re) = v.re / Complex.normSq v := by
    rw [Complex.add_re, Complex.inv_re, Complex.div_ofReal_re, Complex.I_re, zero_div, add_zero]
  have him : ((v⁻¹ + Complex.I / ((2 * u.im : ℝ) : ℂ)).im) =
      -v.im / Complex.normSq v + 1 / (2 * u.im) := by
    rw [Complex.add_im, Complex.inv_im, Complex.div_ofReal_im, Complex.I_im]
  rw [Complex.normSq_apply, hre, him]
  have hns : v.re * v.re + v.im * v.im = Complex.normSq v := (Complex.normSq_apply v).symm
  have hvim : v.im = u.im - z.im := Complex.sub_im u z
  field_simp [hv0.ne', hy.ne', h2y]
  linear_combination 4 * u.im ^ 2 * hns - 4 * Complex.normSq v * u.im * hvim

private lemma eval_diag_linearMap (m : ℕ) (M : ℂ[X] →ₗ[ℂ] ℂ) (u : ℂ) :
    (∑ k ∈ Finset.range (m + 1), C ((m.choose k : ℂ) * M (X ^ (m - k))) * X ^ k).eval u =
      M ((X + C u) ^ m) := by
  rw [← coe_evalRingHom, map_sum, add_comm X (C u), add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X,
    show C u ^ k * X ^ (m - k) * (m.choose k : ℂ[X]) =
      ((m.choose k : ℂ) * u ^ k) • (X ^ (m - k) : ℂ[X]) by
      rw [smul_eq_C_mul, map_mul, map_natCast, map_pow]; ring,
    LinearMap.map_smul, smul_eq_mul]; ring

private lemma walsh_coincidence_uhp : ∀ (e : ℕ) (L : ℂ[X] →ₗ[ℂ] ℂ),
    let p : ℂ[X] :=
      ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k
    p.natDegree = e → (∀ w : ℂ, 0 < w.im → p.eval w ≠ 0) →
    ∀ w : Fin e → ℂ, (∀ j, 0 < (w j).im) → L (∏ j : Fin e, (X + C (w j))) ≠ 0 := by
  intro e
  induction e with
  | zero => intro L p _ hp w _; simpa [p] using hp Complex.I (by simp)
  | succ e ih =>
    intro L p hp_deg hp_uhp w hw
    have hp_eval : ∀ u : ℂ, p.eval u = L ((X + C u) ^ (e + 1)) := eval_diag_linearMap (e + 1) L
    set w₀ : ℂ := w (Fin.last e)
    have hw₀ : 0 < w₀.im := hw (Fin.last e)
    let L' : ℂ[X] →ₗ[ℂ] ℂ := L.comp (LinearMap.mulLeft ℂ (X + C w₀))
    let q : ℂ[X] :=
      ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L' (X ^ (e - k))) * X ^ k
    have hq_eval : ∀ u : ℂ, q.eval u = L' ((X + C u) ^ e) := eval_diag_linearMap e L'
    have hp_deriv_eval : ∀ u : ℂ,
        p.derivative.eval u = ((e + 1 : ℕ) : ℂ) * L ((X + C u) ^ e) := fun u ↦ by
      have hderiv : p.derivative = ∑ k ∈ Finset.range (e + 1),
          C (((e + 1 : ℕ) : ℂ) * (e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k := by
        rw [show p = ∑ k ∈ Finset.range (e + 2),
            C (((e + 1).choose k : ℂ) * L (X ^ (e + 1 - k))) * X ^ k from rfl,
          derivative_sum, Finset.sum_range_succ']
        simp only [pow_zero, mul_one, derivative_C, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, Nat.add_sub_add_right]
        have hch : (((e + 1).choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ)) =
            ((e + 1 : ℕ) : ℂ) * (e.choose k : ℂ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq e k).symm
        have hc : C (((e + 1).choose (k + 1) : ℂ) * L (X ^ (e - k))) * C ((k + 1 : ℕ) : ℂ) =
            C (((e + 1 : ℕ) : ℂ) * (e.choose k : ℂ) * L (X ^ (e - k))) := by
          rw [← map_mul]; congr 1; linear_combination L (X ^ (e - k)) * hch
        rw [← mul_assoc, hc]
      rw [hderiv, ← coe_evalRingHom, map_sum, ← eval_diag_linearMap e L u, ← coe_evalRingHom,
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]; ring
    have hq_rel : C ((e + 1 : ℕ) : ℂ) * q =
        C ((e + 1 : ℕ) : ℂ) * p + (C w₀ - X) * p.derivative := Polynomial.funext fun u ↦ by
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hq_eval, hp_eval, hp_deriv_eval]
      have hlin : (X + C w₀) * (X + C u) ^ e =
          (X + C u) ^ (e + 1) + (w₀ - u) • (X + C u) ^ e := by
        rw [smul_eq_C_mul, map_sub, pow_succ']; ring
      change ((e + 1 : ℕ) : ℂ) * L ((X + C w₀) * (X + C u) ^ e) = _
      rw [hlin, map_add, LinearMap.map_smul, smul_eq_mul]; ring
    have hp0 : p ≠ 0 := fun h0 ↦ hp_uhp Complex.I (by simp) (by simp [h0])
    have hp_roots_le : ∀ α ∈ p.roots, α.im ≤ 0 := fun α hα ↦ by
      by_contra hpos; push Not at hpos; exact hp_uhp α hpos ((mem_roots hp0).mp hα)
    have hq_deg : q.natDegree = e := by
      refine le_antisymm (natDegree_sum_le_of_forall _ _ e fun k hk ↦
        (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; omega))
        (le_natDegree_of_ne_zero fun hq0 ↦ ?_)
      have hce := congrArg (fun r : ℂ[X] ↦ r.coeff e) hq_rel
      simp only [coeff_C_mul, coeff_add, sub_mul, coeff_sub, coeff_derivative] at hce
      have hxd : (X * p.derivative).coeff e = p.coeff e * (e : ℂ) := by
        cases e with
        | zero => simp
        | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      have hpe1 : p.coeff (e + 1) = p.leadingCoeff := by rw [leadingCoeff, hp_deg]
      have hvieta : p.coeff e = -p.leadingCoeff * p.roots.sum := by
        have hv := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
        rwa [nextCoeff, ite_eq_right (by omega : p.natDegree ≠ 0), hp_deg,
          Nat.add_sub_cancel] at hv
      have hne_im : 0 < (((e + 1 : ℕ) : ℂ) * w₀ - p.roots.sum).im := by
        rw [Complex.sub_im,
          show (((e + 1 : ℕ) : ℂ) * w₀).im = ((e + 1 : ℕ) : ℝ) * w₀.im by simp]
        have hsum_le : p.roots.sum.im ≤ 0 := by
          have : ∀ m : Multiset ℂ,
              (∀ α ∈ m, α.im ≤ 0) → m.sum.im ≤ 0 := fun m ↦ by
            induction m using Multiset.induction_on with
            | empty => intro _; simp
            | cons a t iht =>
              intro hall; rw [Multiset.sum_cons, Complex.add_im]
              exact add_nonpos (hall a (Multiset.mem_cons_self a t))
                (iht fun x hx ↦ hall x (Multiset.mem_cons_of_mem hx))
          exact this p.roots hp_roots_le
        have he1_pos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
        nlinarith
      rw [hxd, hq0, mul_zero, hpe1, hvieta] at hce
      have halg : p.leadingCoeff * (((e + 1 : ℕ) : ℂ) * w₀ - p.roots.sum) = 0 := by
        push_cast at hce ⊢; linear_combination -hce
      rcases mul_eq_zero.mp halg with h1 | h2
      · exact leadingCoeff_ne_zero.mpr hp0 h1
      · rw [h2, Complex.zero_im] at hne_im; exact lt_irrefl 0 hne_im
    have hq_uhp : ∀ u : ℂ, 0 < u.im → q.eval u ≠ 0 := fun u hu hqu ↦ by
      have hrel := congrArg (eval u) hq_rel
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hqu, mul_zero] at hrel
      have hpu : p.eval u ≠ 0 := hp_uhp u hu
      have hne_e1 : ((e + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
      have huw : u - w₀ ≠ 0 := fun h0 ↦ by
        rw [show w₀ - u = 0 by linear_combination -h0, zero_mul, add_zero] at hrel
        exact mul_ne_zero hne_e1 hpu hrel.symm
      have hdiv_eq :
          ((e + 1 : ℕ) : ℂ) * (u - w₀)⁻¹ = (p.roots.map fun α ↦ (u - α)⁻¹).sum := by
        rw [← derivative_eval_div_eq_sum_roots hp0 hpu]; field_simp [huw, hpu]
        linear_combination -hrel
      set c : ℂ := Complex.I / ((2 * u.im : ℝ) : ℂ)
      set r : ℝ := 1 / (2 * u.im)
      have hr_pos : 0 < r := by positivity
      have hcard : p.roots.card = e + 1 := by
        rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots, hp_deg]
      have hshift_eq : ((e + 1 : ℕ) : ℂ) * ((u - w₀)⁻¹ + c) =
          (p.roots.map fun α ↦ (u - α)⁻¹ + c).sum := by
        rw [mul_add, hdiv_eq]
        have hconst : (p.roots.map fun _ ↦ c).sum = ((e + 1 : ℕ) : ℂ) * c := by
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
        have hzip : ∀ m : Multiset ℂ, (m.map fun α ↦ (u - α)⁻¹ + c).sum =
            (m.map fun α ↦ (u - α)⁻¹).sum + (m.map fun _ ↦ c).sum := fun m ↦ by
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a t iht => simp only [Multiset.map_cons, Multiset.sum_cons, iht]; ring
        rw [← hconst, hzip]
      have hnorm_gt : r < ‖(u - w₀)⁻¹ + c‖ := by
        have hns := normSq_inv_sub_add_I_div u w₀ hu huw
        rw [Complex.normSq_eq_norm_sq] at hns
        have hpos : 0 < w₀.im / (u.im * Complex.normSq (u - w₀)) :=
          div_pos hw₀ (mul_pos hu (Complex.normSq_pos.mpr huw))
        have hsq : r ^ 2 < ‖(u - w₀)⁻¹ + c‖ ^ 2 := by dsimp [r]; linarith
        nlinarith [norm_nonneg ((u - w₀)⁻¹ + c)]
      have hnorm_le : ∀ α ∈ p.roots, ‖(u - α)⁻¹ + c‖ ≤ r := fun α hα ↦ by
        have huα : u - α ≠ 0 := fun h0 ↦
          hpu (by rw [show u = α by linear_combination h0]; exact (mem_roots hp0).mp hα)
        have hns := normSq_inv_sub_add_I_div u α hu huα
        rw [Complex.normSq_eq_norm_sq] at hns
        have hnonpos : α.im / (u.im * Complex.normSq (u - α)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hp_roots_le α hα)
            (mul_nonneg hu.le (Complex.normSq_nonneg _))
        have hsq : ‖(u - α)⁻¹ + c‖ ^ 2 ≤ r ^ 2 := by dsimp [r]; linarith
        nlinarith [norm_nonneg ((u - α)⁻¹ + c)]
      have hsum_le :
          ‖(p.roots.map fun α ↦ (u - α)⁻¹ + c).sum‖ ≤ ((e + 1 : ℕ) : ℝ) * r := by
        have htri : ∀ m : Multiset ℂ,
            (∀ x ∈ m, ‖x‖ ≤ r) → ‖m.sum‖ ≤ (m.card : ℝ) * r := fun m ↦ by
          induction m using Multiset.induction_on with
          | empty => intro _; simp
          | cons a t iht =>
            intro hall
            rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul,
              one_mul, add_comm ((t.card : ℝ) * r) r]
            exact (norm_add_le _ _).trans (add_le_add (hall a (Multiset.mem_cons_self a t))
              (iht fun x hx ↦ hall x (Multiset.mem_cons_of_mem hx)))
        have h1 := htri (p.roots.map fun α ↦ (u - α)⁻¹ + c) fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩; exact hnorm_le α hα
        rwa [Multiset.card_map, hcard] at h1
      rw [← hshift_eq, norm_mul, Complex.norm_natCast] at hsum_le
      have he1_pos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
      nlinarith
    have hrec := ih L' hq_deg hq_uhp (fun j ↦ w j.castSucc) (fun j ↦ hw j.castSucc)
    rw [Fin.prod_univ_castSucc, mul_comm]; exact hrec

private lemma walsh_coincidence_real_of_closed_uhp {e : ℕ} (L : ℂ[X] →ₗ[ℂ] ℂ)
    (hdeg : (∑ k ∈ Finset.range (e + 1),
      C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k).natDegree = e)
    (hp : ∀ w : ℂ, 0 ≤ w.im →
      (∑ k ∈ Finset.range (e + 1),
        C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k).eval w ≠ 0)
    (w : Fin e → ℂ) (hw : ∀ j, 0 ≤ (w j).im) :
    L (∏ j : Fin e, (X + C (w j))) ≠ 0 := by
  set p : ℂ[X] :=
    ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k
  have hp0 : p ≠ 0 := fun h0 ↦ hp 0 (by simp) (by simp [p, h0])
  have hroot_neg : ∀ α ∈ p.roots, α.im < 0 := fun α hα ↦ by
    by_contra hge; push Not at hge; exact hp α hge ((mem_roots hp0).mp hα)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ p.roots, α.im < -δ := by
    by_cases hne : p.roots.toFinset.Nonempty
    · obtain ⟨α₀, hα₀, hmax⟩ := p.roots.toFinset.exists_max_image (fun α ↦ α.im) hne
      have hα₀_neg : α₀.im < 0 := hroot_neg α₀ (Multiset.mem_toFinset.mp hα₀)
      refine ⟨-α₀.im / 2, by linarith, fun α hα ↦ ?_⟩
      linarith [hmax α (Multiset.mem_toFinset.mpr hα)]
    · exact ⟨1, one_pos, fun α hα ↦ (hne ⟨α, Multiset.mem_toFinset.mpr hα⟩).elim⟩
  set δI : ℂ := (δ : ℂ) * Complex.I
  let shiftMap : ℂ[X] →ₗ[ℂ] ℂ[X] := (aeval (X - C δI)).toLinearMap
  let L_s : ℂ[X] →ₗ[ℂ] ℂ := L.comp shiftMap
  set p_s : ℂ[X] :=
    ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L_s (X ^ (e - k))) * X ^ k
  have hps_eq : p_s = p.comp (X - C δI) := Polynomial.funext fun u ↦ by
    rw [eval_comp, eval_sub, eval_X, eval_C, eval_diag_linearMap, eval_diag_linearMap]
    change L (aeval (X - C δI) ((X + C u) ^ e)) = L ((X + C (u - δI)) ^ e)
    congr 1; simp only [map_pow, map_add, aeval_X, aeval_C, map_sub, algebraMap_eq]; ring
  have hps_deg : p_s.natDegree = e := by
    rw [hps_eq, natDegree_comp, hdeg, natDegree_X_sub_C, mul_one]
  have hps_uhp : ∀ u : ℂ, 0 < u.im → p_s.eval u ≠ 0 := fun u hu h0 ↦ by
    rw [hps_eq, eval_comp, eval_sub, eval_X, eval_C] at h0
    have hlt := hδ_lt (u - δI) ((mem_roots hp0).mpr h0)
    have him : (u - δI).im = u.im - δ := by simp [δI]
    linarith
  have hres := walsh_coincidence_uhp e L_s hps_deg hps_uhp
    (fun j ↦ w j + δI) (fun j ↦ by simp [δI]; linarith [hw j])
  have hprod_eq : shiftMap (∏ j : Fin e, (X + C (w j + δI))) = ∏ j : Fin e, (X + C (w j)) := by
    change aeval (X - C δI) (∏ j : Fin e, (X + C (w j + δI))) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [map_add, aeval_X, aeval_C, algebraMap_eq]; ring
  rwa [show L_s (∏ j : Fin e, (X + C (w j + δI))) = L (∏ j : Fin e, (X + C (w j))) by
    change L (shiftMap _) = _; rw [hprod_eq]] at hres

private lemma mobius_roots_Icc_and_natDegree {d : ℕ} {A : ℝ[X]} (hA : A.IsNonposRealRooted)
    (hdeg : A.natDegree ≤ d) :
    (mobius d A).natDegree = d ∧ (mobius d A).Splits ∧ 0 < (mobius d A).leadingCoeff ∧
      ∀ s ∈ (mobius d A).roots, -1 ≤ s ∧ s ≤ 0 := by
  set P := mobius d A
  have hA1 : 0 < A.eval 1 := by
    have hge : A.leadingCoeff ≤ A.eval 1 := by
      rw [eval_eq_sum_range]
      calc A.leadingCoeff = A.coeff A.natDegree * 1 ^ A.natDegree := by rw [one_pow, mul_one]; rfl
        _ ≤ ∑ i ∈ Finset.range (A.natDegree + 1), A.coeff i * 1 ^ i :=
            Finset.single_le_sum (fun i _ ↦ mul_nonneg (hA.coeff_nonneg i) (by positivity))
              (Finset.mem_range.mpr (Nat.lt_succ_self _))
    linarith [hA.leadingCoeff_pos]
  have hcoeff_d : P.coeff d = A.eval 1 := by
    rw [show P = ∑ i ∈ Finset.range (d + 1), C (A.coeff i) * X ^ i * (1 + X) ^ (d - i) from rfl,
      ← lcoeff_apply, map_sum, A.eval_eq_sum_range' (by omega : A.natDegree < d + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [lcoeff_apply, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega : i ≤ d),
      one_pow, mul_one, add_comm (1 : ℝ[X]) X, show (X + 1 : ℝ[X]) = X + C 1 by simp,
      coeff_X_add_C_pow, Nat.choose_self]
    simp
  have hP_deg : P.natDegree = d := le_antisymm (natDegree_mobius_le d A)
    (le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact hA1.ne'))
  have hP_lead : 0 < P.leadingCoeff := by rw [leadingCoeff, hP_deg, hcoeff_d]; exact hA1
  have hP_ne0 : P ≠ 0 := leadingCoeff_ne_zero.mp hP_lead.ne'
  have hP_uhp : ∀ z : ℂ, 0 < z.im → aeval z P ≠ 0 := fun z hz ↦ by
    have h1z : 1 + z ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    rw [aeval_mobius_complex hdeg h1z]
    refine mul_ne_zero (pow_ne_zero _ h1z) ?_
    have him_pos : 0 < (z / (1 + z)).im := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
        show (1 + z).re = 1 + z.re by simp, show (1 + z).im = z.im by simp]
      have hns : 0 < Complex.normSq (1 + z) := Complex.normSq_pos.mpr h1z
      rw [show z.re * (-z.im / Complex.normSq (1 + z)) +
          z.im * ((1 + z.re) / Complex.normSq (1 + z)) = z.im / Complex.normSq (1 + z) by
        field_simp [hns.ne']; ring]
      exact div_pos hz hns
    rw [hA.splits.eq_prod_roots, map_mul, map_multiset_prod, aeval_C]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hA.leadingCoeff_pos.ne')
      (Multiset.prod_ne_zero fun h0 ↦ ?_)
    rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩
    rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
    simp only [map_sub, aeval_X, aeval_C] at hq0
    have := congrArg Complex.im hq0; simp at this; linarith
  refine ⟨hP_deg, splits_of_aeval_complex_ne_zero hP_ne0 hP_uhp, hP_lead, fun s hs ↦ ?_⟩
  have hPs0 : P.eval s = 0 := (mem_roots hP_ne0).mp hs
  by_cases hs1 : s = -1
  · subst hs1; exact ⟨le_rfl, by norm_num⟩
  · have h1s : 1 + s ≠ 0 := fun h0 ↦ hs1 (by linarith)
    rw [eval_mobius_real hdeg h1s] at hPs0
    rcases mul_eq_zero.mp hPs0 with hpow | hA0
    · exact (pow_ne_zero _ h1s hpow).elim
    · have hle0 : s / (1 + s) ≤ 0 := hA.root_le_zero ((mem_roots hA.ne_zero).mpr hA0)
      by_cases hgt : 0 < 1 + s
      · refine ⟨by linarith, by
          by_contra hpos; exact not_lt_of_ge hle0 (div_pos (not_le.mp hpos) hgt)⟩
      · have hlt : 1 + s < 0 := lt_of_le_of_ne (not_lt.mp hgt) h1s
        exact (not_lt_of_ge hle0 (div_pos_of_neg_of_neg (by linarith) hlt)).elim

private lemma wagnerOp_complex_leibniz {d e : ℕ} (A : ℝ[X]) (z w : ℂ) :
    (∑ r ∈ Finset.range (d + 1),
      ((mobius d A).coeff r / (r.factorial : ℝ) : ℂ) * z ^ r *
        (Polynomial.derivative^[r] ((1 + X : ℂ[X]) ^ r * (X + C w) ^ e)).eval z) =
      ((e.factorial : ℂ))⁻¹ *
        (Polynomial.derivative^[e]
          ((C (z + w) * X + C (z * (1 - w))) ^ e *
            (mobius d A).map (algebraMap ℝ ℂ))).eval z := by
  have hderiv_lin : ∀ (m k : ℕ) (a b : ℂ),
      Polynomial.derivative^[k] ((C a * X + C b) ^ m) =
        C ((m.descFactorial k : ℂ) * a ^ k) * (C a * X + C b) ^ (m - k) := fun m k a b ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow, derivative_add,
        derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero, Nat.descFactorial_succ,
        Nat.sub_sub, pow_succ]
      simp only [Nat.cast_mul, map_mul, C_eq_natCast]; ring
  set P : ℂ[X] := (mobius d A).map (algebraMap ℝ ℂ)
  have hP_sum : P = ∑ r ∈ Finset.range (d + 1), C ((mobius d A).coeff r : ℂ) * X ^ r := by
    rw [show P = (mobius d A).map (algebraMap ℝ ℂ) from rfl]
    conv_lhs => rw [(mobius d A).as_sum_range' (d + 1) (by have := natDegree_mobius_le d A; omega)]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]; rfl
  have hfac_cancel : ∀ n m : ℕ, m ≤ n →
      ((n.factorial : ℂ))⁻¹ * ((n.descFactorial (n - m) : ℂ) * (m.factorial : ℂ)) = 1 :=
    fun n m hmn ↦ by
      have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hnat := Nat.factorial_mul_descFactorial (by omega : n - m ≤ n)
      rw [show n - (n - m) = m by omega, mul_comm] at hnat
      rw [show (n.descFactorial (n - m) : ℂ) * (m.factorial : ℂ) = (n.factorial : ℂ) by
        exact_mod_cast hnat, inv_mul_cancel₀ hfn]
  have hrhs_expand :
      ((e.factorial : ℂ))⁻¹ *
        (Polynomial.derivative^[e] ((C (z + w) * X + C (z * (1 - w))) ^ e * P)).eval z =
      ∑ r ∈ Finset.range (d + 1),
        ((mobius d A).coeff r : ℂ) *
          ∑ m ∈ Finset.range (e + 1),
            (e.choose m : ℂ) * (r.choose m : ℂ) * (z + w) ^ (e - m) *
              (z * (1 + z)) ^ m * z ^ (r - m) := by
    rw [hP_sum, Finset.mul_sum, iterate_derivative_sum, ← coe_evalRingHom, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coe_evalRingHom, mul_left_comm _ (C _), iterate_derivative_C_mul, eval_mul, eval_C,
      iterate_derivative_mul, ← coe_evalRingHom, map_sum,
      mul_left_comm (((e.factorial : ℂ))⁻¹) ((mobius d A).coeff r : ℂ)]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [coe_evalRingHom, nsmul_eq_mul, eval_mul, eval_natCast, eval_mul, hderiv_lin,
      iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_C, eval_pow, eval_add, eval_mul, eval_C,
      eval_X, eval_C, eval_mul, eval_C, eval_pow, eval_X, show e - (e - m) = m by omega,
      show (z + w) * z + z * (1 - w) = z * (1 + z) by ring,
      show (r.descFactorial m : ℂ) = (m.factorial : ℂ) * (r.choose m : ℂ) by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose r m]
    calc ((e.factorial : ℂ))⁻¹ * ((e.choose m : ℂ) *
          (((e.descFactorial (e - m) : ℂ) * (z + w) ^ (e - m) * (z * (1 + z)) ^ m) *
            (((m.factorial : ℂ) * (r.choose m : ℂ)) * z ^ (r - m))))
        = (((e.factorial : ℂ))⁻¹ * ((e.descFactorial (e - m) : ℂ) * (m.factorial : ℂ))) *
            ((e.choose m : ℂ) * (r.choose m : ℂ) * (z + w) ^ (e - m) * (z * (1 + z)) ^ m *
              z ^ (r - m)) := by ring
      _ = _ := by rw [hfac_cancel e m (by omega), one_mul]
  rw [hrhs_expand]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iterate_derivative_mul, ← coe_evalRingHom, map_sum]
  have hlhs_r : ((mobius d A).coeff r / (r.factorial : ℝ) : ℂ) * z ^ r *
      ∑ m ∈ Finset.range (r + 1),
        (evalRingHom z) (r.choose m •
          (Polynomial.derivative^[r - m] ((1 + X : ℂ[X]) ^ r) *
            Polynomial.derivative^[m] ((X + C w) ^ e))) =
      ((mobius d A).coeff r : ℂ) *
        ∑ m ∈ Finset.range (r + 1),
          (r.choose m : ℂ) * (e.choose m : ℂ) * z ^ r * (1 + z) ^ m * (z + w) ^ (e - m) := by
    rw [div_eq_mul_inv, mul_assoc ((mobius d A).coeff r : ℂ),
      mul_assoc ((mobius d A).coeff r : ℂ)]
    congr 1; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [coe_evalRingHom, nsmul_eq_mul, eval_mul, eval_natCast, eval_mul,
      show (1 + X : ℂ[X]) = X + C 1 by simp [add_comm], iterate_derivative_X_add_pow,
      iterate_derivative_X_add_pow, nsmul_eq_mul, nsmul_eq_mul, eval_mul, eval_mul, eval_natCast,
      eval_natCast, eval_pow, eval_pow, eval_add, eval_add, eval_X, eval_C, eval_C,
      show r - (r - m) = m by omega, add_comm z 1,
      show (e.descFactorial m : ℂ) = (m.factorial : ℂ) * (e.choose m : ℂ) by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose e m]
    calc (((r.factorial : ℝ) : ℂ))⁻¹ * (z ^ r * ((r.choose m : ℂ) *
          (((r.descFactorial (r - m) : ℂ) * (1 + z) ^ m) *
            (((m.factorial : ℂ) * (e.choose m : ℂ)) * (z + w) ^ (e - m)))))
        = (((r.factorial : ℂ))⁻¹ * ((r.descFactorial (r - m) : ℂ) * (m.factorial : ℂ))) *
            ((r.choose m : ℂ) * (e.choose m : ℂ) * z ^ r * (1 + z) ^ m *
              (z + w) ^ (e - m)) := by push_cast; ring
      _ = _ := by rw [hfac_cancel r m (by omega), one_mul]
  rw [hlhs_r]; congr 1
  have hfilt1 : ∑ m ∈ Finset.range (r + 1),
        (r.choose m : ℂ) * (e.choose m : ℂ) * z ^ r * (1 + z) ^ m * (z + w) ^ (e - m) =
      ∑ m ∈ Finset.range (min r e + 1),
        (r.choose m : ℂ) * (e.choose m : ℂ) * z ^ r * (1 + z) ^ m * (z + w) ^ (e - m) :=
    (Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ by
      rw [Finset.mem_range] at hm hnot; rw [Nat.choose_eq_zero_of_lt (by omega : e < m)]; simp).symm
  have hfilt2 : ∑ m ∈ Finset.range (e + 1),
        (e.choose m : ℂ) * (r.choose m : ℂ) * (z + w) ^ (e - m) *
          (z * (1 + z)) ^ m * z ^ (r - m) =
      ∑ m ∈ Finset.range (min r e + 1),
        (e.choose m : ℂ) * (r.choose m : ℂ) * (z + w) ^ (e - m) *
          (z * (1 + z)) ^ m * z ^ (r - m) :=
    (Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ by
      rw [Finset.mem_range] at hm hnot; rw [Nat.choose_eq_zero_of_lt (by omega : r < m)]; simp).symm
  rw [hfilt1, hfilt2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [mul_pow, show z ^ r = z ^ m * z ^ (r - m) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  ring

/-- **Wagner's Hadamard-Product Real-Rootedness Theorem**: if `A` and `B` are nonpositive
real-rooted polynomials with `A.natDegree ≤ d` and `B.natDegree ≤ e`, then their Wagner diamond
product `wagnerDiamond d e A B` is nonpositive real-rooted. -/
theorem isNonposRealRooted_wagnerDiamond {d e : ℕ} {A B : ℝ[X]}
    (hA : A.IsNonposRealRooted) (hB : B.IsNonposRealRooted)
    (hAdeg : A.natDegree ≤ d) (hBdeg : B.natDegree ≤ e) :
    (wagnerDiamond d e A B).IsNonposRealRooted := by
  obtain ⟨hP_deg, hP_splits, hP_lead, hP_roots⟩ := mobius_roots_Icc_and_natDegree hA hAdeg
  obtain ⟨hQ_deg, hQ_splits, hQ_lead, _⟩ := mobius_roots_Icc_and_natDegree hB hBdeg
  set P := mobius d A
  set Q := mobius e B
  have hW_uhp : ∀ z : ℂ, 0 < z.im → aeval z (wagnerOp d A Q) ≠ 0 := fun z hz ↦ by
    have hP_ne0 : P ≠ 0 := leadingCoeff_ne_zero.mp hP_lead.ne'
    have hPz_ne : aeval z P ≠ 0 := by
      rw [hP_splits.eq_prod_roots, map_mul, map_multiset_prod, aeval_C]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hP_lead.ne')
        (Multiset.prod_ne_zero fun h0 ↦ ?_)
      rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩
      rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
      simp only [map_sub, aeval_X, aeval_C] at hq0
      have := congrArg Complex.im hq0; simp at this; linarith
    let L : ℂ[X] →ₗ[ℂ] ℂ :=
      { toFun := fun R ↦
          ∑ r ∈ Finset.range (d + 1),
            ((P.coeff r / (r.factorial : ℝ) : ℂ) * z ^ r) *
              (Polynomial.derivative^[r] ((1 + X : ℂ[X]) ^ r * R)).eval z
        map_add' := fun R₁ R₂ ↦ by
          simp only [mul_add, iterate_derivative_add, eval_add, Finset.sum_add_distrib]
        map_smul' := fun c R ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_smul_comm, iterate_derivative_smul, eval_smul, smul_eq_mul]; ring }
    have hL_eval :
        ∀ R : ℝ[X], aeval z (wagnerOp d A R) = L (R.map (algebraMap ℝ ℂ)) := fun R ↦ by
      rw [wagnerOp, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [map_mul, map_pow, aeval_def, eval₂_eq_eval_map]
      rw [← iterate_derivative_map]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
        Polynomial.map_X, Polynomial.map_C, eval_C, eval_X]
      change ((P.coeff r / (r.factorial : ℝ) : ℝ) : ℂ) * z ^ r * _ = _
      push_cast; rfl
    set p : ℂ[X] :=
      ∑ k ∈ Finset.range (e + 1), C ((e.choose k : ℂ) * L (X ^ (e - k))) * X ^ k
    have hp_deg : p.natDegree = e := by
      refine le_antisymm (natDegree_sum_le_of_forall _ _ e fun k hk ↦
        (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; omega))
        (le_natDegree_of_ne_zero ?_)
      have hce : p.coeff e = L 1 := by
        simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
          Nat.lt_succ_self, ite_true, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          pow_zero]
      have hL1 : L 1 = aeval z P := by
        have h1 : L 1 = ∑ r ∈ Finset.range (d + 1), (P.coeff r : ℂ) * z ^ r := by
          change ∑ r ∈ Finset.range (d + 1), _ = _
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_one, show (1 + X : ℂ[X]) = X + C 1 by simp [add_comm],
            iterate_derivative_X_add_pow, Nat.sub_self, pow_zero, Nat.descFactorial_self,
            nsmul_eq_mul, eval_mul, eval_natCast, eval_one, mul_one]
          have hfr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
          push_cast; field_simp [hfr]
        rw [h1]
        conv_rhs => rw [P.as_sum_range' (d + 1) (by omega), map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by simp
      rw [hce, hL1]; exact hPz_ne
    have hp_closed : ∀ w : ℂ, 0 ≤ w.im → p.eval w ≠ 0 := fun w hw ↦ by
      rw [eval_diag_linearMap, show L ((X + C w) ^ e) = ((e.factorial : ℂ))⁻¹ *
          (Polynomial.derivative^[e]
            ((C (z + w) * X + C (z * (1 - w))) ^ e * P.map (algebraMap ℝ ℂ))).eval z from
        wagnerOp_complex_leibniz A z w]
      refine mul_ne_zero (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos e).ne')) ?_
      set α : ℂ := -z * (z + 1)
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
      have hz1 : z + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
      have hα : α ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hz0) hz1
      have hzw_im : 0 < (z + w).im := by rw [Complex.add_im]; linarith
      have hzw0 : z + w ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_im] at hzw_im; exact lt_irrefl 0 hzw_im
      set lin : ℂ[X] := C (z + w) * X + C (z * (1 - w))
      have hlin_deg : lin.natDegree = 1 := le_antisymm
        ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp))
          (by rw [natDegree_C]; omega)))
        (le_natDegree_of_ne_zero (by rw [coeff_add, coeff_C_mul_X, coeff_C]; simp [hzw0]))
      have hlin_ne0 : lin ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hlin_deg; omega
      have hPmap_ne0 : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP_ne0
      set F : ℂ[X] := lin ^ e * P.map (algebraMap ℝ ℂ)
      have hF0 : F ≠ 0 := mul_ne_zero (pow_ne_zero e hlin_ne0) hPmap_ne0
      have hF_deg : e ≤ F.natDegree := by
        rw [natDegree_mul (pow_ne_zero e hlin_ne0) hPmap_ne0, natDegree_pow, hlin_deg, mul_one]
        omega
      refine iterate_derivative_eval_ne_zero_of_roots_in_halfPlane hα hF_deg hF0 fun s hs ↦ ?_
      have hFs0 : F.eval s = 0 := (mem_roots hF0).mp hs
      rw [eval_mul, eval_pow] at hFs0
      rcases mul_eq_zero.mp hFs0 with hlin0 | hP0
      · have hs_eq : (z + w) * s + z * (1 - w) = 0 := by
          simpa [lin] using eq_zero_of_pow_eq_zero hlin0
        have hquot : (s - z) / α = (z + w)⁻¹ := by
          have hnum : s - z = -z * (z + 1) / (z + w) := by
            field_simp [hzw0]; linear_combination hs_eq
          rw [hnum, show α = -z * (z + 1) from rfl]; field_simp [hzw0, hz0, hz1]
        rw [hquot, Complex.inv_im]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hzw_im) (Complex.normSq_pos.mpr hzw0)
      · have hmem : s ∈ P.roots.map (algebraMap ℝ ℂ) := by
          rw [← hP_splits.roots_map]; exact (mem_roots hPmap_ne0).mpr hP0
        rcases Multiset.mem_map.mp hmem with ⟨r, hr, rfl⟩
        obtain ⟨hr_lo, hr_hi⟩ := hP_roots r hr
        have hquot : (algebraMap ℝ ℂ r - z) / α =
            ((-r : ℝ) : ℂ) * z⁻¹ + ((1 + r : ℝ) : ℂ) * (z + 1)⁻¹ := by
          change ((r : ℂ) - z) / (-z * (z + 1)) = _
          push_cast; field_simp [hz0, hz1]; ring
        rw [hquot, Complex.add_im, show (((-r : ℝ) : ℂ) * z⁻¹).im = (-r) * z⁻¹.im by simp,
          show (((1 + r : ℝ) : ℂ) * (z + 1)⁻¹).im = (1 + r) * (z + 1)⁻¹.im by simp]
        have him1 : z⁻¹.im < 0 := by
          rw [Complex.inv_im]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (Complex.normSq_pos.mpr hz0)
        have him2 : (z + 1)⁻¹.im < 0 := by
          rw [Complex.inv_im, show (z + 1).im = z.im by simp]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (Complex.normSq_pos.mpr hz1)
        rcases eq_or_lt_of_le (show 0 ≤ -r by linarith) with _ | _
        · nlinarith [show 0 < 1 + r by linarith]
        · nlinarith [show 0 ≤ 1 + r by linarith]
    have hQ_eq : Q.map (algebraMap ℝ ℂ) = C (Q.leadingCoeff : ℂ) *
        ∏ j : Fin Q.sortedRootsDesc.length,
          (X + C ((-Q.sortedRootsDesc[j.val] : ℝ) : ℂ)) := by
      have hQr : Q = C Q.leadingCoeff *
          ∏ j : Fin Q.sortedRootsDesc.length, (X - C Q.sortedRootsDesc[j.val]) := by
        conv_lhs => rw [hQ_splits.eq_prod_roots, ← coe_sortedRootsDesc Q]
        simp only [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
        congr 2; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      conv_lhs => rw [hQr]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [sub_eq_add_neg]
    have hlen : Q.sortedRootsDesc.length = e := by
      rw [length_sortedRootsDesc, ← hQ_splits.natDegree_eq_card_roots, hQ_deg]
    rw [hL_eval Q, hQ_eq, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hQ_lead.ne') ?_
    let w : Fin e → ℂ := fun j ↦ ((-Q.sortedRootsDesc[j.val]'(by omega) : ℝ) : ℂ)
    have hprod_fin : (∏ j : Fin Q.sortedRootsDesc.length,
        (X + C ((-Q.sortedRootsDesc[j.val] : ℝ) : ℂ))) = ∏ j : Fin e, (X + C (w j)) :=
      Finset.prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hprod_fin]
    exact walsh_coincidence_real_of_closed_uhp L hp_deg hp_closed w fun j ↦ by simp [w]
  have hWD_uhp : ∀ z : ℂ, 0 < z.im → aeval z (wagnerDiamond d e A B) ≠ 0 := fun z hz ↦ by
    have h1z : 1 - z ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this; linarith
    have hW_deg : (wagnerOp d A Q).natDegree ≤ d + e := by
      rw [← mobius_wagnerDiamond hAdeg hBdeg]; exact natDegree_mobius_le _ _
    rw [wagnerDiamond_eq_invMobius_wagnerOp hAdeg hBdeg, aeval_invMobius_complex hW_deg h1z]
    refine mul_ne_zero (pow_ne_zero _ h1z) (hW_uhp (z / (1 - z)) ?_)
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      show (1 - z).re = 1 - z.re by simp, show (1 - z).im = -z.im by simp]
    have hns : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
    rw [show z.re * (-(-z.im) / Complex.normSq (1 - z)) +
        z.im * ((1 - z.re) / Complex.normSq (1 - z)) = z.im / Complex.normSq (1 - z) by
      field_simp [hns.ne']; ring]
    exact div_pos hz hns
  have hWD_ne0 : wagnerDiamond d e A B ≠ 0 :=
    fun h0 ↦ hWD_uhp Complex.I (by simp) (by simp [h0])
  have hWD_nonneg : ∀ k, 0 ≤ (wagnerDiamond d e A B).coeff k :=
    coeff_wagnerDiamond_nonneg hA.coeff_nonneg hB.coeff_nonneg
  have hWD_lead : 0 < (wagnerDiamond d e A B).leadingCoeff :=
    lt_of_le_of_ne (hWD_nonneg _) (leadingCoeff_ne_zero.mpr hWD_ne0).symm
  refine ⟨⟨splits_of_aeval_complex_ne_zero hWD_ne0 hWD_uhp, hWD_lead⟩, fun r hr ↦ ?_⟩
  by_contra hpos; push Not at hpos
  have hev0 : (wagnerDiamond d e A B).eval r = 0 := (mem_roots hWD_ne0).mp hr
  have hge : (wagnerDiamond d e A B).leadingCoeff * r ^ (wagnerDiamond d e A B).natDegree ≤
      (wagnerDiamond d e A B).eval r := by
    rw [eval_eq_sum_range]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hWD_nonneg i) (pow_nonneg hpos.le i))
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  linarith [mul_pos hWD_lead (pow_pos hpos (wagnerDiamond d e A B).natDegree)]

end WagnerDiamondDef

end Polynomial
