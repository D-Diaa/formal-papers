module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.NumberTheory.DiophantineApproximation.Roth.BinaryForm

/-!
# Superelliptic Equations, Modular Binomial Reduction, and Runge's Condition

standard Lean axioms Diophantine infrastructure for univariate integer and rational root
bounds,
non-Archimedean triangle equality, modular reduction of $a y^m = b x^n + c$, unconditional
Thue-type finiteness cases, and canonical interfaces for Baker's superelliptic equations
$y^m = P(x)$ and Runge's condition on bivariate equations $P(x, y) = 0$.

## Main declarations

- `Int.dvd_coeff_of_sum_Icc_pow_eq_zero`, `Int.finite_setOf_sum_Icc_pow_eq_zero`,
  `Rat.sum_Icc_div_pow_eq_zero_iff`, `Rat.dvd_low_coeff_of_sum_Icc_div_pow_eq_zero`,
  `Rat.dvd_high_coeff_of_sum_Icc_div_pow_eq_zero`, `Rat.finite_setOf_sum_Icc_pow_eq_zero`:
  univariate integer and rational root divisor bounds and finiteness.
- `TwoSmallestEqual`, `twoSmallestEqual_iff_strict`,
  `twoSmallestEqual_emultiplicity_of_add_eq_zero`,
  `Int.twoSmallestEqual_emultiplicity_of_add_eq_zero`,
  `Int.twoSmallestEqual_padicValInt_of_add_eq_zero`,
  `Int.not_twoSmallestEqual_padicValInt_zero_witness`: non-Archimedean triangle equality.
- `Int.dvd_mul_add_natAbs_pow_add_iff`, `Polynomial.reducedBinomialInt`,
  `Polynomial.C_mul_reducedBinomialInt`, `Polynomial.mul_eval_reducedBinomialInt`,
  `Int.binomialConst_iff_exists_reducedBinomialInt`, `Polynomial.natDegree_reducedBinomialInt`,
  `Polynomial.separable_reducedBinomialInt_rat`, `Polynomial.separable_reducedBinomialInt_complex`,
  `Polynomial.card_roots_reducedBinomialInt_complex`: modular reduction of shifted binomials.
- `Int.finite_setOf_binomialConst_same_exp`, `Int.finite_setOf_binomialConst_of_three_le_gcd`,
  `Int.infinite_setOf_binomialConst_zero_exp_witness`: unconditional Thue-type finiteness.
- `Polynomial.IsSuperellipticSol`, `Polynomial.simpleComplexRoots`,
  `Polynomial.IsBakerSuperellipticHyp`, `Polynomial.intHeight`,
  `Polynomial.natAbs_coeff_le_intHeight`, `Polynomial.finite_isSuperellipticSol_of_bound`,
  `Polynomial.isBakerSuperellipticHyp_reducedBinomialInt`: superelliptic equation interface.
- `MvPolynomial.RungeCondC1`, `MvPolynomial.rungeBoundaryPoly`, `MvPolynomial.RungeCondC2`,
  `MvPolynomial.SatisfiesRungeCondition`,
  `MvPolynomial.satisfiesRungeCondition_X_zero_mul_X_one_add_one`,
  `MvPolynomial.finite_setOf_eval_X_zero_mul_X_one_add_one_eq_zero`,
  `MvPolynomial.not_satisfiesRungeCondition_X_zero_sub_X_one`: Runge's condition and witnesses.
-/

@[expose] public section

open Finset

/-! ### Section 1: Univariate Integer and Rational Root Divisor Bounds -/

namespace Int

/-- If $m \le d$ and a nonzero integer $x$ satisfies $\sum_{i=m}^d a_i x^i = 0$, then $x$ divides
the lowest-degree coefficient $a_m$. -/
theorem dvd_coeff_of_sum_Icc_pow_eq_zero {a : ℕ → ℤ} {m d : ℕ} (hmd : m ≤ d) {x : ℤ}
    (hx : x ≠ 0) (h : ∑ i ∈ Icc m d, a i * x ^ i = 0) : x ∣ a m := by
  rw [← add_sum_erase _ _ (left_mem_Icc.mpr hmd)] at h
  have hfactor : x ^ m * (a m + x * ∑ i ∈ (Icc m d).erase m, a i * x ^ (i - (m + 1))) = 0 := by
    rw [mul_add, mul_comm (x ^ m) (a m), ← mul_assoc, mul_sum, ← h]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hmi : m + 1 ≤ i := by
      have := mem_Icc.mp (mem_of_mem_erase hi); have := ne_of_mem_erase hi; omega
    have hexp : x ^ m * x * x ^ (i - (m + 1)) = x ^ i := by
      rw [← pow_succ, ← pow_add, Nat.add_sub_cancel' hmi]
    calc x ^ m * x * (a i * x ^ (i - (m + 1)))
        = a i * (x ^ m * x * x ^ (i - (m + 1))) := by ring
      _ = a i * x ^ i := by rw [hexp]
  have hinner : a m + x * ∑ i ∈ (Icc m d).erase m, a i * x ^ (i - (m + 1)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero m hx)
  exact ⟨-(∑ i ∈ (Icc m d).erase m, a i * x ^ (i - (m + 1))), by linarith⟩

/-- If $m \le d$ and $a_m \neq 0$, then the set of integer solutions $x \in \mathbb{Z}$ to
$\sum_{i=m}^d a_i x^i = 0$ is finite. -/
theorem finite_setOf_sum_Icc_pow_eq_zero {a : ℕ → ℤ} {m d : ℕ} (hmd : m ≤ d)
    (ham : a m ≠ 0) : {x : ℤ | ∑ i ∈ Icc m d, a i * x ^ i = 0}.Finite := by
  refine (Set.finite_Icc (-|a m|) |a m|).subset fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  · exact abs_le.mp (Int.le_of_dvd (abs_pos.mpr ham)
      ((abs_dvd_abs x (a m)).mpr (dvd_coeff_of_sum_Icc_pow_eq_zero hmd hx0 hx)))

end Int

namespace Rat

/-- For nonzero integers $p, q \in \mathbb{Z}$, clearing denominators shows that
$\sum_{i=m}^d a_i (p / q)^i = 0$ in $\mathbb{Q}$ if and only if
$\sum_{i=m}^d a_i p^{i - m} q^{d - i} = 0$ in $\mathbb{Z}$. -/
theorem sum_Icc_div_pow_eq_zero_iff {a : ℕ → ℤ} {m d : ℕ} {p q : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ∑ i ∈ Icc m d, (a i : ℚ) * ((p : ℚ) / q) ^ i = 0 ↔
      ∑ i ∈ Icc m d, a i * p ^ (i - m) * q ^ (d - i) = 0 := by
  have hpq : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hqq : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hmul :
      (∑ i ∈ Icc m d, (a i : ℚ) * ((p : ℚ) / q) ^ i) * (q : ℚ) ^ d =
        (∑ i ∈ Icc m d, (a i : ℚ) * (p : ℚ) ^ (i - m) * (q : ℚ) ^ (d - i)) * (p : ℚ) ^ m := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hmi, hid⟩ := mem_Icc.mp hi
    have hp_pow : (p : ℚ) ^ (i - m) * (p : ℚ) ^ m = (p : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hmi]
    have hq_pow : ((p : ℚ) / q) ^ i * (q : ℚ) ^ d = (p : ℚ) ^ i * (q : ℚ) ^ (d - i) := by
      conv_lhs => rw [(Nat.sub_add_cancel hid).symm]
      rw [div_pow, pow_add, div_mul_eq_mul_div, mul_div_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero i hqq)]
    calc (a i : ℚ) * ((p : ℚ) / q) ^ i * (q : ℚ) ^ d
        = (a i : ℚ) * (((p : ℚ) / q) ^ i * (q : ℚ) ^ d) := by ring
      _ = (a i : ℚ) * ((p : ℚ) ^ (i - m) * (p : ℚ) ^ m * (q : ℚ) ^ (d - i)) := by
          rw [hq_pow, hp_pow]
      _ = (a i : ℚ) * (p : ℚ) ^ (i - m) * (q : ℚ) ^ (d - i) * (p : ℚ) ^ m := by ring
  constructor
  · intro h
    rw [h, zero_mul] at hmul
    have hq0 : ∑ i ∈ Icc m d, (a i : ℚ) * (p : ℚ) ^ (i - m) * (q : ℚ) ^ (d - i) = 0 :=
      (mul_eq_zero.mp hmul.symm).resolve_right (pow_ne_zero m hpq)
    exact_mod_cast hq0
  · intro h
    have hq0 : ∑ i ∈ Icc m d, (a i : ℚ) * (p : ℚ) ^ (i - m) * (q : ℚ) ^ (d - i) = 0 := by
      exact_mod_cast h
    rw [hq0, zero_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero d hqq)

/-- If $m \le d$ and coprime nonzero integers $p, q \in \mathbb{Z}$ satisfy
$\sum_{i=m}^d a_i (p / q)^i = 0$, then $p$ divides the lowest-degree coefficient $a_m$. -/
theorem dvd_low_coeff_of_sum_Icc_div_pow_eq_zero {a : ℕ → ℤ} {m d : ℕ} (hmd : m ≤ d)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (h : ∑ i ∈ Icc m d, (a i : ℚ) * ((p : ℚ) / q) ^ i = 0) : p ∣ a m := by
  have hhom := (sum_Icc_div_pow_eq_zero_iff hp hq).mp h
  rw [← add_sum_erase _ _ (left_mem_Icc.mpr hmd)] at hhom
  simp only [Nat.sub_self, pow_zero, mul_one] at hhom
  have hp_dvd : p ∣ ∑ i ∈ (Icc m d).erase m, a i * p ^ (i - m) * q ^ (d - i) :=
    dvd_sum fun i hi ↦ by
      have : 1 ≤ i - m := by
        have := mem_Icc.mp (mem_of_mem_erase hi); have := ne_of_mem_erase hi; omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _) _
  have hterm : p ∣ a m * q ^ (d - m) := by
    rw [show a m * q ^ (d - m) = -(∑ i ∈ (Icc m d).erase m, a i * p ^ (i - m) * q ^ (d - i)) by
      linarith]
    exact dvd_neg.mpr hp_dvd
  exact (hcop.pow_right (n := d - m)).dvd_of_dvd_mul_right hterm

/-- If $m \le d$ and coprime nonzero integers $p, q \in \mathbb{Z}$ satisfy
$\sum_{i=m}^d a_i (p / q)^i = 0$, then $q$ divides the highest-degree coefficient $a_d$. -/
theorem dvd_high_coeff_of_sum_Icc_div_pow_eq_zero {a : ℕ → ℤ} {m d : ℕ} (hmd : m ≤ d)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q)
    (h : ∑ i ∈ Icc m d, (a i : ℚ) * ((p : ℚ) / q) ^ i = 0) : q ∣ a d := by
  have hhom := (sum_Icc_div_pow_eq_zero_iff hp hq).mp h
  rw [← add_sum_erase _ _ (right_mem_Icc.mpr hmd)] at hhom
  simp only [Nat.sub_self, pow_zero, mul_one] at hhom
  have hq_dvd : q ∣ ∑ i ∈ (Icc m d).erase d, a i * p ^ (i - m) * q ^ (d - i) :=
    dvd_sum fun i hi ↦ by
      have : 1 ≤ d - i := by
        have := mem_Icc.mp (mem_of_mem_erase hi); have := ne_of_mem_erase hi; omega
      exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hterm : q ∣ a d * p ^ (d - m) := by
    rw [show a d * p ^ (d - m) = -(∑ i ∈ (Icc m d).erase d, a i * p ^ (i - m) * q ^ (d - i)) by
      linarith]
    exact dvd_neg.mpr hq_dvd
  exact (hcop.symm.pow_right (n := d - m)).dvd_of_dvd_mul_right hterm

/-- If $m \le d$, $a_m \neq 0$, and $a_d \neq 0$, then the set of rational solutions
$q \in \mathbb{Q}$ to $\sum_{i=m}^d a_i q^i = 0$ is finite. -/
theorem finite_setOf_sum_Icc_pow_eq_zero {a : ℕ → ℤ} {m d : ℕ} (hmd : m ≤ d)
    (ham : a m ≠ 0) (had : a d ≠ 0) :
    {q : ℚ | ∑ i ∈ Icc m d, (a i : ℚ) * q ^ i = 0}.Finite := by
  let S : Set ℚ := (fun pq : ℤ × ℤ ↦ (pq.1 : ℚ) / pq.2) ''
    (Set.Icc (-|a m|) |a m| ×ˢ Set.Icc (-|a d|) |a d|)
  have hS : ({0} ∪ S : Set ℚ).Finite := (Set.finite_singleton 0).union
    (((Set.finite_Icc (-|a m|) |a m|).prod (Set.finite_Icc (-|a d|) |a d|)).image _)
  refine hS.subset fun r hr ↦ ?_
  change ∑ i ∈ Icc m d, (a i : ℚ) * r ^ i = 0 at hr
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Or.inl rfl
  · right
    have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
    have hden : (r.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hcop : IsCoprime r.num (r.den : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa only [Int.gcd, Int.natAbs_natCast] using r.reduced
    have hr_div : ∑ i ∈ Icc m d, (a i : ℚ) * ((r.num : ℚ) / (r.den : ℤ)) ^ i = 0 := by
      simpa only [Int.cast_natCast, Rat.num_div_den] using hr
    have hle_m : |r.num| ≤ |a m| := Int.le_of_dvd (abs_pos.mpr ham)
      ((abs_dvd_abs _ _).mpr (dvd_low_coeff_of_sum_Icc_div_pow_eq_zero hmd hnum hden hcop hr_div))
    have hle_d : |(r.den : ℤ)| ≤ |a d| := Int.le_of_dvd (abs_pos.mpr had)
      ((abs_dvd_abs _ _).mpr (dvd_high_coeff_of_sum_Icc_div_pow_eq_zero hmd hnum hden hcop hr_div))
    exact ⟨(r.num, (r.den : ℤ)), ⟨abs_le.mp hle_m, abs_le.mp hle_d⟩,
      by simpa only [Int.cast_natCast] using Rat.num_div_den r⟩

end Rat

/-! ### Section 2: Non-Archimedean Triangle Equality -/

/-- For three elements $u, v, w$ in a linear order $\alpha$, `TwoSmallestEqual u v w` asserts that
the two smallest among $u, v, w$ coincide: either $u = v \le w$, or $u = w \le v$, or
$v = w \le u$. -/
def TwoSmallestEqual {α : Type*} [LinearOrder α] (u v w : α) : Prop :=
  (u = v ∧ u ≤ w) ∨ (u = w ∧ u ≤ v) ∨ (v = w ∧ v ≤ u)

@[simp, grind =]
lemma twoSmallestEqual_iff {α : Type*} [LinearOrder α] (u v w : α) :
    TwoSmallestEqual u v w ↔ (u = v ∧ u ≤ w) ∨ (u = w ∧ u ≤ v) ∨ (v = w ∧ v ≤ u) :=
  Iff.rfl

/-- `TwoSmallestEqual` is decidable in any linear order. -/
instance instDecidableTwoSmallestEqual {α : Type*} [LinearOrder α] (u v w : α) :
    Decidable (TwoSmallestEqual u v w) :=
  inferInstanceAs (Decidable ((u = v ∧ u ≤ w) ∨ (u = w ∧ u ≤ v) ∨ (v = w ∧ v ≤ u)))

lemma TwoSmallestEqual.symm_left {α : Type*} [LinearOrder α] {u v w : α}
    (h : TwoSmallestEqual u v w) : TwoSmallestEqual v u w := by
  rcases h with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
  · exact Or.inl ⟨rfl, hle⟩
  · exact Or.inr (Or.inr ⟨rfl, hle⟩)
  · exact Or.inr (Or.inl ⟨rfl, hle⟩)

lemma twoSmallestEqual_comm_left {α : Type*} [LinearOrder α] (u v w : α) :
    TwoSmallestEqual u v w ↔ TwoSmallestEqual v u w :=
  ⟨TwoSmallestEqual.symm_left, TwoSmallestEqual.symm_left⟩

lemma TwoSmallestEqual.symm_right {α : Type*} [LinearOrder α] {u v w : α}
    (h : TwoSmallestEqual u v w) : TwoSmallestEqual u w v := by
  rcases h with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
  · exact Or.inr (Or.inl ⟨rfl, hle⟩)
  · exact Or.inl ⟨rfl, hle⟩
  · exact Or.inr (Or.inr ⟨rfl, hle⟩)

lemma twoSmallestEqual_comm_right {α : Type*} [LinearOrder α] (u v w : α) :
    TwoSmallestEqual u v w ↔ TwoSmallestEqual u w v :=
  ⟨TwoSmallestEqual.symm_right, TwoSmallestEqual.symm_right⟩

lemma TwoSmallestEqual.rotate {α : Type*} [LinearOrder α] {u v w : α}
    (h : TwoSmallestEqual u v w) : TwoSmallestEqual v w u :=
  h.symm_left.symm_right

/-- Partition of `TwoSmallestEqual u v w` into three mutually exclusive cases. -/
theorem twoSmallestEqual_iff_strict {α : Type*} [LinearOrder α] (u v w : α) :
    TwoSmallestEqual u v w ↔ (u = v ∧ u ≤ w) ∨ (u = w ∧ u < v) ∨ (v = w ∧ v < u) := by
  rw [twoSmallestEqual_iff]
  constructor
  · rintro (⟨huv, huw⟩ | ⟨huw, huv⟩ | ⟨hvw, hvu⟩)
    · exact Or.inl ⟨huv, huw⟩
    · rcases eq_or_lt_of_le huv with rfl | hlt
      · exact Or.inl ⟨rfl, huw.le⟩
      · exact Or.inr (Or.inl ⟨huw, hlt⟩)
    · rcases eq_or_lt_of_le hvu with rfl | hlt
      · exact Or.inl ⟨rfl, hvw.le⟩
      · exact Or.inr (Or.inr ⟨hvw, hlt⟩)
  · rintro (⟨huv, huw⟩ | ⟨huw, huv⟩ | ⟨hvw, hvu⟩)
    · exact Or.inl ⟨huv, huw⟩
    · exact Or.inr (Or.inl ⟨huw, huv.le⟩)
    · exact Or.inr (Or.inr ⟨hvw, hvu.le⟩)

lemma exists_twoSmallestEqual : ∃ u v w : ℕ, TwoSmallestEqual u v w :=
  ⟨1, 1, 2, Or.inl ⟨rfl, by omega⟩⟩

lemma exists_not_twoSmallestEqual : ∃ u v w : ℕ, ¬ TwoSmallestEqual u v w :=
  ⟨1, 2, 3, by decide⟩

/-- For any ring element $p$ and any $A, B, C$ in a ring with $A + B + C = 0$, the two smallest
extended multiplicities among `emultiplicity p A`, `emultiplicity p B`, and `emultiplicity p C`
in $\mathbb{N}_\infty$ coincide. -/
theorem twoSmallestEqual_emultiplicity_of_add_eq_zero {R : Type*} [Ring R] (p : R) {A B C : R}
    (hsum : A + B + C = 0) :
    TwoSmallestEqual (emultiplicity p A) (emultiplicity p B) (emultiplicity p C) := by
  have hC_em : emultiplicity p C = emultiplicity p (A + B) := by
    rw [eq_neg_of_add_eq_zero_right hsum, emultiplicity_neg]
  rcases lt_trichotomy (emultiplicity p A) (emultiplicity p B) with hlt | heq | hgt
  · exact Or.inr (Or.inl ⟨(hC_em.trans (by rw [add_comm, emultiplicity_add_of_gt hlt])).symm,
      hlt.le⟩)
  · refine Or.inl ⟨heq, ?_⟩
    rw [hC_em]
    exact (by simp [heq] : emultiplicity p A = min (emultiplicity p A) (emultiplicity p B)) ▸
      min_le_emultiplicity_add
  · exact Or.inr (Or.inr ⟨(hC_em.trans (emultiplicity_add_of_gt hgt)).symm, hgt.le⟩)

namespace Int

/-- For any natural number $p$ (in particular any prime) and any integers $A, B, C$ with
$A + B + C = 0$, the two smallest extended multiplicities `emultiplicity (p : ℤ)` among $A, B, C$
coincide. -/
theorem twoSmallestEqual_emultiplicity_of_add_eq_zero (p : ℕ) {A B C : ℤ}
    (hsum : A + B + C = 0) :
    TwoSmallestEqual (emultiplicity (p : ℤ) A) (emultiplicity (p : ℤ) B)
      (emultiplicity (p : ℤ) C) :=
  _root_.twoSmallestEqual_emultiplicity_of_add_eq_zero (p : ℤ) hsum

private lemma padicValInt_coe_eq_emultiplicity {p : ℕ} (hp : p ≠ 1) {z : ℤ} (hz : z ≠ 0) :
    (padicValInt p z : ℕ∞) = emultiplicity (p : ℤ) z := by
  have hfin : FiniteMultiplicity p z.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp, Int.natAbs_pos.mpr hz⟩
  rw [padicValInt, hfin.emultiplicity_eq_multiplicity.symm, Int.emultiplicity_natAbs]

/-- For any natural number $p$ (in particular any prime) and nonzero integers $A, B, C$ with
$A + B + C = 0$, the two smallest $p$-adic valuations among `padicValInt p A`, `padicValInt p B`,
and `padicValInt p C` coincide. -/
theorem twoSmallestEqual_padicValInt_of_add_eq_zero (p : ℕ) {A B C : ℤ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hsum : A + B + C = 0) :
    TwoSmallestEqual (padicValInt p A) (padicValInt p B) (padicValInt p C) := by
  rcases eq_or_ne p 1 with rfl | hp1
  · have h1 : ∀ z : ℤ, padicValInt 1 z = 0 := fun _ ↦ padicValInt.eq_zero_iff.mpr (Or.inl rfl)
    simp [h1]
  · have hem := twoSmallestEqual_emultiplicity_of_add_eq_zero p hsum
    rw [← padicValInt_coe_eq_emultiplicity hp1 hA, ← padicValInt_coe_eq_emultiplicity hp1 hB,
      ← padicValInt_coe_eq_emultiplicity hp1 hC] at hem
    rcases hem with ⟨hab, hac⟩ | ⟨hac, hab⟩ | ⟨hbc, hba⟩
    · exact Or.inl ⟨Nat.cast_injective hab, Nat.cast_le.mp hac⟩
    · exact Or.inr (Or.inl ⟨Nat.cast_injective hac, Nat.cast_le.mp hab⟩)
    · exact Or.inr (Or.inr ⟨Nat.cast_injective hbc, Nat.cast_le.mp hba⟩)

/-- Sharpness witness for `Int.twoSmallestEqual_padicValInt_of_add_eq_zero`: because
`padicValInt 2 0 = 0`, the triple $(2, -2, 0)$ satisfies $2 + (-2) + 0 = 0$ yet fails
`TwoSmallestEqual` for `padicValInt 2`. -/
theorem not_twoSmallestEqual_padicValInt_zero_witness :
    ¬ TwoSmallestEqual (padicValInt 2 2) (padicValInt 2 (-2)) (padicValInt 2 0) := by
  have h2 : padicValInt 2 2 = 1 := padicValInt.self (by omega)
  have hm2 : padicValInt 2 (-2) = 1 := by rw [padicValInt, Int.natAbs_neg]; exact h2
  rw [h2, hm2, padicValInt.zero]; decide

/-! ### Section 3: Shifted Pure-Power Polynomials and Modular Reduction -/

private lemma mul_sign_eq_natAbs (a : ℤ) : a * a.sign = (a.natAbs : ℤ) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h, mul_neg_one, Int.ofNat_natAbs_of_nonpos h.le]
  · simp
  · rw [Int.sign_eq_one_of_pos h, mul_one, Int.natAbs_of_nonneg h.le]

/-- Modular divisibility invariance for $b x^n + c$ modulo $a$: for any $a, b, c, z, r \in
\mathbb{Z}$ and $n \in \mathbb{N}$, $a$ divides $b (|a| z + r)^n + c$ if and only if $a$ divides
$b r^n + c$. -/
theorem dvd_mul_add_natAbs_pow_add_iff (a b c z r : ℤ) (n : ℕ) :
    a ∣ b * ((a.natAbs : ℤ) * z + r) ^ n + c ↔ a ∣ b * r ^ n + c := by
  have hdvd_az : a ∣ (a.natAbs : ℤ) * z :=
    ⟨a.sign * z, by rw [← mul_assoc, mul_sign_eq_natAbs]⟩
  have hdvd_pow : (a.natAbs : ℤ) * z ∣ ((a.natAbs : ℤ) * z + r) ^ n - r ^ n := by
    simpa only [add_sub_cancel_right] using sub_dvd_pow_sub_pow ((a.natAbs : ℤ) * z + r) r n
  have hdvd_diff : a ∣ (b * ((a.natAbs : ℤ) * z + r) ^ n + c) - (b * r ^ n + c) := by
    rw [show (b * ((a.natAbs : ℤ) * z + r) ^ n + c) - (b * r ^ n + c) =
      b * (((a.natAbs : ℤ) * z + r) ^ n - r ^ n) by ring]
    exact (dvd_trans hdvd_az hdvd_pow).mul_left b
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using dvd_sub h hdvd_diff,
    fun h ↦ by simpa only [sub_add_cancel] using dvd_add hdvd_diff h⟩

end Int

namespace Polynomial

/-- The integer polynomial representing $(b (|a| z + r)^n + c) / a \in \mathbb{Z}[z]$ whenever
$a \mid b r^n + c$, obtained by dividing each binomial term of $b (|a| z + r)^n + c$ by $a$ using
$|a| = a \cdot \mathrm{sign}(a)$. -/
noncomputable def reducedBinomialInt (a b c : ℤ) (n : ℕ) (r : ℤ) : ℤ[X] :=
  C ((b * r ^ n + c) / a) +
    ∑ j ∈ range n,
      C (b * a.sign * (n.choose (j + 1) : ℤ) * r ^ (n - (j + 1)) * (a.natAbs : ℤ) ^ j) *
        X ^ (j + 1)

/-- Definitional unfolding of `Polynomial.reducedBinomialInt`. -/
lemma reducedBinomialInt_def (a b c : ℤ) (n : ℕ) (r : ℤ) :
    reducedBinomialInt a b c n r =
      C ((b * r ^ n + c) / a) +
        ∑ j ∈ range n,
          C (b * a.sign * (n.choose (j + 1) : ℤ) * r ^ (n - (j + 1)) * (a.natAbs : ℤ) ^ j) *
            X ^ (j + 1) :=
  rfl

/-- Whenever $a \mid b r^n + c$, multiplying `Polynomial.reducedBinomialInt a b c n r` by $C a$
recovers $C b \cdot (C |a| \cdot X + C r)^n + C c$ in $\mathbb{Z}[X]$. -/
theorem C_mul_reducedBinomialInt {a b c : ℤ} {n : ℕ} {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    C a * reducedBinomialInt a b c n r = C b * (C (a.natAbs : ℤ) * X + C r) ^ n + C c := by
  rw [reducedBinomialInt_def, mul_add, ← C_mul, Int.mul_ediv_cancel' hdvd, mul_sum, add_pow,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, mul_one,
    mul_add, ← C_pow]
  have hsum :
      ∑ j ∈ range n,
        C a * (C (b * a.sign * (n.choose (j + 1) : ℤ) * r ^ (n - (j + 1)) *
          (a.natAbs : ℤ) ^ j) * X ^ (j + 1)) =
      C b * ∑ j ∈ range n,
        (C (a.natAbs : ℤ) * X) ^ (j + 1) * C (r ^ (n - (j + 1))) *
          (n.choose (j + 1) : ℤ[X]) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    have hcoeff :
        a * (b * a.sign * (n.choose (j + 1) : ℤ) * r ^ (n - (j + 1)) * (a.natAbs : ℤ) ^ j) =
          b * (a.natAbs : ℤ) ^ (j + 1) * r ^ (n - (j + 1)) * (n.choose (j + 1) : ℤ) := by
      rw [pow_succ', ← Int.mul_sign_eq_natAbs a]; ring
    rw [hcoeff]; simp only [map_mul, map_pow, map_natCast]; ring
  rw [hsum]; simp only [map_add, map_mul, map_pow]; ring

/-- Whenever $a \mid b r^n + c$, evaluating `Polynomial.reducedBinomialInt a b c n r` at
$z \in \mathbb{Z}$ satisfies $a \cdot P(z) = b (|a| z + r)^n + c$. -/
theorem mul_eval_reducedBinomialInt {a b c : ℤ} {n : ℕ} {r : ℤ} (hdvd : a ∣ b * r ^ n + c)
    (z : ℤ) :
    a * (reducedBinomialInt a b c n r).eval z = b * ((a.natAbs : ℤ) * z + r) ^ n + c := by
  simpa only [eval_mul, eval_add, eval_pow, eval_C, eval_X] using
    congr_arg (eval z) (C_mul_reducedBinomialInt hdvd)

/-- Whenever $a \neq 0$ and $a \mid b r^n + c$, evaluating `Polynomial.reducedBinomialInt a b c n r`
at $z \in \mathbb{Z}$ yields $(b (|a| z + r)^n + c) / a$. -/
theorem eval_reducedBinomialInt {a b c : ℤ} (ha : a ≠ 0) {n : ℕ} {r : ℤ}
    (hdvd : a ∣ b * r ^ n + c) (z : ℤ) :
    (reducedBinomialInt a b c n r).eval z = (b * ((a.natAbs : ℤ) * z + r) ^ n + c) / a := by
  rw [← mul_eval_reducedBinomialInt hdvd z, Int.mul_ediv_cancel_left _ ha]

/-- Whenever $a \neq 0$, $b \neq 0$, $n \ge 1$, and $a \mid b r^n + c$, the integer polynomial
`Polynomial.reducedBinomialInt a b c n r` has degree $n$. -/
theorem natDegree_reducedBinomialInt {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℤ)
    {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    (reducedBinomialInt a b c n r).natDegree = n := by
  have habs : (a.natAbs : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  have hlin : (C (a.natAbs : ℤ) * X + C r).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_C_mul_X _ habs
    · rw [natDegree_C, natDegree_C_mul_X _ habs]; omega
  have hmul : (C b * (C (a.natAbs : ℤ) * X + C r) ^ n).natDegree = n := by
    rw [natDegree_C_mul hb, natDegree_pow, hlin, mul_one]
  have hrhs : (C b * (C (a.natAbs : ℤ) * X + C r) ^ n + C c).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact hmul
    · rw [natDegree_C, hmul]; omega
  have hlhs := congr_arg natDegree (C_mul_reducedBinomialInt hdvd)
  rwa [hrhs, natDegree_C_mul ha] at hlhs

/-- Over any field $K$ of characteristic $0$, when $a \neq 0$, $c \neq 0$, $n \ge 1$, and
$a \mid b r^n + c$, the image of `Polynomial.reducedBinomialInt a b c n r` in $K[X]$ is
separable. -/
theorem separable_reducedBinomialInt_map (K : Type*) [Field K] [CharZero K]
    {a : ℤ} (ha : a ≠ 0) (b : ℤ) {c : ℤ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    ((reducedBinomialInt a b c n r).map (Int.castRingHom K)).Separable := by
  set P : K[X] := (reducedBinomialInt a b c n r).map (Int.castRingHom K)
  set L : K[X] := C ((a.natAbs : ℤ) : K) * X + C (r : K)
  have hmul : C (a : K) * P = C (b : K) * L ^ n + C (c : K) := by
    simpa only [P, L, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Int.coe_castRingHom] using
      congr_arg (Polynomial.map (Int.castRingHom K)) (C_mul_reducedBinomialInt hdvd)
  have hderiv : C (a : K) * derivative P =
      C ((b : K) * (n : K) * ((a.natAbs : ℤ) : K)) * L ^ (n - 1) := by
    have h := congr_arg derivative hmul
    rw [derivative_C_mul, derivative_add, derivative_C, add_zero, derivative_C_mul,
      derivative_pow, show derivative L = C ((a.natAbs : ℤ) : K) by simp [L]] at h
    rw [h]; simp only [map_mul, map_natCast]; ring
  have hcK : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habsK : ((a.natAbs : ℤ) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha))
  refine ⟨C ((c : K)⁻¹ * (a : K)),
    C (-((c : K) * (n : K) * ((a.natAbs : ℤ) : K))⁻¹ * (a : K)) * L, ?_⟩
  have hLpow : L * L ^ (n - 1) = L ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hzero : (c : K)⁻¹ * (b : K) +
      (-((c : K) * (n : K) * ((a.natAbs : ℤ) : K))⁻¹ *
        ((b : K) * (n : K) * ((a.natAbs : ℤ) : K))) = 0 := by
    field_simp [hcK, hnK, habsK]; ring
  calc C ((c : K)⁻¹ * (a : K)) * P +
        (C (-((c : K) * (n : K) * ((a.natAbs : ℤ) : K))⁻¹ * (a : K)) * L) * derivative P
      = C (c : K)⁻¹ * (C (a : K) * P) +
        C (-((c : K) * (n : K) * ((a.natAbs : ℤ) : K))⁻¹) * L * (C (a : K) * derivative P) := by
        simp only [map_mul]; ring
    _ = C (c : K)⁻¹ * (C (b : K) * L ^ n + C (c : K)) +
        C (-((c : K) * (n : K) * ((a.natAbs : ℤ) : K))⁻¹) *
          C ((b : K) * (n : K) * ((a.natAbs : ℤ) : K)) * (L * L ^ (n - 1)) := by
        rw [hmul, hderiv]; ring
    _ = C ((c : K)⁻¹ * (b : K) +
          (-((c : K) * (n : K) * ((a.natAbs : ℤ) : K))⁻¹ *
            ((b : K) * (n : K) * ((a.natAbs : ℤ) : K)))) * L ^ n +
        C ((c : K)⁻¹ * (c : K)) := by
        rw [hLpow, mul_add, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul, map_add]; ring
    _ = 1 := by rw [hzero, map_zero, zero_mul, zero_add, inv_mul_cancel₀ hcK, map_one]

/-- Over $\mathbb{Q}$, when $a \neq 0$, $c \neq 0$, $n \ge 1$, and $a \mid b r^n + c$, the image of
`Polynomial.reducedBinomialInt a b c n r` in $\mathbb{Q}[X]$ is separable. -/
theorem separable_reducedBinomialInt_rat {a : ℤ} (ha : a ≠ 0) (b : ℤ) {c : ℤ} (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    ((reducedBinomialInt a b c n r).map (Int.castRingHom ℚ)).Separable :=
  separable_reducedBinomialInt_map ℚ ha b hc hn hdvd

/-- Over $\mathbb{C}$, when $a \neq 0$, $c \neq 0$, $n \ge 1$, and $a \mid b r^n + c$, the image of
`Polynomial.reducedBinomialInt a b c n r` in $\mathbb{C}[X]$ is separable. -/
theorem separable_reducedBinomialInt_complex {a : ℤ} (ha : a ≠ 0) (b : ℤ) {c : ℤ} (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    ((reducedBinomialInt a b c n r).map (Int.castRingHom ℂ)).Separable :=
  separable_reducedBinomialInt_map ℂ ha b hc hn hdvd

/-- Over $\mathbb{C}$, when $a \neq 0$, $b \neq 0$, $c \neq 0$, $n \ge 1$, and $a \mid b r^n + c$,
the image of `Polynomial.reducedBinomialInt a b c n r` in $\mathbb{C}[X]$ has exactly $n$
distinct complex roots. -/
theorem card_roots_reducedBinomialInt_complex {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    ((reducedBinomialInt a b c n r).map (Int.castRingHom ℂ)).roots.toFinset.card = n := by
  have hsep := separable_reducedBinomialInt_complex ha b hc hn hdvd
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    natDegree_map_eq_of_injective hinj, natDegree_reducedBinomialInt ha hb c hn hdvd]

end Polynomial

namespace Int

/-- **Modular reduction of $a y^m = b x^n + c$**: for $a \neq 0$, integers $(x, y)$ satisfy
$a y^m = b x^n + c$ if and only if there exists a residue $0 \le r < |a|$ with $a \mid b r^n + c$
and an integer $z$ such that $x = |a| z + r$ and
$y^m = (\mathrm{reducedBinomialInt}\, a\, b\, c\, n\, r)(z)$. -/
theorem binomialConst_iff_exists_reducedBinomialInt {a : ℤ} (ha : a ≠ 0) (b c : ℤ)
    (m n : ℕ) (x y : ℤ) :
    a * y ^ m = b * x ^ n + c ↔
      ∃ r : ℤ, 0 ≤ r ∧ r < (a.natAbs : ℤ) ∧ a ∣ b * r ^ n + c ∧
        ∃ z : ℤ, x = (a.natAbs : ℤ) * z + r ∧
          y ^ m = (Polynomial.reducedBinomialInt a b c n r).eval z := by
  have habs_ne : (a.natAbs : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  have habs_pos : 0 < (a.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hx_div := Int.mul_ediv_add_emod x (a.natAbs : ℤ)
  constructor
  · intro h
    have hdvd : a ∣ b * (x % (a.natAbs : ℤ)) ^ n + c := by
      rw [← dvd_mul_add_natAbs_pow_add_iff a b c (x / (a.natAbs : ℤ)) (x % (a.natAbs : ℤ)) n,
        hx_div]
      exact ⟨y ^ m, h.symm⟩
    refine ⟨x % (a.natAbs : ℤ), Int.emod_nonneg x habs_ne, Int.emod_lt_of_pos x habs_pos, hdvd,
      x / (a.natAbs : ℤ), hx_div.symm, ?_⟩
    exact mul_left_cancel₀ ha (by rw [Polynomial.mul_eval_reducedBinomialInt hdvd, hx_div, h])
  · rintro ⟨r, _, _, hdvd, z, rfl, hy⟩
    rw [hy, Polynomial.mul_eval_reducedBinomialInt hdvd]

/-! ### Section 4: Unconditional Finiteness of Binomial-Plus-Constant Thue Cases -/

/-- **Unconditional finiteness for equal-exponent binomial-plus-constant equations**: for $n \ge 3$
and nonzero integers $a, b, c$, the equation $a y^n = b x^n + c$ has only finitely many integer
solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_setOf_binomialConst_same_exp {n : ℕ} (hn : 3 ≤ n) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : ℤ × ℤ | a * p.2 ^ n = b * p.1 ^ n + c}.Finite := by
  refine (TauCeti.finite_setOf_mul_pow_add_mul_pow_eq hn (neg_ne_zero.mpr hb) ha hc).subset ?_
  intro ⟨x, y⟩ hxy
  change (-b) * x ^ n + a * y ^ n = c
  change a * y ^ n = b * x ^ n + c at hxy
  linarith

private lemma abs_le_abs_pow {x : ℤ} {k : ℕ} (hk : 1 ≤ k) : |x| ≤ |x ^ k| := by
  rw [abs_pow]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · calc |x| = |x| ^ 1 := (pow_one _).symm
      _ ≤ |x| ^ k := pow_le_pow_right₀ (Int.one_le_abs hx) hk

/-- **Unconditional finiteness for binomial-plus-constant equations with $\gcd(m, n) \ge 3$**:
if $m \neq 0$, $n \neq 0$, $\gcd(m, n) \ge 3$, and $a, b, c \neq 0$, then the equation
$a y^m = b x^n + c$ has only finitely many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_setOf_binomialConst_of_three_le_gcd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hgcd : 3 ≤ Nat.gcd m n) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : ℤ × ℤ | a * p.2 ^ m = b * p.1 ^ n + c}.Finite := by
  set d := Nat.gcd m n
  have hm_eq : (m / d) * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hn_eq : (n / d) * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hk : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.gcd_dvd_left m n))
    (by omega)
  have hl : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_right m n))
    (by omega)
  let T : Set (ℤ × ℤ) := {q : ℤ × ℤ | a * q.2 ^ d = b * q.1 ^ d + c}
  have hU : (⋃ q ∈ T, Set.Icc (-|q.1|) |q.1| ×ˢ Set.Icc (-|q.2|) |q.2|).Finite :=
    (finite_setOf_binomialConst_same_exp hgcd ha hb hc).biUnion fun q _ ↦
      (Set.finite_Icc (-|q.1|) |q.1|).prod (Set.finite_Icc (-|q.2|) |q.2|)
  refine hU.subset fun ⟨x, y⟩ hxy ↦ ?_
  change a * y ^ m = b * x ^ n + c at hxy
  have hq : (x ^ (n / d), y ^ (m / d)) ∈ T := by
    change a * (y ^ (m / d)) ^ d = b * (x ^ (n / d)) ^ d + c
    rw [← pow_mul, ← pow_mul, hm_eq, hn_eq]; exact hxy
  exact Set.mem_biUnion hq ⟨abs_le.mp (abs_le_abs_pow hl), abs_le.mp (abs_le_abs_pow hk)⟩

/-- Sharpness witness showing that the hypotheses $m \neq 0$ and $n \neq 0$ in
`Int.finite_setOf_binomialConst_of_three_le_gcd` cannot be dropped: $\gcd(0, 3) = 3 \ge 3$, yet
$2 y^0 = x^3 + 1$ has infinitely many integer solutions $(1, y)$. -/
theorem infinite_setOf_binomialConst_zero_exp_witness :
    {p : ℤ × ℤ | (2 : ℤ) * p.2 ^ 0 = 1 * p.1 ^ 3 + 1}.Infinite := by
  have hsub : Set.range (fun y : ℤ ↦ ((1 : ℤ), y)) ⊆
      {p : ℤ × ℤ | (2 : ℤ) * p.2 ^ 0 = 1 * p.1 ^ 3 + 1} := by
    rintro _ ⟨y, rfl⟩; norm_num
  exact (Set.infinite_range_of_injective fun _ _ h ↦ (Prod.mk.inj h).2).mono hsub

end Int

/-! ### Section 5: Superelliptic and Runge Canonical Interfaces -/

namespace Polynomial

/-- An integer pair $(x, y) \in \mathbb{Z}^2$ is a superelliptic solution for exponent $m$ and
polynomial $P \in \mathbb{Z}[X]$ if $y^m = P(x)$. -/
def IsSuperellipticSol (m : ℕ) (P : ℤ[X]) (x y : ℤ) : Prop :=
  y ^ m = P.eval x

@[simp, grind =]
lemma isSuperellipticSol_iff (m : ℕ) (P : ℤ[X]) (x y : ℤ) :
    IsSuperellipticSol m P x y ↔ y ^ m = P.eval x :=
  Iff.rfl

lemma exists_isSuperellipticSol :
    ∃ (m : ℕ) (P : ℤ[X]) (x y : ℤ), 2 ≤ m ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsSuperellipticSol m P x y :=
  ⟨2, X ^ 3 + C 1, 2, 3, by omega, by omega, by omega, by simp⟩

lemma exists_not_isSuperellipticSol :
    ∃ (m : ℕ) (P : ℤ[X]) (x y : ℤ), ¬ IsSuperellipticSol m P x y :=
  ⟨2, X ^ 3 + C 1, 1, 1, by simp⟩

/-- The finite set of simple complex roots of an integer polynomial $P \in \mathbb{Z}[X]$, i.e.
complex roots of $P$ of multiplicity $1$. -/
noncomputable def simpleComplexRoots (P : ℤ[X]) : Finset ℂ :=
  (P.map (Int.castRingHom ℂ)).roots.toFinset.filter fun α ↦
    rootMultiplicity α (P.map (Int.castRingHom ℂ)) = 1

/-- Definitional unfolding of `Polynomial.simpleComplexRoots`. -/
lemma simpleComplexRoots_def (P : ℤ[X]) :
    simpleComplexRoots P =
      (P.map (Int.castRingHom ℂ)).roots.toFinset.filter fun α ↦
        rootMultiplicity α (P.map (Int.castRingHom ℂ)) = 1 :=
  rfl

@[simp, grind =]
lemma mem_simpleComplexRoots_iff (P : ℤ[X]) (α : ℂ) :
    α ∈ simpleComplexRoots P ↔
      α ∈ (P.map (Int.castRingHom ℂ)).roots ∧
        rootMultiplicity α (P.map (Int.castRingHom ℂ)) = 1 := by
  simp [simpleComplexRoots_def]

/-- When the complex image of $P \in \mathbb{Z}[X]$ is separable, every complex root of $P$ is
simple. -/
theorem simpleComplexRoots_eq_roots_toFinset_of_separable {P : ℤ[X]}
    (hsep : (P.map (Int.castRingHom ℂ)).Separable) :
    simpleComplexRoots P = (P.map (Int.castRingHom ℂ)).roots.toFinset := by
  ext α
  rw [mem_simpleComplexRoots_iff, Multiset.mem_toFinset]
  exact ⟨fun h ↦ h.1, fun hα ↦ ⟨hα, by
    rw [← count_roots]; exact Multiset.nodup_iff_count_eq_one.mp (nodup_roots hsep) α hα⟩⟩

/-- The number of simple complex roots of $P \in \mathbb{Z}[X]$ is at most $\deg P$. -/
theorem card_simpleComplexRoots_le_natDegree (P : ℤ[X]) :
    (simpleComplexRoots P).card ≤ P.natDegree := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  calc (simpleComplexRoots P).card
      ≤ (P.map (Int.castRingHom ℂ)).roots.toFinset.card := Finset.card_filter_le _ _
    _ ≤ (P.map (Int.castRingHom ℂ)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P.map (Int.castRingHom ℂ)).natDegree := card_roots' _
    _ = P.natDegree := natDegree_map_eq_of_injective hinj P

/-- Under $a, b, c \neq 0$, $n \ge 1$, and $a \mid b r^n + c$, the integer polynomial
`Polynomial.reducedBinomialInt a b c n r` has exactly $n$ simple complex roots. -/
theorem card_simpleComplexRoots_reducedBinomialInt {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    (simpleComplexRoots (reducedBinomialInt a b c n r)).card = n := by
  rw [simpleComplexRoots_eq_roots_toFinset_of_separable
    (separable_reducedBinomialInt_complex ha b hc hn hdvd)]
  exact card_roots_reducedBinomialInt_complex ha hb hc hn hdvd

/-- Baker's superelliptic hypothesis on $(m, P)$ for an integer polynomial $P \in \mathbb{Z}[X]$:
$P \neq 0$ and either $m = 2$ with at least $3$ simple complex roots, or $m \ge 3$ with
$\deg P \ge 3$ and at least $2$ simple complex roots. -/
def IsBakerSuperellipticHyp (m : ℕ) (P : ℤ[X]) : Prop :=
  P ≠ 0 ∧
    ((m = 2 ∧ 3 ≤ (simpleComplexRoots P).card) ∨
      (3 ≤ m ∧ 3 ≤ P.natDegree ∧ 2 ≤ (simpleComplexRoots P).card))

@[simp, grind =]
lemma isBakerSuperellipticHyp_iff (m : ℕ) (P : ℤ[X]) :
    IsBakerSuperellipticHyp m P ↔
      P ≠ 0 ∧
        ((m = 2 ∧ 3 ≤ (simpleComplexRoots P).card) ∨
          (3 ≤ m ∧ 3 ≤ P.natDegree ∧ 2 ≤ (simpleComplexRoots P).card)) :=
  Iff.rfl

lemma IsBakerSuperellipticHyp.ne_zero {m : ℕ} {P : ℤ[X]} (h : IsBakerSuperellipticHyp m P) :
    P ≠ 0 := h.1

lemma IsBakerSuperellipticHyp.two_le_m {m : ℕ} {P : ℤ[X]} (h : IsBakerSuperellipticHyp m P) :
    2 ≤ m := by rcases h.2 with ⟨rfl, _⟩ | ⟨hm, _, _⟩ <;> omega

lemma IsBakerSuperellipticHyp.three_le_natDegree {m : ℕ} {P : ℤ[X]}
    (h : IsBakerSuperellipticHyp m P) : 3 ≤ P.natDegree := by
  rcases h.2 with ⟨_, hcard⟩ | ⟨_, hdeg, _⟩
  · exact hcard.trans (card_simpleComplexRoots_le_natDegree P)
  · exact hdeg

lemma IsBakerSuperellipticHyp.two_le_card_simpleComplexRoots {m : ℕ} {P : ℤ[X]}
    (h : IsBakerSuperellipticHyp m P) : 2 ≤ (simpleComplexRoots P).card := by
  rcases h.2 with ⟨_, hcard⟩ | ⟨_, _, hcard⟩ <;> omega

/-- The naive coefficient height $\max_i |a_i|$ of an integer polynomial $P \in \mathbb{Z}[X]$. -/
def intHeight (P : ℤ[X]) : ℕ :=
  P.support.sup fun i ↦ (P.coeff i).natAbs

/-- Definitional unfolding of `Polynomial.intHeight`. -/
lemma intHeight_def (P : ℤ[X]) :
    intHeight P = P.support.sup fun i ↦ (P.coeff i).natAbs :=
  rfl

@[simp]
lemma intHeight_zero : intHeight 0 = 0 := by simp [intHeight_def]

/-- Every coefficient of $P \in \mathbb{Z}[X]$ has absolute value at most `P.intHeight`. -/
theorem natAbs_coeff_le_intHeight (P : ℤ[X]) (i : ℕ) :
    (P.coeff i).natAbs ≤ intHeight P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j ↦ (P.coeff j).natAbs) hi
  · rw [notMem_support_iff.mp hi]; exact Nat.zero_le _

/-- `P.intHeight ≤ H` holds if and only if every coefficient of $P$ satisfies $|a_i| \le H$. -/
theorem intHeight_le_iff (P : ℤ[X]) (H : ℕ) :
    intHeight P ≤ H ↔ ∀ i, (P.coeff i).natAbs ≤ H :=
  ⟨fun h i ↦ (natAbs_coeff_le_intHeight P i).trans h,
    fun h ↦ by rw [intHeight_def, Finset.sup_le_iff]; exact fun i _ ↦ h i⟩

/-- Any uniform upper bound $|x| \le B$ on the integer solutions of $y^m = P(x)$ (with $m \ge 1$)
implies that the set of integer solutions $(x, y) \in \mathbb{Z}^2$ is finite. -/
theorem finite_isSuperellipticSol_of_bound {m : ℕ} (hm : 1 ≤ m) {P : ℤ[X]} {B : ℤ}
    (hB : ∀ x y : ℤ, IsSuperellipticSol m P x y → |x| ≤ B) :
    {p : ℤ × ℤ | IsSuperellipticSol m P p.1 p.2}.Finite := by
  have hU :
      (⋃ x ∈ Set.Icc (-B) B,
        (fun y : ℤ ↦ (x, y)) '' Set.Icc (-|P.eval x|) |P.eval x|).Finite :=
    (Set.finite_Icc (-B) B).biUnion fun x _ ↦
      (Set.finite_Icc (-|P.eval x|) |P.eval x|).image _
  refine hU.subset fun ⟨x, y⟩ hxy ↦ ?_
  have hy_abs : |y| ≤ |P.eval x| := by
    simpa only [(isSuperellipticSol_iff m P x y).mp hxy] using Int.abs_le_abs_pow (x := y) hm
  exact Set.mem_biUnion (abs_le.mp (hB x y hxy)) ⟨y, abs_le.mp hy_abs, rfl⟩

/-- When $m \ge 2$, $n \ge 3$, $a, b, c \neq 0$, and $a \mid b r^n + c$, the reduced binomial
polynomial `Polynomial.reducedBinomialInt a b c n r` satisfies Baker's superelliptic hypothesis
`Polynomial.IsBakerSuperellipticHyp`. -/
theorem isBakerSuperellipticHyp_reducedBinomialInt {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) {r : ℤ} (hdvd : a ∣ b * r ^ n + c) :
    IsBakerSuperellipticHyp m (reducedBinomialInt a b c n r) := by
  have hn1 : 1 ≤ n := by omega
  have hdeg := natDegree_reducedBinomialInt ha hb c hn1 hdvd
  have hne : reducedBinomialInt a b c n r ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hcard := card_simpleComplexRoots_reducedBinomialInt ha hb hc hn1 hdvd
  refine ⟨hne, ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm3
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨hm3, by omega, by omega⟩

lemma exists_isBakerSuperellipticHyp : ∃ (m : ℕ) (P : ℤ[X]), IsBakerSuperellipticHyp m P :=
  ⟨2, reducedBinomialInt 1 1 1 3 0,
    isBakerSuperellipticHyp_reducedBinomialInt one_ne_zero one_ne_zero one_ne_zero
      (by omega) (by omega) (one_dvd _)⟩

lemma exists_not_isBakerSuperellipticHyp : ∃ (m : ℕ) (P : ℤ[X]), ¬ IsBakerSuperellipticHyp m P :=
  ⟨1, X, fun h ↦ by have := h.two_le_m; omega⟩

end Polynomial

namespace MvPolynomial

/-- **Runge's Newton-polygon condition (C1)** for a bivariate integer polynomial
$P \in \mathbb{Z}[X_0, X_1]$ and degree parameters $n, m \in \mathbb{N}$: some monomial
$X_0^i X_1^j$ in the support of $P$ satisfies $m i + n j > m n$. -/
def RungeCondC1 (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) : Prop :=
  ∃ d ∈ P.support, m * d 0 + n * d 1 > m * n

@[simp, grind =]
lemma rungeCondC1_iff (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) :
    RungeCondC1 P n m ↔ ∃ d ∈ P.support, m * d 0 + n * d 1 > m * n :=
  Iff.rfl

/-- The weighted-homogeneous boundary part of $P \in \mathbb{Z}[X_0, X_1]$ along the line
$m i + n j = m n$, defined as the sum of all monomials $a_{i j} X_0^i X_1^j$ of $P$ with
$m i + n j = m n$. -/
noncomputable def rungeBoundaryPoly (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ d ∈ P.support.filter (fun d ↦ m * d 0 + n * d 1 = m * n), monomial d (P.coeff d)

/-- Definitional unfolding of `MvPolynomial.rungeBoundaryPoly`. -/
lemma rungeBoundaryPoly_def (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) :
    rungeBoundaryPoly P n m =
      ∑ d ∈ P.support.filter (fun d ↦ m * d 0 + n * d 1 = m * n), monomial d (P.coeff d) :=
  rfl

@[simp, grind =]
lemma coeff_rungeBoundaryPoly (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) (d : Fin 2 →₀ ℕ) :
    (rungeBoundaryPoly P n m).coeff d =
      if m * d 0 + n * d 1 = m * n then P.coeff d else 0 := by
  classical
  rw [rungeBoundaryPoly_def, coeff_sum]
  simp only [coeff_monomial, sum_ite_eq', mem_filter, mem_support_iff]
  by_cases h0 : P.coeff d = 0 <;> by_cases heq : m * d 0 + n * d 1 = m * n <;> simp [h0, heq]

/-- **Runge's boundary factorization condition (C2)** for $P \in \mathbb{Z}[X_0, X_1]$ and degree
parameters $n, m \in \mathbb{N}$: the boundary polynomial `MvPolynomial.rungeBoundaryPoly P n m`
factors over $\mathbb{Q}$ as a product of two nonconstant coprime (`IsRelPrime`) bivariate
polynomials. -/
def RungeCondC2 (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) : Prop :=
  ∃ Q₁ Q₂ : MvPolynomial (Fin 2) ℚ,
    0 < Q₁.totalDegree ∧ 0 < Q₂.totalDegree ∧ IsRelPrime Q₁ Q₂ ∧
      MvPolynomial.map (Int.castRingHom ℚ) (rungeBoundaryPoly P n m) = Q₁ * Q₂

@[simp, grind =]
lemma rungeCondC2_iff (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ) :
    RungeCondC2 P n m ↔
      ∃ Q₁ Q₂ : MvPolynomial (Fin 2) ℚ,
        0 < Q₁.totalDegree ∧ 0 < Q₂.totalDegree ∧ IsRelPrime Q₁ Q₂ ∧
          MvPolynomial.map (Int.castRingHom ℚ) (rungeBoundaryPoly P n m) = Q₁ * Q₂ :=
  Iff.rfl

/-- **Runge's condition** for a bivariate integer polynomial $P \in \mathbb{Z}[X_0, X_1]$:
$P$ has positive degree in both variables, is irreducible over $\mathbb{Q}$, and satisfies either
`MvPolynomial.RungeCondC1` or `MvPolynomial.RungeCondC2` for its degrees
$(n, m) = (\deg_{X_0} P, \deg_{X_1} P)$. -/
def SatisfiesRungeCondition (P : MvPolynomial (Fin 2) ℤ) : Prop :=
  0 < P.degreeOf 0 ∧ 0 < P.degreeOf 1 ∧
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) P) ∧
    (RungeCondC1 P (P.degreeOf 0) (P.degreeOf 1) ∨
      RungeCondC2 P (P.degreeOf 0) (P.degreeOf 1))

@[simp, grind =]
lemma satisfiesRungeCondition_iff (P : MvPolynomial (Fin 2) ℤ) :
    SatisfiesRungeCondition P ↔
      0 < P.degreeOf 0 ∧ 0 < P.degreeOf 1 ∧
        Irreducible (MvPolynomial.map (Int.castRingHom ℚ) P) ∧
        (RungeCondC1 P (P.degreeOf 0) (P.degreeOf 1) ∨
          RungeCondC2 P (P.degreeOf 0) (P.degreeOf 1)) :=
  Iff.rfl

private lemma isRelPrime_X_zero_X_one_rat :
    IsRelPrime (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) (X (1 : Fin 2)) := by
  intro d hd0 hd1
  obtain ⟨r, hr, rfl | rfl⟩ := dvd_X_iff_exists.mp hd0
  · exact hr.map C
  · obtain ⟨s, _, hC | hX⟩ := dvd_X_iff_exists.mp hd1
    · have hc := congr_arg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) hC
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp only [coeff_smul, coeff_X, ↓reduceIte, smul_eq_mul, mul_one, coeff_C, hne] at hc
      exact absurd hc hr.ne_zero
    · have hc := congr_arg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) hX
      have hne : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp only [coeff_smul, coeff_X, ↓reduceIte, hne, smul_eq_mul, mul_one, mul_zero] at hc
      exact absurd hc hr.ne_zero

lemma exists_rungeCondC2 :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ), 0 < n ∧ 0 < m ∧ RungeCondC2 P n m := by
  refine ⟨X 0 * X 1, 2, 2, by omega, by omega, X 0, X 1, by simp [totalDegree_X],
    by simp [totalDegree_X], isRelPrime_X_zero_X_one_rat, ?_⟩
  have hmon : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul_monomial]
  have hbound : rungeBoundaryPoly (X 0 * X 1) 2 2 = X 0 * X 1 := by
    ext d; rw [coeff_rungeBoundaryPoly, hmon, coeff_monomial]
    by_cases hd : Finsupp.single 0 1 + Finsupp.single 1 1 = d
    · subst hd; simp
    · simp [hd]
  rw [hbound, map_mul, map_X, map_X]

lemma exists_not_rungeCondC2 :
    ∃ (P : MvPolynomial (Fin 2) ℤ) (n m : ℕ), ¬ RungeCondC2 P n m := by
  refine ⟨0, 1, 1, ?_⟩
  rintro ⟨Q₁, Q₂, h1, h2, _, heq⟩
  have hbound : rungeBoundaryPoly 0 1 1 = 0 := by ext d; simp
  rw [hbound, map_zero] at heq
  rcases mul_eq_zero.mp heq.symm with rfl | rfl <;> simp at h1 h2

/-- Positive witness: $P(x, y) = x y + 1 \in \mathbb{Z}[X_0, X_1]$ satisfies Runge's condition
`MvPolynomial.SatisfiesRungeCondition`. -/
theorem satisfiesRungeCondition_X_zero_mul_X_one_add_one :
    SatisfiesRungeCondition (X 0 * X 1 + 1) := by
  set d₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hcoeff : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℤ).coeff d₁₁ = 1 := by
    have hmon : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = monomial d₁₁ 1 := by
      simp [d₁₁, X, monomial_mul_monomial]
    have hne : (0 : Fin 2 →₀ ℕ) ≠ d₁₁ := fun h0 ↦ by
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0; simp [d₁₁] at this
    change (X 0 * X 1 : MvPolynomial (Fin 2) ℤ).coeff d₁₁ +
      (1 : MvPolynomial (Fin 2) ℤ).coeff d₁₁ = 1
    simp [hmon, coeff_monomial, coeff_one, hne]
  have hmem : d₁₁ ∈ (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℤ).support := by
    rw [mem_support_iff, hcoeff]; exact one_ne_zero
  have hdeg0 : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℤ).degreeOf 0 = 1 := le_antisymm
    ((degreeOf_add_le 0 _ _).trans_eq
      (by rw [degreeOf_mul_X_of_ne (X 0) (by decide), degreeOf_X_self, degreeOf_one]; rfl))
    (by simpa [d₁₁] using le_degreeOf_of_mem_support 0 hmem)
  have hdeg1 : (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℤ).degreeOf 1 = 1 := le_antisymm
    ((degreeOf_add_le 1 _ _).trans_eq
      (by rw [mul_comm (X 0) (X 1), degreeOf_mul_X_of_ne (X 1) (by decide), degreeOf_X_self,
        degreeOf_one]; rfl))
    (by simpa [d₁₁] using le_degreeOf_of_mem_support 1 hmem)
  refine ⟨by omega, by omega, ?_, Or.inl ?_⟩
  · have hmap : MvPolynomial.map (Int.castRingHom ℚ) (X 0 * X 1 + 1 : MvPolynomial (Fin 2) ℤ) =
        X 0 * X 1 + 1 := by simp
    rw [hmap]
    refine irreducible_mul_X_add (X 0) 1 1 (X_ne_zero 0) ?_ (by simp) isRelPrime_one_right
    rw [vars_X]; decide
  · rw [hdeg0, hdeg1, rungeCondC1_iff]
    exact ⟨d₁₁, hmem, by simp [d₁₁]⟩

/-- Unconditional finiteness of integer solutions to $x y + 1 = 0$. -/
theorem finite_setOf_eval_X_zero_mul_X_one_add_one_eq_zero :
    {p : Fin 2 → ℤ | eval p (X 0 * X 1 + 1) = 0}.Finite := by
  refine ({![(1 : ℤ), -1], ![(-1 : ℤ), 1]} : Finset (Fin 2 → ℤ)).finite_toSet.subset fun p hp ↦ ?_
  change eval p (X 0 * X 1 + 1) = 0 at hp
  simp only [map_add, map_mul, eval_X, map_one] at hp
  have hp0 : p 0 = 1 ∨ p 0 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : p 0 * -p 1 = 1)
  rw [mem_coe, mem_insert, mem_singleton]
  rcases hp0 with h1 | hm1
  · left; ext i; fin_cases i
    · simpa using h1
    · rw [h1] at hp; simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · right; ext i; fin_cases i
    · simpa using hm1
    · rw [hm1] at hp; simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

/-- Negative witness: $P(x, y) = x - y \in \mathbb{Z}[X_0, X_1]$ fails Runge's condition
`MvPolynomial.SatisfiesRungeCondition` (indeed $x - y = 0$ has infinitely many integer
solutions). -/
theorem not_satisfiesRungeCondition_X_zero_sub_X_one :
    ¬ SatisfiesRungeCondition (X 0 - X 1) := by
  set P : MvPolynomial (Fin 2) ℤ := X 0 - X 1
  have hsupp_sub : P.support ⊆ {Finsupp.single 0 1, Finsupp.single 1 1} := by
    intro d hd
    have hmem := mem_support_iff.mp hd
    rw [mem_insert, mem_singleton]
    by_contra hnot; push Not at hnot
    exact hmem
      (by simp only [P, coeff_sub, coeff_X, hnot.1.symm, hnot.2.symm, ↓reduceIte, sub_self])
  have hne01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have hdeg : ∀ k : Fin 2, P.degreeOf k = 1 := fun k ↦ le_antisymm
    (by rw [degreeOf_eq_sup, Finset.sup_le_iff]; intro d hd
        rcases mem_insert.mp (hsupp_sub hd) with rfl | hd1
        · fin_cases k <;> simp
        · rw [mem_singleton.mp hd1]; fin_cases k <;> simp)
    (by fin_cases k
        · have h0 : Finsupp.single (0 : Fin 2) 1 ∈ P.support :=
            mem_support_iff.mpr (by simp [P, coeff_X, hne01.symm])
          simpa using le_degreeOf_of_mem_support 0 h0
        · have h1 : Finsupp.single (1 : Fin 2) 1 ∈ P.support :=
            mem_support_iff.mpr (by simp [P, coeff_X, hne01])
          simpa using le_degreeOf_of_mem_support 1 h1)
  rintro ⟨_, _, _, hC1 | hC2⟩
  · rw [hdeg 0, hdeg 1, rungeCondC1_iff] at hC1
    obtain ⟨d, hd, hgt⟩ := hC1
    rcases mem_insert.mp (hsupp_sub hd) with rfl | hd1
    · simp at hgt
    · rw [mem_singleton.mp hd1] at hgt; simp at hgt
  · rw [hdeg 0, hdeg 1, rungeCondC2_iff] at hC2
    obtain ⟨Q₁, Q₂, hQ1, hQ2, _, hfac⟩ := hC2
    have hQ1_ne : Q₁ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hQ1; omega
    have hQ2_ne : Q₂ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hQ2; omega
    have hbound : rungeBoundaryPoly P 1 1 = P := by
      ext d; rw [coeff_rungeBoundaryPoly]
      by_cases hd : d ∈ P.support
      · rcases mem_insert.mp (hsupp_sub hd) with rfl | hd1
        · simp
        · rw [mem_singleton.mp hd1]; simp
      · rw [notMem_support_iff.mp hd, ite_self]
    rw [hbound] at hfac
    have htd_le : (MvPolynomial.map (Int.castRingHom ℚ) P).totalDegree ≤ 1 := by
      rw [show MvPolynomial.map (Int.castRingHom ℚ) P = X 0 - X 1 by simp [P]]
      exact (totalDegree_sub _ _).trans_eq (by simp [totalDegree_X])
    rw [hfac, totalDegree_mul_of_isDomain hQ1_ne hQ2_ne] at htd_le
    omega

end MvPolynomial
